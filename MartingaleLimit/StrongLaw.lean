/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.MartingaleCLT
import MartingaleLimit.Rosenthal
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Martingale.BorelCantelli

/-!
# Strong laws for adapted sequences and martingales

The first group of results needs no moments. If `X j` is adapted and `W j > 0` is known at time `j`,
then `(∑_{j≤n} X j) / W n → 0` almost surely on the event where `W` increases to infinity, the
conditional tail probabilities and conditional truncated variances of `X j / W j` are summable, and
the truncated conditional means are negligible.

The second group is the case `p ≥ 2` for martingales, where the conditional variances alone do not
give the sharp condition: `∑ E|X j|^p / j^(1 + p/2) < ∞` implies `S n / n → 0`.

## Main statements

* `ae_exists_tendsto_sum_of_bddAbove_compensator_sq`: a martingale converges where its conditional
  variances are summable.
* `ae_exists_tendsto_sum_sub_of_bddAbove`: a conditional three-series theorem for adapted sequences.
* `ae_tendsto_div_of_adapted`: the strong law for adapted sequences with random norming.
* `ae_tendsto_div_of_bddAbove_compensator_rpow`: the strong law for martingales under
  `∑ E[|X j / W j|^p | ℱ j] < ∞`, `1 ≤ p ≤ 2`.
* `lintegral_iSup_range_rpow_le_sum`: `E max |S|^p ≤ C N^(p/2 - 1) ∑ E|X j|^p` for `p ≥ 2`.
* `ae_tendsto_div_of_summable_rpow`: the strong law for `p ≥ 2`.

## References

* Hall and Heyde (1980), Chapter 2.
* Y. S. Chow, *On a strong law of large numbers for martingales*, Ann. Math. Statist. 38 (1967).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal

namespace MartingaleLimit

/-! ### Kronecker's lemma -/

private theorem sum_eq_abel {x b : ℕ → ℝ} (hb : ∀ k, b k ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), x k = b n * ∑ k ∈ Finset.range (n + 1), x k / b k -
      ∑ k ∈ Finset.range n, (b (k + 1) - b k) * ∑ j ∈ Finset.range (k + 1), x j / b j := by
  induction n with
  | zero => simp [mul_div_cancel₀, hb]
  | succ n ih =>
    have h1 : ∑ k ∈ Finset.range (n + 1 + 1), x k / b k =
        ∑ k ∈ Finset.range (n + 1), x k / b k + x (n + 1) / b (n + 1) := Finset.sum_range_succ _ _
    have h2 : ∑ k ∈ Finset.range (n + 1),
        (b (k + 1) - b k) * ∑ j ∈ Finset.range (k + 1), x j / b j =
        ∑ k ∈ Finset.range n, (b (k + 1) - b k) * ∑ j ∈ Finset.range (k + 1), x j / b j
          + (b (n + 1) - b n) * ∑ j ∈ Finset.range (n + 1), x j / b j := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ x (n + 1), ih, h1, h2, mul_add, mul_div_cancel₀ _ (hb _)]
    ring

/-- **Kronecker's lemma**: if `0 < b k` increases to infinity and `∑ x k / b k` converges, then
`(∑_{k ≤ n} x k) / b n → 0`. -/
theorem tendsto_sum_div_of_tendsto_sum_div {x b : ℕ → ℝ} (hb0 : ∀ k, 0 < b k) (hbm : Monotone b)
    (hbt : Tendsto b atTop atTop) {C : ℝ}
    (h : Tendsto (fun n => ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 C)) :
    Tendsto (fun n => (∑ k ∈ Finset.range (n + 1), x k) / b n) atTop (𝓝 0) := by
  set w : ℕ → ℝ := fun k => b (k + 1) - b k with hw_def
  set d : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), x j / b j - C with hd_def
  have hw : 0 ≤ w := fun k => sub_nonneg.2 (hbm k.le_succ)
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d, sub_self] using (h.comp (tendsto_add_atTop_nat 1)).sub_const C
  have hsumw : ∀ n, ∑ k ∈ Finset.range n, w k = b n - b 0 := fun n => Finset.sum_range_sub b n
  have hlo : (fun n => ∑ k ∈ Finset.range n, w k * d k) =o[atTop]
      fun n => ∑ k ∈ Finset.range n, w k := by
    refine IsLittleO.sum_range ?_ hw ?_
    · have h1 : d =o[atTop] (fun _ => (1 : ℝ)) := (isLittleO_one_iff ℝ).2 hd
      simpa [mul_comm] using h1.mul_isBigO (isBigO_refl w atTop)
    · simp_rw [hsumw]
      exact tendsto_atTop_add_const_right _ _ hbt
  have hO : (fun n => ∑ k ∈ Finset.range n, w k) =O[atTop] b := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [hsumw, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (hbm (Nat.zero_le n))), abs_of_pos (hb0 n)]
    linarith [hb0 0]
  have h3 : Tendsto (fun n => (∑ k ∈ Finset.range n, w k * d k) / b n) atTop (𝓝 0) :=
    (hlo.trans_isBigO hO).tendsto_div_nhds_zero
  have h4 : Tendsto (fun n => C * b 0 / b n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hbt).const_mul (C * b 0)
  have key : ∀ n, (∑ k ∈ Finset.range (n + 1), x k) / b n =
      d n + C * b 0 / b n - (∑ k ∈ Finset.range n, w k * d k) / b n := fun n => by
    have hs : ∑ k ∈ Finset.range n, w k * d k = ∑ k ∈ Finset.range n, (b (k + 1) - b k) *
        ∑ j ∈ Finset.range (k + 1), x j / b j - (b n - b 0) * C := by
      simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsumw]
      rfl
    rw [sum_eq_abel (fun k => (hb0 k).ne') n, hs]
    have hbn := (hb0 n).ne'
    simp only [d]
    field_simp
    ring
  simp_rw [key]
  simpa using (hd.add h4).sub h3

/-! ### Local convergence -/

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- A square-integrable martingale converges almost surely on the event where its conditional
variances have bounded partial sums. -/
theorem ae_exists_tendsto_sum_of_bddAbove_compensator_sq
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) :
    ∀ᵐ ω ∂μ, BddAbove (range fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) →
      ∃ c, Tendsto (fun n => ∑ j ∈ Finset.range n, X j ω) atTop (𝓝 c) := by
  set V := compensator (fun j ω => X j ω ^ 2) ℱ μ with hV
  set s : ℕ → ℕ → Set Ω := fun R j => {ω | V (j + 1) ω ≤ R} with hs
  have hsm : ∀ R j, MeasurableSet[ℱ j] (s R j) := fun R j =>
    measurableSet_le (stronglyMeasurable_compensator le_rfl).measurable measurable_const
  set T : ℕ → ℕ → Ω → ℝ := fun R n ω => ∑ j ∈ Finset.range n, (s R j).indicator (X j) ω with hT
  have hq := ae_condExp_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => X j ω ^ 2)
    fun _ _ => sq_nonneg _
  have key : ∀ R : ℕ, ∀ᵐ ω ∂μ, ∃ c, Tendsto (fun n => T R n ω) atTop (𝓝 c) := fun R => by
    have hL2 := fun n => integral_sq_sum_indicator hXm hX hmd (hsm R) n
    have hTi : ∀ n, Integrable (T R n) μ := fun n => (hL2 n).1.integrable one_le_two
    have hsub : Submartingale (T R) ℱ μ := by
      refine submartingale_of_condExp_sub_nonneg_nat (stronglyMeasurable_partialSum fun j =>
        (hXm j).indicator (ℱ.mono j.le_succ _ (hsm R j))) hTi fun j => ?_
      have e : T R (j + 1) - T R j = (s R j).indicator (X j) := by
        funext ω
        simp only [hT, Pi.sub_apply, Finset.sum_range_succ, add_sub_cancel_left]
      rw [e]
      filter_upwards [condExp_indicator ((hX j).integrable one_le_two) (hsm R j), hmd j]
        with ω h1 h2
      rw [h1, indicator_apply_eq_zero.2 fun _ => h2, Pi.zero_apply]
    refine hsub.exists_ae_tendsto_of_bdd ?_
    have hbound : ∀ n, ∫ ω, T R n ω ^ 2 ∂μ ≤ R := fun n => by
      rw [(hL2 n).2, integral_sum_indicator_eq (fun j => (hX j).integrable_sq) (hsm R)]
      have h1 : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range n,
          (s R j).indicator (μ[fun ω => X j ω ^ 2 | ℱ j]) ω ≤ R := by
        filter_upwards [hq] with ω h2
        have h3 := sum_ite_succ_le (v := fun j => (μ[fun ω => X j ω ^ 2 | ℱ j]) ω) h2
          (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n
        simp only [indicator_apply]
        exact h3
      have h2 := integral_mono_ae (integrable_finsetSum _ fun j _ =>
        integrable_condExp.indicator (ℱ.le j _ (hsm R j))) (integrable_const (R : ℝ)) h1
      simpa using h2
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := R + 1))
    rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm (hTi n)]
    swap; · exact (hTi n).aestronglyMeasurable
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := integral_mono (hTi n).norm ((hL2 n).1.integrable_sq.add (integrable_const 1))
      (fun ω => by
        simp only [Pi.add_apply, Real.norm_eq_abs]
        nlinarith [sq_abs (T R n ω), sq_nonneg (|T R n ω| - 1), abs_nonneg (T R n ω)])
    rw [integral_add' (hL2 n).1.integrable_sq (integrable_const 1)] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    exact h1.trans (by linarith [hbound n])
  filter_upwards [ae_all_iff.2 key] with ω h1 ⟨b, hb⟩
  obtain ⟨R, hR⟩ := exists_nat_ge b
  obtain ⟨c, hc⟩ := h1 R
  refine ⟨c, hc.congr fun n => Finset.sum_congr rfl fun j _ => ?_⟩
  exact indicator_of_mem (show ω ∈ s R j from (hb (mem_range_self (j + 1))).trans hR) _

/-- On the event where the conditional probabilities `P(|X j| > a | ℱ j)` are summable, only
finitely many `|X j|` exceed `a`. -/
theorem ae_eventually_norm_le_of_bddAbove (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (a : ℝ) :
    ∀ᵐ ω ∂μ, BddAbove (range fun n => compensator
        (fun j => {ω | a < |X j ω|}.indicator fun _ => (1 : ℝ)) ℱ μ n ω) →
      ∀ᶠ j in atTop, |X j ω| ≤ a := by
  set s : ℕ → Set Ω := fun n => Nat.casesOn n ∅ fun j => {ω | a < |X j ω|} with hs
  have hsm : ∀ n, MeasurableSet[ℱ n] (s n) := fun n => by
    rcases n with _ | i
    · exact @MeasurableSet.empty Ω (ℱ 0)
    · exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hXm i).measurable)
  filter_upwards [ae_mem_limsup_atTop_iff μ hsm] with ω h ⟨b, hb⟩
  have h1 : ω ∉ limsup s atTop := fun hc => by
    obtain ⟨n, hn⟩ := ((h.1 hc).eventually_gt_atTop b).exists
    exact absurd (hb (mem_range_self n)) (not_le.2 hn)
  rw [mem_limsup_iff_frequently_mem, not_frequently] at h1
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h1] with j hj
  exact not_lt.1 hj

/-- **A conditional three-series theorem** for adapted sequences, with no moment assumption. On the
event where `∑ P(|X j| > a | ℱ j)` and `∑ Var(X j 1{|X j| ≤ a} | ℱ j)` are finite, the sums centered
at the truncated conditional means converge. -/
theorem ae_exists_tendsto_sum_sub_of_bddAbove (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ ω ∂μ, BddAbove (range fun n => compensator
        (fun j => {ω | a < |X j ω|}.indicator fun _ => (1 : ℝ)) ℱ μ n ω) →
      BddAbove (range fun n => ∑ j ∈ Finset.range n, (Var[normTruncation a (X j); μ | ℱ j]) ω) →
      ∃ c, Tendsto (fun n => ∑ j ∈ Finset.range n, (X j ω - (μ[normTruncation a (X j) | ℱ j]) ω)) atTop
        (𝓝 c) := by
  have hTm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (normTruncation a (X j)) := fun j =>
    (hXm j).indicator (measurableSet_le (hXm j).norm.measurable measurable_const)
  have hT2 : ∀ j, MemLp (normTruncation a (X j)) 2 μ := fun j =>
    MemLp.of_bound ((hTm j).mono (ℱ.le _)).aestronglyMeasurable a (ae_of_all _ (norm_normTruncation_le ha _))
  have hD2 : ∀ j, MemLp (normTruncation a (X j) - μ[normTruncation a (X j) | ℱ j]) 2 μ := fun j =>
    (hT2 j).sub ((hT2 j).condExp one_le_two)
  have hloc := ae_exists_tendsto_sum_of_bddAbove_compensator_sq (μ := μ) (ℱ := ℱ)
    (X := fun j => normTruncation a (X j) - μ[normTruncation a (X j) | ℱ j])
    (fun j => (hTm j).sub (stronglyMeasurable_condExp.mono (ℱ.mono j.le_succ))) hD2 fun j => by
      have hi := (hT2 j).integrable one_le_two
      filter_upwards [condExp_sub hi integrable_condExp (ℱ j)] with ω h1
      rw [h1, Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp
        integrable_condExp, sub_self, Pi.zero_apply]
  filter_upwards [hloc, ae_eventually_norm_le_of_bddAbove hXm a] with ω h1 h2 h3 h4
  obtain ⟨c, hc⟩ := h1 h4
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h2 h3)
  refine ⟨c + ∑ j ∈ Finset.range N, (X j ω - normTruncation a (X j) ω), ?_⟩
  refine (hc.add_const _).congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h5 : ∑ j ∈ Finset.range n, (X j ω - normTruncation a (X j) ω) =
      ∑ j ∈ Finset.range N, (X j ω - normTruncation a (X j) ω) := by
    refine (Finset.sum_subset (Finset.range_mono hn) fun j _ hj => ?_).symm
    have h6 := hN j (not_lt.1 fun h => hj (Finset.mem_range.2 h))
    rw [normTruncation, indicator_of_mem (show ω ∈ {ω | ‖X j ω‖ ≤ a} from h6), sub_self]
  rw [← h5, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- **Strong law of large numbers for adapted sequences**, with random norming and no moment
assumption. Let `W j > 0` be known at time `j`. Almost surely on the event where `W` increases to
infinity,

* `∑ P(|X j| > W j | ℱ j) < ∞`,
* `∑ Var((X j / W j) 1{|X j| ≤ W j} | ℱ j) < ∞`, and
* `(∑_{j≤n} W j E[(X j / W j) 1{|X j| ≤ W j} | ℱ j]) / W n → 0`,

one has `(∑_{j≤n} X j) / W n → 0`. -/
theorem ae_tendsto_div_of_adapted (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    {W : ℕ → Ω → ℝ} (hWm : ∀ j, StronglyMeasurable[ℱ j] (W j)) (hW0 : ∀ j ω, 0 < W j ω) :
    ∀ᵐ ω ∂μ, Monotone (fun n => W n ω) → Tendsto (fun n => W n ω) atTop atTop →
      BddAbove (range fun n => compensator
        (fun j => {ω | W j ω < |X j ω|}.indicator fun _ => (1 : ℝ)) ℱ μ n ω) →
      BddAbove (range fun n => ∑ j ∈ Finset.range n,
        (Var[normTruncation 1 (fun ω => X j ω / W j ω); μ | ℱ j]) ω) →
      Tendsto (fun n => (∑ j ∈ Finset.range (n + 1),
        W j ω * (μ[normTruncation 1 (fun ω => X j ω / W j ω) | ℱ j]) ω) / W n ω) atTop (𝓝 0) →
      Tendsto (fun n => (∑ j ∈ Finset.range (n + 1), X j ω) / W n ω) atTop (𝓝 0) := by
  have hZm : ∀ j, StronglyMeasurable[ℱ (j + 1)] fun ω => X j ω / W j ω := fun j =>
    ((hXm j).measurable.div ((hWm j).mono (ℱ.mono j.le_succ)).measurable).stronglyMeasurable
  have hset : ∀ j, {ω | 1 < |X j ω / W j ω|} = {ω | W j ω < |X j ω|} := fun j => by
    ext ω
    simp only [mem_ofPred_eq, abs_div, abs_of_pos (hW0 j ω), one_lt_div (hW0 j ω)]
  have h := ae_exists_tendsto_sum_sub_of_bddAbove (μ := μ) (ℱ := ℱ) hZm zero_le_one
  simp only [hset] at h
  filter_upwards [h] with ω h1 h2 h3 h4 h5 h6
  obtain ⟨c, hc⟩ := h1 h4 h5
  have h7 := tendsto_sum_div_of_tendsto_sum_div (b := fun n => W n ω)
    (x := fun j => X j ω - W j ω * (μ[normTruncation 1 (fun ω => X j ω / W j ω) | ℱ j]) ω)
    (fun k => hW0 k ω) h2 h3 (hc.congr fun n => Finset.sum_congr rfl fun j _ => by
      have := (hW0 j ω).ne'
      field_simp)
  have h8 := h7.add h6
  rw [add_zero] at h8
  refine h8.congr fun n => ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  simp only [sub_add_cancel]

/-- **Strong law for martingales with conditional `p`-th moments**, `1 ≤ p ≤ 2` (Hall and Heyde
(1980), Theorem 2.18, equation (2.17), for integrable `|X j / W j|^p`). Let `W j > 0` be known at time `j`. Almost surely on the event where `W`
increases to infinity and `∑ E[|X j / W j|^p | ℱ j] < ∞`, one has `(∑_{j≤n} X j) / W n → 0`.

The book does not assume that `|X j / W j|^p` is integrable. Lean needs this because Mathlib's conditional
expectation of a function that is not integrable is zero. The book's proof has a gap at this point: it says
that `∑ X j / W j` is a martingale, but `X j / W j` need not be integrable, since `W 0` can be close to zero.
The book's theorem is still true, by restriction to the events `{W 0 ≥ 1 / m}`, known at time `0`. -/
theorem ae_tendsto_div_of_bddAbove_compensator_rpow {W : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hp2 : p ≤ 2)
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, Integrable (X j) μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0)
    (hWm : ∀ j, StronglyMeasurable[ℱ j] (W j)) (hW0 : ∀ j ω, 0 < W j ω)
    (hYp : ∀ j, Integrable (fun ω => |X j ω / W j ω| ^ p) μ) :
    ∀ᵐ ω ∂μ, Monotone (fun n => W n ω) → Tendsto (fun n => W n ω) atTop atTop →
      BddAbove (range fun n => compensator (fun j ω => |X j ω / W j ω| ^ p) ℱ μ n ω) →
      Tendsto (fun n => (∑ j ∈ Finset.range (n + 1), X j ω) / W n ω) atTop (𝓝 0) := by
  set Y : ℕ → Ω → ℝ := fun j ω => X j ω / W j ω with hYdef
  have hYm : ∀ j, StronglyMeasurable (Y j) := fun j =>
    ((hXm j).mono (ℱ.le _)).div₀ ((hWm j).mono (ℱ.le _)) fun ω => (hW0 j ω).ne'
  have hY : ∀ j, Integrable (Y j) μ := fun j => by
    refine ((integrable_const (1 : ℝ)).add (hYp j)).mono' (hYm j).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    have h0 := Real.rpow_nonneg (abs_nonneg (Y j ω)) p
    rcases le_total |Y j ω| 1 with h | h
    · exact h.trans (le_add_of_nonneg_right h0)
    · exact (Real.self_le_rpow_of_one_le h hp).trans (le_add_of_nonneg_left zero_le_one)
  have hYmd : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0 := fun j => by
    have e : Y j = fun ω => (W j ω)⁻¹ * X j ω := by funext ω; simp [Y, div_eq_inv_mul]
    have h := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := ℱ j)
      (f := fun ω => (W j ω)⁻¹) (g := X j) ((hWm j).inv₀)
      (by have := hY j; change Integrable (Y j) μ at this; rwa [e] at this) (hX j)
    rw [e]
    refine h.trans ?_
    filter_upwards [hmd j] with ω h; simp [h]
  have hset : ∀ j, {ω | W j ω < |X j ω|} = {ω | 1 < |Y j ω|} := fun j => by
    ext ω
    simp only [mem_ofPred_eq, Y, abs_div, abs_of_pos (hW0 j ω), one_lt_div (hW0 j ω)]
  have hms : ∀ j, MeasurableSet {ω | 1 < |Y j ω|} := fun j =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hYm j).measurable)
  have c1 : ∀ᵐ ω ∂μ, ∀ j, (μ[{ω | W j ω < |X j ω|}.indicator fun _ => (1 : ℝ) | ℱ j]) ω ≤
      (μ[fun ω => |Y j ω| ^ p | ℱ j]) ω := ae_all_iff.2 fun j => by
    rw [hset]
    refine condExp_mono ((integrable_const _).indicator (hms j)) (hYp j) (ae_of_all _ fun ω => ?_)
    by_cases h : 1 < |Y j ω|
    · simpa [indicator, h] using Real.one_le_rpow h.le (by linarith)
    · simpa [indicator, h] using Real.rpow_nonneg (abs_nonneg _) p
  have hT2 : ∀ j, MemLp (normTruncation 1 (Y j)) 2 μ := fun j =>
    MemLp.of_bound (stronglyMeasurable_normTruncation (hYm j) 1).aestronglyMeasurable 1
      (ae_of_all _ (norm_normTruncation_le zero_le_one _))
  have c2 : ∀ᵐ ω ∂μ, ∀ j, (Var[normTruncation 1 (Y j); μ | ℱ j]) ω ≤
      (μ[fun ω => |Y j ω| ^ p | ℱ j]) ω := ae_all_iff.2 fun j => by
    have h2 : μ[normTruncation 1 (Y j) ^ 2 | ℱ j] ≤ᵐ[μ] μ[fun ω => |Y j ω| ^ p | ℱ j] := by
      refine condExp_mono (hT2 j).integrable_sq (hYp j) (ae_of_all _ fun ω => ?_)
      by_cases h : |Y j ω| ≤ 1
      · simp only [Pi.pow_apply, normTruncation, indicator, mem_ofPred_eq, Real.norm_eq_abs, h, ite_true]
        rw [← sq_abs, ← Real.rpow_two]
        rcases (abs_nonneg (Y j ω)).eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by linarith)]
        · exact Real.rpow_le_rpow_of_exponent_ge h0 h hp2
      · simpa [normTruncation, indicator, h] using Real.rpow_nonneg (abs_nonneg _) p
    filter_upwards [condVar_ae_le_condExp_sq (ℱ.le j) (hT2 j), h2] with ω h h' using h.trans h'
  have c3 : ∀ᵐ ω ∂μ, ∀ j, |(μ[normTruncation 1 (Y j) | ℱ j]) ω| ≤
      (μ[fun ω => |Y j ω| ^ p | ℱ j]) ω := ae_all_iff.2 fun j => by
    have h2 := condExp_mono (m := ℱ j) (integrable_indicator_norm (hY j) 1) (hYp j)
      (ae_of_all _ fun ω => by
        change ({ω | 1 < |Y j ω|}.indicator (fun ω => |Y j ω|)) ω ≤ |Y j ω| ^ p
        by_cases h : 1 < |Y j ω|
        · rw [indicator_of_mem (show ω ∈ {ω | 1 < |Y j ω|} from h)]
          exact Real.self_le_rpow_of_one_le h.le hp
        · rw [indicator_of_notMem (show ω ∉ {ω | 1 < |Y j ω|} from h)]
          exact Real.rpow_nonneg (abs_nonneg (Y j ω)) p)
    filter_upwards [ae_norm_condExp_normTruncation_le (hY j) (hYmd j) 1, h2] with ω h h' using h.trans h'
  have c4 : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (μ[fun ω => |Y j ω| ^ p | ℱ j]) ω := ae_all_iff.2 fun j =>
    condExp_nonneg (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) p)
  filter_upwards [ae_tendsto_div_of_adapted (μ := μ) hXm hWm hW0, c1, c2, c3, c4]
    with ω h h1 h2 h3 h4 hm ht ⟨B, hB⟩
  have hB' : ∀ n, ∑ j ∈ Finset.range n, (μ[fun ω => |Y j ω| ^ p | ℱ j]) ω ≤ B := fun n =>
    hB ⟨n, rfl⟩
  refine h hm ht ⟨B, ?_⟩ ⟨B, ?_⟩ ?_
  · rintro _ ⟨n, rfl⟩; exact (Finset.sum_le_sum fun j _ => h1 j).trans (hB' n)
  · rintro _ ⟨n, rfl⟩; exact (Finset.sum_le_sum fun j _ => h2 j).trans (hB' n)
  · have hs : Summable fun j => (μ[normTruncation 1 (Y j) | ℱ j]) ω :=
      Summable.of_norm_bounded (summable_of_sum_range_le h4 hB') h3
    refine tendsto_sum_div_of_tendsto_sum_div (b := fun n => W n ω) (fun k => hW0 k ω) hm ht
      (C := ∑' j, (μ[normTruncation 1 (Y j) | ℱ j]) ω) ?_
    simpa [mul_div_cancel_left₀ _ (hW0 _ ω).ne'] using hs.hasSum.tendsto_sum_nat

end Convergence

/-! ### Moments of order at least two -/

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {p : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem integrable_abs_rpow (hp : 2 ≤ p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |f ω| ^ p) μ := by
  have := hf.integrable_norm_rpow (by simp; linarith) ENNReal.ofReal_ne_top
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using this

/-- For `p ≥ 2` and martingale differences in `L^p`,
`E max_{k ≤ N} |∑_{j<k} X j|^p ≤ 2 C_p N^(p/2 - 1) ∑_{j<N} E|X j|^p`. -/
theorem lintegral_iSup_range_rpow_le_sum (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ ω, (⨆ k ∈ Finset.range (N + 1), ‖∑ j ∈ Finset.range k, X j ω‖ₑ) ^ p ∂μ ≤
      rosenthalConst p * (2 * ENNReal.ofReal ((N : ℝ) ^ (p / 2 - 1) *
        ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ p ∂μ)) := by
  have hX2 : ∀ j, MemLp (X j) 2 μ := fun j => (hX j).mono_exponent (by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp)
  have hi := fun j => integrable_abs_rpow hp (hX j)
  have hp0 : 0 < p := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS0 : 0 ≤ ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ p ∂μ :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun ω => by positivity
  refine (lintegral_iSup_range_rpow_le_rosenthal hXm hX2 hmd hp0 N).trans ?_
  rw [two_mul]
  gcongr
  · -- the conditional variance, by the power mean inequality and conditional Jensen
    have hJ : ∀ j, ∀ᵐ ω ∂μ, (μ[fun ω => X j ω ^ 2 | ℱ j]) ω ^ (p / 2) ≤
        (μ[fun ω => |X j ω| ^ p | ℱ j]) ω := fun j => by
      have e : ∀ ω, (|X j ω ^ 2|) ^ (p / 2) = |X j ω| ^ p := fun ω => by
        rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        congr 1; push_cast; ring
      have h1 := (convexOn_rpow (by linarith : 1 ≤ p / 2)).map_condExp_le (μ := μ) (ℱ.le j)
        (f := fun ω => X j ω ^ 2)
        ((Real.continuous_rpow_const (by linarith)).lowerSemicontinuous.lowerSemicontinuousOn _)
        (ae_of_all _ fun ω => mem_Ici.2 (sq_nonneg _)) isClosed_Ici (hX2 j).integrable_sq
        ((hi j).congr (ae_of_all _ fun ω => by
          rw [Function.comp_apply]; simp only [← e, abs_of_nonneg (sq_nonneg (X j ω))]))
      filter_upwards [h1, condExp_congr_ae (m := ℱ j) (μ := μ) (ae_of_all _ fun ω => by
          rw [Function.comp_apply]; simp only [← e, abs_of_nonneg (sq_nonneg (X j ω))] :
          (fun x : ℝ => x ^ (p / 2)) ∘ (fun ω => X j ω ^ 2) =ᵐ[μ] fun ω => |X j ω| ^ p)]
        with ω h2 h3
      rw [← h3]; exact h2
    have h1 : ∀ᵐ ω ∂μ, compensator (fun j ω => X j ω ^ 2) ℱ μ N ω ^ (p / 2) ≤
        (N : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range N, (μ[fun ω => |X j ω| ^ p | ℱ j]) ω := by
      filter_upwards [ae_all_iff.2 hJ, ae_condExp_nonneg (μ := μ) (ℱ := ℱ)
        (Z := fun j ω => X j ω ^ 2) fun _ _ => sq_nonneg _] with ω h2 h3
      have h4 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.range N)
        (by linarith : 1 ≤ p / 2) (fun j _ => h3 j)
      rw [Finset.card_range] at h4
      exact h4.trans (by gcongr with j _; exact h2 j)
    have h2 : Integrable (fun ω => (N : ℝ) ^ (p / 2 - 1) *
        ∑ j ∈ Finset.range N, (μ[fun ω => |X j ω| ^ p | ℱ j]) ω) μ :=
      (integrable_finsetSum _ fun j _ => integrable_condExp).const_mul _
    have h3 : ∀ᵐ ω ∂μ, 0 ≤ (N : ℝ) ^ (p / 2 - 1) *
        ∑ j ∈ Finset.range N, (μ[fun ω => |X j ω| ^ p | ℱ j]) ω := by
      filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => |X j ω| ^ p)
        fun _ _ => by positivity] with ω h4
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => h4 j)
    refine (lintegral_mono_ae (h1.mono fun ω h => ENNReal.ofReal_le_ofReal h)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal h2 h3, integral_const_mul,
      integral_finsetSum _ fun j _ => integrable_condExp]
    simp_rw [integral_condExp (ℱ.le _)]
    exact le_rfl
  · have h1 : ∀ j, ∫⁻ ω, ‖X j ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, |X j ω| ^ p ∂μ) := fun j => by
      rw [ofReal_integral_eq_lintegral_ofReal (hi j) (ae_of_all _ fun ω => by positivity)]
      refine lintegral_congr fun ω => ?_
      rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    simp_rw [h1]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun ω => by positivity]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hS0
      (Real.one_le_rpow hN1 (by linarith)))

/-- The dyadic sum behind the strong law: `∑_{k : j < 2^k} 2^(-k s) ≤ 2 (j + 1)^(-s)`. -/
private theorem tsum_dyadic_le {s : ℝ} (hs : 1 ≤ s) (j : ℕ) :
    ∑' k : ℕ, (if j < 2 ^ k then ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-s)) else 0) ≤
      ENNReal.ofReal (2 * ((j : ℝ) + 1) ^ (-s)) := by
  classical
  have hex : ∃ k, j < 2 ^ k := ⟨j, Nat.lt_two_pow_self⟩
  set J := Nat.find hex with hJ
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have hterm : ∀ k ∈ Finset.range n,
      (if j < 2 ^ k then ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-s)) else 0) ≤
        ENNReal.ofReal (((j : ℝ) + 1) ^ (-s) * if J ≤ k then (1 / 2 : ℝ) ^ (k - J) else 0) := by
    intro k _
    split_ifs with h1 h2 h2
    · refine ENNReal.ofReal_le_ofReal ?_
      have h3 : (j : ℝ) + 1 ≤ 2 ^ J := by exact_mod_cast Nat.find_spec hex
      have h4 : (2 : ℝ) ^ k = 2 ^ J * 2 ^ (k - J) := by rw [← pow_add, Nat.add_sub_cancel' h2]
      rw [h4, Real.mul_rpow (by positivity) (by positivity)]
      refine mul_le_mul (Real.rpow_le_rpow_of_nonpos hj0 h3 (by linarith)) ?_
        (by positivity) (by positivity)
      calc ((2 : ℝ) ^ (k - J)) ^ (-s) ≤ ((2 : ℝ) ^ (k - J)) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
        _ = _ := by rw [Real.rpow_neg_one, one_div, inv_pow]
    · exact absurd (Nat.find_min' hex h1) h2
    · exact zero_le
    · exact zero_le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs <;> positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_comm 2]
  gcongr
  exact sum_half_pow_sub_le J n

/-- **Strong law of large numbers for martingales in `L^p`, `p ≥ 2`** (Chow): if
`∑ E|X j|^p / (j + 1)^(1 + p/2) < ∞`, then `n⁻¹ ∑_{j<n} X j → 0` almost surely. For `p = 2` this is
the classical condition `∑ E X j² / j² < ∞`. -/
theorem ae_tendsto_div_of_summable_rpow (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0)
    (hsum : Summable fun j : ℕ => (∫ ω, |X j ω| ^ p ∂μ) / ((j : ℝ) + 1) ^ (1 + p / 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, X j ω) / n) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  set e : ℕ → ℝ := fun j => ∫ ω, |X j ω| ^ p ∂μ with he
  have he0 : ∀ j, 0 ≤ e j := fun j => integral_nonneg fun ω => by positivity
  set M : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ⨆ i ∈ Finset.range (2 ^ k + 1), ‖∑ j ∈ Finset.range i, X j ω‖ₑ with hM
  have hMm : ∀ k, Measurable (M k) := fun k =>
    Measurable.biSup _ (Finset.countable_toSet _) fun i _ =>
      (Finset.measurable_fun_sum _ fun j _ => ((hXm j).mono (ℱ.le _)).measurable).eNorm
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-p)) with hc
  -- the weighted sum of the moments of the dyadic maxima is finite
  have h1 : ∑' k, ∫⁻ ω, c k * M k ω ^ p ∂μ ≠ ∞ := by
    have h2 : ∀ k, ∫⁻ ω, c k * M k ω ^ p ∂μ ≤ rosenthalConst p * (2 * ∑' j : ℕ,
        (if j < 2 ^ k then ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(1 + p / 2))) else 0) *
          ENNReal.ofReal (e j)) := fun k => by
      rw [lintegral_const_mul _ ((hMm k).pow_const p)]
      have h3 := lintegral_iSup_range_rpow_le_sum hXm hp hX hmd (Nat.one_le_two_pow (n := k))
      calc c k * ∫⁻ ω, M k ω ^ p ∂μ ≤ c k * (rosenthalConst p * (2 * ENNReal.ofReal
            (((2 ^ k : ℕ) : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range (2 ^ k), e j))) := by gcongr
        _ = rosenthalConst p * (2 * (c k * ENNReal.ofReal
            (((2 ^ k : ℕ) : ℝ) ^ (p / 2 - 1) * ∑ j ∈ Finset.range (2 ^ k), e j))) := by ring
        _ ≤ _ := by
          gcongr
          rw [hc, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
          have h4 : ((2 : ℝ) ^ k) ^ (-p) * ((2 ^ k : ℕ) : ℝ) ^ (p / 2 - 1) =
              ((2 : ℝ) ^ k) ^ (-(1 + p / 2)) := by
            push_cast
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          rw [h4, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
            fun j _ => he0 j, Finset.mul_sum]
          refine le_trans (le_of_eq ?_) (_root_.sum_le_tsum (Finset.range (2 ^ k)))
          exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    refine ne_top_of_le_ne_top ?_ (_root_.tsum_le_tsum h2)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, _root_.tsum_comm]
    refine ENNReal.mul_ne_top (rosenthalConst_ne_top p) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ?_)
    have h5 : ∀ j, ∑' k : ℕ, (if j < 2 ^ k then
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ (-(1 + p / 2))) else 0) * ENNReal.ofReal (e j) ≤
          ENNReal.ofReal (2 * (e j / ((j : ℝ) + 1) ^ (1 + p / 2))) := fun j => by
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul_left (tsum_dyadic_le (by linarith : 1 ≤ 1 + p / 2) j) _).trans
        (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_neg (by positivity)]
      congr 1
      ring
    exact ne_top_of_le_ne_top (hsum.mul_left 2).tsum_ofReal_ne_top (_root_.tsum_le_tsum h5)
  rw [← lintegral_tsum fun k => ((hMm k).pow_const p).const_mul _ |>.aemeasurable] at h1
  filter_upwards [ae_lt_top (Measurable.tsum fun k => ((hMm k).pow_const p).const_mul _)
    h1] with ω h2
  have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top h2.ne
  -- the dyadic maxima, normalized
  have hMt : ∀ k, M k ω ≠ ∞ := fun k => by
    refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun i _ => eNorm_ne_top :
      ∑ i ∈ Finset.range (2 ^ k + 1), ‖∑ j ∈ Finset.range i, X j ω‖ₑ ≠ ∞) ?_
    exact iSup₂_le fun i hi => Finset.single_le_sum (f := fun i =>
      ‖∑ j ∈ Finset.range i, X j ω‖ₑ) (fun _ _ => zero_le) hi
  have h4 : Tendsto (fun k => (M k ω).toReal / 2 ^ k) atTop (𝓝 0) := by
    have h5 : Tendsto (fun k => ((c k * M k ω ^ p) ^ p⁻¹).toReal) atTop (𝓝 0) := by
      have h6 := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp h3
      rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp0)] at h6
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h6
    refine h5.congr fun k => ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp0.le), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp0.ne', ENNReal.rpow_one, ENNReal.toReal_mul, hc,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (inv_nonneg.2 hp0.le),
      ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul (by positivity), neg_mul,
      mul_inv_cancel₀ hp0.ne', Real.rpow_neg_one, mul_comm, div_eq_mul_inv]
  have hlog : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := tendsto_atTop.2 fun b => by
    filter_upwards [eventually_ge_atTop (2 ^ b)] with n hn
    exact Nat.le_log_of_pow_le one_lt_two hn
  have h5 : Tendsto (fun n : ℕ => 2 * ((M (Nat.log 2 n + 1) ω).toReal / 2 ^ (Nat.log 2 n + 1)))
      atTop (𝓝 0) := by
    have := (h4.comp ((tendsto_add_atTop_nat 1).comp
      hlog)).const_mul 2
    simpa using this
  refine squeeze_zero_norm' ?_ h5
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h6 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have h7 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h8 : ‖∑ j ∈ Finset.range n, X j ω‖ ≤ (M (Nat.log 2 n + 1) ω).toReal := by
    rw [← toReal_eNorm]
    refine ENNReal.toReal_mono (hMt _) ?_
    exact le_iSup₂ (f := fun i (_ : i ∈ Finset.range (2 ^ (Nat.log 2 n + 1) + 1)) =>
      ‖∑ j ∈ Finset.range i, X j ω‖ₑ) n (Finset.mem_range.2 (by omega))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h9 : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ']; exact_mod_cast Nat.mul_le_mul_left 2 h7
  rw [norm_div, Real.norm_of_nonneg hn0.le, div_le_iff₀ hn0]
  have h10 : (M (Nat.log 2 n + 1) ω).toReal =
      (M (Nat.log 2 n + 1) ω).toReal / 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := by
    field_simp
  have h11 : 0 ≤ (M (Nat.log 2 n + 1) ω).toReal / 2 ^ (Nat.log 2 n + 1) := by positivity
  calc _ ≤ (M (Nat.log 2 n + 1) ω).toReal := h8
    _ = _ := h10
    _ ≤ (M (Nat.log 2 n + 1) ω).toReal / 2 ^ (Nat.log 2 n + 1) * (2 * n) :=
        mul_le_mul_of_nonneg_left h9 h11
    _ = _ := by rw [← mul_assoc, mul_comm _ (2 : ℝ)]

end Moments

end MartingaleLimit
