/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.LILStability
import MartingaleLimit.StrongLaw
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.IdentDistrib

/-!
# The functional law of the iterated logarithm without bounds on the increments

`ae_functional_iteratedLog` needs increments bounded by a small quantity that is known one step
ahead. This file removes the bound by truncation, and replaces the conditional variance by a general
norming sequence `W`. For i.i.d. variables with mean zero and finite variance the conditions hold, so
Strassen's theorem follows.

## Main statements

* `ae_functional_iteratedLog_of_trunc`: the functional law for adapted sequences, if the truncated and
  centered increments satisfy the conditions of `ae_functional_iteratedLog` and the rest of the partial
  sum is `o(√(W log log W))`. No moment or martingale assumption on the increments is made.
* `ae_functional_iteratedLog_of_condSummable`: integrable martingale differences with random norming and
  truncation levels, under a summability condition on the conditional tails, as in Theorem 3 of Stout.
* `ae_functional_iteratedLog_of_summable`: integrable martingale differences with deterministic norming
  and truncation levels, under a summability condition on the tails.
* `ae_functional_iteratedLog_of_iid`: **Strassen's theorem** for i.i.d. variables with finite variance.
* `ae_limsup_iteratedLog_of_iid`, `ae_liminf_iteratedLog_of_iid`: the law of the iterated logarithm of Hartman and Wintner.

## References

* V. Strassen (1964), *An invariance principle for the law of the iterated logarithm*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 3.
* P. Hartman and A. Wintner (1941), *On the law of the iterated logarithm*, Amer. J. Math. 63.
* W. F. Stout (1970), *A martingale analogue of Kolmogorov's law of the iterated logarithm*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 15.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace MartingaleLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The truncation `X j 1{|X j| ≤ B j}` at a random level. -/
noncomputable def truncAt (B X : ℕ → Ω → ℝ) (j : ℕ) : Ω → ℝ :=
  {ω | |X j ω| ≤ B j ω}.indicator (X j)

theorem abs_truncAt_le (B X : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : |truncAt B X j ω| ≤ |B j ω| := by
  by_cases h : |X j ω| ≤ B j ω
  · rw [truncAt, indicator_of_mem (show ω ∈ {ω | |X j ω| ≤ B j ω} from h)]
    exact h.trans (le_abs_self _)
  · rw [truncAt, indicator_of_notMem (show ω ∉ {ω | |X j ω| ≤ B j ω} from h), abs_zero]
    exact abs_nonneg _

variable [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- **The functional law of the iterated logarithm for adapted sequences, by truncation.** Let `X j` be
known at time `j + 1` and `B j` at time `j`, and let `Z j = X j 1{|X j| ≤ B j}`. Almost surely, the
following holds for every increasing sequence `W` with `W 0 = 0` and `W n → ∞` that is constant only
where `X` vanishes. If

* `(∑_{j<n} Var(Z j | ℱ j)) / W n → 1`,
* `B n ² log log W (n + 1) / W (n + 1) → 0`, and
* `∑_{j<n} (X j - Z j + E[Z j | ℱ j]) = o(√(W n log log W n))`,

then the paths with value `S k / √(2 W n log log W n)` at time `W k / W n`, linear in between, are
relatively compact in `C([0, 1])`, and their limit points are exactly the elements of Strassen's
ball. The sequence `W` may be random. -/
theorem ae_functional_iteratedLog_of_trunc {B : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hZ : ∀ j, MemLp (truncAt B X j) 2 μ) :
    ∀ᵐ ω ∂μ, ∀ W : ℕ → ℝ, Monotone W → W 0 = 0 → (∀ j, W (j + 1) = W j → X j ω = 0) →
      Tendsto W atTop atTop →
      Tendsto (fun n => (∑ j ∈ Finset.range n, (Var[truncAt B X j; μ | ℱ j]) ω) / W n)
        atTop (𝓝 1) →
      Tendsto (fun n => B n ω ^ 2 * Real.log (Real.log (W (n + 1))) / W (n + 1)) atTop (𝓝 0) →
      Tendsto (fun n => (∑ j ∈ Finset.range n,
        (X j ω - truncAt B X j ω + (μ[truncAt B X j | ℱ j]) ω)) / lilBoundary (W n)) atTop (𝓝 0) →
      IsCompact (closure (range fun n => lilScaledPath (X · ω) W n (W n))) ∧
      ∀ y, MapClusterPt y atTop (fun n => lilScaledPath (X · ω) W n (W n)) ↔ y ∈ strassenBall := by
  have hZm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (truncAt B X j) := fun j =>
    (hXm j).indicator (measurableSet_le (continuous_abs.measurable.comp (hXm j).measurable)
      ((hBm j).mono (ℱ.mono j.le_succ)).measurable)
  set Y : ℕ → Ω → ℝ := fun j => truncAt B X j - μ[truncAt B X j | ℱ j] with hY
  have hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j) := fun j =>
    (hZm j).sub (stronglyMeasurable_condExp.mono (ℱ.mono j.le_succ))
  have hY2 : ∀ j, MemLp (Y j) 2 μ := fun j => (hZ j).sub ((hZ j).condExp one_le_two)
  have hYmd : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0 := fun j => by
    have hi := (hZ j).integrable one_le_two
    refine (condExp_sub hi integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp integrable_condExp,
      sub_self]
  have hBa : ∀ j, StronglyMeasurable[ℱ j] fun ω => |B j ω| := fun j =>
    continuous_abs.comp_stronglyMeasurable (hBm j)
  have hmean : ∀ j, ∀ᵐ ω ∂μ, |(μ[truncAt B X j | ℱ j]) ω| ≤ |B j ω| := fun j => by
    filter_upwards [ae_condSecondMoment (ℱ := ℱ) hZ hBa (fun j => ae_of_all _ (abs_truncAt_le B X j)) j,
      condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le j) (hZ j),
      condExp_nonneg (μ := μ) (m := ℱ j) (f := (truncAt B X j - μ[truncAt B X j | ℱ j]) ^ 2)
        (ae_of_all _ fun ω => sq_nonneg _)] with ω h1 h2 h3
    have h4 : (Var[truncAt B X j; μ | ℱ j]) ω = condSecondMoment (truncAt B X) ℱ μ j ω -
      (μ[truncAt B X j | ℱ j]) ω ^ 2 := h2
    have h5 : 0 ≤ (Var[truncAt B X j; μ | ℱ j]) ω := h3
    exact sq_le_sq.1 (by nlinarith [h1.2, sq_abs (B j ω)])
  have hYB : ∀ j, ∀ᵐ ω ∂μ, |Y j ω| ≤ 2 * |B j ω| := fun j => by
    filter_upwards [hmean j] with ω h
    have h1 := abs_sub (truncAt B X j ω) ((μ[truncAt B X j | ℱ j]) ω)
    have h2 := abs_truncAt_le B X j ω
    simp only [hY, Pi.sub_apply]
    linarith
  have hB2 : ∀ j, StronglyMeasurable[ℱ j] fun ω => 2 * |B j ω| := fun j => (hBa j).const_mul 2
  filter_upwards [ae_functional_iteratedLog hYm hY2 hYmd hB2 hYB,
    ae_all_iff.2 (ae_condSecondMoment (ℱ := ℱ) hY2 hB2 hYB),
    ae_all_iff.2 fun j => ae_eq_zero_of_condExp_sq_eq_zero (ℱ.le j) (hY2 j)]
    with ω key hvar hzero W hWm hW0 hWX hW hV hBW hR
  set v : ℕ → ℝ := fun n => compensator (fun j ω => Y j ω ^ 2) ℱ μ n ω with hv
  have hvs : ∀ n, v (n + 1) = v n + condSecondMoment Y ℱ μ n ω := fun n => Finset.sum_range_succ _ _
  have hvm : Monotone v := monotone_nat_of_le_succ fun n => by linarith [hvs n, (hvar n).1]
  have hv0 : v 0 = 0 := Finset.sum_range_zero _
  have hr' : Tendsto (fun n => v n / W n) atTop (𝓝 1) := hV
  have hr : Tendsto (fun n => W n / v n) atTop (𝓝 1) := by simpa using hr'.inv₀ one_ne_zero
  have hvtop : Tendsto v atTop atTop := by
    refine (hr'.pos_mul_atTop one_pos hW).congr' ?_
    filter_upwards [hW.eventually_gt_atTop 0] with n h using div_mul_cancel₀ _ h.ne'
  have hsh := tendsto_add_atTop_nat 1
  have hll := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hsmall : Tendsto (fun n => (2 * |B n ω|) ^ 2 * Real.log (Real.log (v (n + 1))) /
      v (n + 1)) atTop (𝓝 0) := by
    have h1 := ((hBW.mul ((tendsto_loglog_div_loglog hW hr').comp hsh)).mul (hr.comp hsh)).const_mul 4
    simp only [zero_mul, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hsh.eventually (hW.eventually_gt_atTop 0),
      hsh.eventually ((hll.comp hW).eventually_gt_atTop 0),
      hsh.eventually (hvtop.eventually_gt_atTop 0)] with n h2 h3 h4
    simp only [Function.comp_apply] at h3 ⊢
    rw [mul_pow, sq_abs]
    field_simp
    ring
  have hstep : Tendsto (fun n => v (n + 1) / v n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => condSecondMoment Y ℱ μ n ω / v (n + 1)) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hsmall
      · filter_upwards [hsh.eventually (hvtop.eventually_gt_atTop 0)] with n h
        exact div_nonneg (hvar n).1 h.le
      · filter_upwards [hsh.eventually (hvtop.eventually_gt_atTop 0),
          hsh.eventually ((hll.comp hvtop).eventually_ge_atTop 1)] with n h2 h3
        simp only [Function.comp_apply] at h3
        exact div_le_div_of_nonneg_right ((hvar n).2.trans
          (le_mul_of_one_le_right (sq_nonneg _) h3)) h2.le
    have h2 := (h1.const_sub 1).inv₀ (by norm_num)
    rw [sub_zero, inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [hsh.eventually (hvtop.eventually_gt_atTop 0)] with n h3
    have e : 1 - condSecondMoment Y ℱ μ n ω / v (n + 1) = v n / v (n + 1) := by
      rw [eq_div_iff h3.ne', sub_mul, div_mul_cancel₀ _ h3.ne']
      linarith [hvs n]
    rw [e, inv_div]
  have h1 := key hvtop hsmall
  refine isCompact_closure_and_mapClusterPt_iff_of_tendsto_dist
    (tendsto_dist_lilScaledPath hWm hW0 hWX hvm hv0 (fun j hj => hzero j ?_) hvtop hstep hr ?_ h1.1) h1
  · have := hvs j
    change condSecondMoment Y ℱ μ j ω = 0
    linarith
  · refine hR.congr fun n => ?_
    rw [← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hY, Pi.sub_apply]
    ring

/-! ### Random norming -/

/-- **The functional law of the iterated logarithm with random norming and conditional tails.** Let `X j`
be integrable martingale differences, with truncation levels `B j` and norming `b j ≥ 1` known at time
`j`, and let `Z j = X j 1{|X j| ≤ B j}`. Almost surely, on the event where `b` increases to infinity and
`∑ E[|X j - Z j| | ℱ j] / b j < ∞`, the conclusion of `ae_functional_iteratedLog_of_trunc` holds for every
`W` as there with `b n = O(√(W log log W))`, `W = W (n + 1)`; the condition on the remainder is
automatic. Theorem 3 of Stout (1970) is the classical law in this setting, with `W` the conditional
variance; its hypotheses are stated differently and are not derived here. -/
theorem ae_functional_iteratedLog_of_condSummable {B b : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, Integrable (X j) μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hZ : ∀ j, MemLp (truncAt B X j) 2 μ)
    (hbm : ∀ j, StronglyMeasurable[ℱ j] (b j)) (hb1 : ∀ j ω, 1 ≤ b j ω) :
    ∀ᵐ ω ∂μ, Monotone (fun n => b n ω) → Tendsto (fun n => b n ω) atTop atTop →
      BddAbove (range fun n => ∑ j ∈ Finset.range n,
        (μ[fun ω => |X j ω - truncAt B X j ω| | ℱ j]) ω / b j ω) →
      ∀ W : ℕ → ℝ, Monotone W → W 0 = 0 → (∀ j, W (j + 1) = W j → X j ω = 0) →
      Tendsto W atTop atTop →
      Tendsto (fun n => (∑ j ∈ Finset.range n, (Var[truncAt B X j; μ | ℱ j]) ω) / W n)
        atTop (𝓝 1) →
      Tendsto (fun n => B n ω ^ 2 * Real.log (Real.log (W (n + 1))) / W (n + 1)) atTop (𝓝 0) →
      (∃ c, ∀ᶠ n in atTop, b n ω ≤ c * lilBoundary (W (n + 1))) →
      IsCompact (closure (range fun n => lilScaledPath (X · ω) W n (W n))) ∧
      ∀ y, MapClusterPt y atTop (fun n => lilScaledPath (X · ω) W n (W n)) ↔ y ∈ strassenBall := by
  have hb0 : ∀ j ω, 0 < b j ω := fun j ω => one_pos.trans_le (hb1 j ω)
  have hZi : ∀ j, Integrable (truncAt B X j) μ := fun j => (hZ j).integrable one_le_two
  have hXs : ∀ j, StronglyMeasurable (X j) := fun j => (hXm j).mono (ℱ.le _)
  have hZm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (truncAt B X j) := fun j =>
    (hXm j).indicator ((continuous_abs.comp_stronglyMeasurable (hXm j)).measurableSet_le
      ((hBm j).mono (ℱ.mono j.le_succ)))
  set D : ℕ → Ω → ℝ := fun j => X j - truncAt B X j + μ[truncAt B X j | ℱ j] with hD
  have hdi : ∀ j, Integrable (X j - truncAt B X j) μ := fun j => (hX j).sub (hZi j)
  have hDi : ∀ j, Integrable (D j) μ := fun j => (hdi j).add integrable_condExp
  have hDm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (D j) := fun j =>
    ((hXm j).sub (hZm j)).add (stronglyMeasurable_condExp.mono (ℱ.mono j.le_succ))
  have hDmd : ∀ j, μ[D j | ℱ j] =ᵐ[μ] 0 := fun j => by
    filter_upwards [condExp_add (hdi j) (integrable_condExp (μ := μ) (m := ℱ j)
      (f := truncAt B X j)) (ℱ j), condExp_sub (hX j) (hZi j) (ℱ j), hmd j] with ω h1 h2 h3
    rw [condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp integrable_condExp] at h1
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 h3 ⊢
    rw [hD]; dsimp only
    rw [h1, h2, h3]; ring
  set A : ℕ → Ω → ℝ := fun j ω => |X j ω - truncAt B X j ω| with hA
  have hAi : ∀ j, Integrable (A j) μ := fun j => (hdi j).abs
  have hm : ∀ j, ∀ᵐ ω ∂μ, |(μ[truncAt B X j | ℱ j]) ω| ≤ (μ[A j | ℱ j]) ω := fun j => by
    have h1 := condExp_mono (m := ℱ j) (hdi j) (hAi j) (ae_of_all _ fun ω => le_abs_self _)
    have h2 := condExp_mono (m := ℱ j) (hdi j).neg (hAi j) (ae_of_all _ fun ω => neg_le_abs _)
    filter_upwards [h1, h2, condExp_sub (hX j) (hZi j) (ℱ j),
      condExp_neg (X j - truncAt B X j) (ℱ j), hmd j] with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h3 h4 h5
    rw [h4, h3, h5] at h2
    rw [h3, h5] at h1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hbi : ∀ j, StronglyMeasurable[ℱ j] fun ω => (b j ω)⁻¹ := fun j =>
    ((hbm j).measurable.inv).stronglyMeasurable
  have hbd : ∀ j ω, ‖(b j ω)⁻¹‖ ≤ 1 := fun j ω => by
    rw [Real.norm_of_nonneg (inv_nonneg.2 (hb0 j ω).le)]; exact inv_le_one_of_one_le₀ (hb1 j ω)
  have hmul : ∀ j (f : Ω → ℝ), Integrable f μ → Integrable (fun ω => (b j ω)⁻¹ * f ω) μ :=
    fun j f hf => hf.bdd_mul ((hbi j).mono (ℱ.le j)).aestronglyMeasurable (ae_of_all _ (hbd j))
  have e : ∀ j ω, |D j ω / b j ω| ^ (1 : ℝ) = (b j ω)⁻¹ * |D j ω| := fun j ω => by
    rw [Real.rpow_one, abs_div, abs_of_pos (hb0 j ω), div_eq_inv_mul]
  have hc : ∀ j, ∀ᵐ ω ∂μ, (μ[fun ω => |D j ω / b j ω| ^ (1 : ℝ) | ℱ j]) ω ≤
      2 * ((μ[A j | ℱ j]) ω / b j ω) := fun j => by
    have h1 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (hbi j) (g := fun ω => |D j ω|)
      (hmul j _ (hDi j).abs) (hDi j).abs
    have h2 : μ[fun ω => |D j ω| | ℱ j] ≤ᵐ[μ] μ[A j + μ[A j | ℱ j] | ℱ j] := by
      refine condExp_mono (hDi j).abs ((hAi j).add integrable_condExp) ?_
      filter_upwards [hm j] with ω h
      exact (abs_add_le _ _).trans (add_le_add le_rfl h)
    have h3 := condExp_add (hAi j) (integrable_condExp (μ := μ) (m := ℱ j) (f := A j)) (ℱ j)
    rw [condExp_of_stronglyMeasurable (ℱ.le j) stronglyMeasurable_condExp integrable_condExp] at h3
    simp_rw [e]
    filter_upwards [h1, h2, h3] with ω h1 h2 h3
    refine (le_of_eq h1).trans ?_
    rw [h3] at h2
    simp only [Pi.mul_apply, Pi.add_apply] at h2 ⊢
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 (hb0 j ω), mul_le_mul_of_nonneg_left h2 (inv_pos.2 (hb0 j ω)).le]
  filter_upwards [ae_functional_iteratedLog_of_trunc hXm hBm hZ, ae_all_iff.2 hc,
    ae_tendsto_div_of_bddAbove_compensator_rpow (μ := μ) (p := 1) le_rfl one_le_two hDm hDi hDmd hbm
      hb0 (fun j => by simp_rw [e]; exact hmul j _ (hDi j).abs)] with ω key h1 h2
  rintro hmono htop ⟨M, hM⟩ W hW hW0 hWX hWt hV hB ⟨c, hcW⟩
  refine key W hW hW0 hWX hWt hV hB ?_
  have h3 := h2 hmono htop ⟨2 * M, by
    rintro _ ⟨n, rfl⟩
    refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hM ⟨n, rfl⟩) two_pos.le⟩
  refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero_norm' ?_ (by simpa using h3.abs.const_mul |c|))
  filter_upwards [hcW, ((tendsto_lilBoundary.comp hWt).comp
    (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0] with n h4 h5
  have h5 : 0 < lilBoundary (W (n + 1)) := h5
  have h6 : b n ω ≤ |c| * lilBoundary (W (n + 1)) :=
    h4.trans (mul_le_mul_of_nonneg_right (le_abs_self c) h5.le)
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg h5.le, abs_div, abs_of_pos (hb0 n ω),
    ← mul_div_assoc, div_le_div_iff₀ h5 (hb0 n ω)]
  calc _ ≤ |∑ j ∈ Finset.range (n + 1), D j ω| * (|c| * lilBoundary (W (n + 1))) :=
        mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    _ = _ := by ring

/-! ### Deterministic norming -/

omit [IsProbabilityMeasure μ] in
/-- Nonnegative variables with summable integrals are almost surely summable. -/
private theorem ae_summable_of_summable_integral {D : ℕ → Ω → ℝ} (hD : ∀ j, Integrable (D j) μ)
    (h0 : ∀ j, 0 ≤ᵐ[μ] D j) (hs : Summable fun j => ∫ ω, D j ω ∂μ) :
    ∀ᵐ ω ∂μ, Summable fun j => D j ω := by
  have h1 : ∫⁻ ω, ∑' j, ENNReal.ofReal (D j ω) ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun j => (hD j).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hD _) (h0 _)]
    exact hs.tsum_ofReal_ne_top
  have hm : ∀ j, AEMeasurable (fun ω => ENNReal.ofReal (D j ω)) μ := fun j =>
    (hD j).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have h2 := ae_lt_top' (by fun_prop) h1
  filter_upwards [h2, ae_all_iff.2 h0] with ω h3 h4
  have h5 := ENNReal.summable_toReal h3.ne
  exact h5.congr fun j => ENNReal.toReal_ofReal (h4 j)

/-- `√(2 s log log s)` with `s` replaced by `e^e` below that value. -/
private noncomputable def posBoundary (s : ℝ) : ℝ := lilBoundary (max s (Real.exp (Real.exp 1)))

private theorem one_le_posBoundary (s : ℝ) : 1 ≤ posBoundary s := by
  have h0 : Real.exp 1 ≤ Real.exp (Real.exp 1) :=
    Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp 1])
  refine le_trans ?_ (lilBoundary_mono h0 (le_max_right s _))
  rw [lilBoundary, Real.log_exp, Real.log_exp]
  refine Real.one_le_sqrt.2 ?_
  have := Real.add_one_le_exp (Real.exp 1)
  have := Real.add_one_le_exp 1
  linarith

private theorem posBoundary_mono : Monotone posBoundary := fun s t h =>
  lilBoundary_mono ((Real.exp_le_exp.2 (by linarith [Real.add_one_le_exp 1])).trans
    (le_max_right s _)) (max_le_max_right _ h)

private theorem posBoundary_eq {s : ℝ} (h : Real.exp (Real.exp 1) ≤ s) :
    posBoundary s = lilBoundary s := by rw [posBoundary, max_eq_left h]

/-- **The functional law of the iterated logarithm with deterministic norming.** Let `X j` be
integrable martingale differences, `s` an increasing sequence with `s 0 = 0` and `s n → ∞` that
is constant only where `X` vanishes, and `β` a sequence of truncation levels with `β n ² log log s (n + 1) / s (n + 1) → 0`. If
`∑ E[|X j| 1{|X j| > β j}] / √(2 s log log s) < ∞`, with `s = s (j + 1)` in the `j`-th term, and the
conditional variances of the truncated variables satisfy `∑_{j<n} Var(X j 1{|X j| ≤ β j} | ℱ j) / s n →
1` almost surely, then almost surely the paths with value `S k / √(2 s n log log s n)` at time
`s k / s n` are relatively compact, and their limit points are the elements of Strassen's ball. -/
theorem ae_functional_iteratedLog_of_summable
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, Integrable (X j) μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {s β : ℕ → ℝ} (hs : Monotone s) (hs0 : s 0 = 0)
    (hsX : ∀ j, s (j + 1) = s j → X j =ᵐ[μ] 0) (hstop : Tendsto s atTop atTop)
    (hβ : Tendsto (fun n => β n ^ 2 * Real.log (Real.log (s (n + 1))) / s (n + 1)) atTop (𝓝 0))
    (hsum : Summable fun j => (∫ ω, {ω | β j < |X j ω|}.indicator (fun ω => |X j ω|) ω ∂μ) /
      lilBoundary (s (j + 1)))
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ j ∈ Finset.range n,
      (Var[truncAt (fun j _ => β j) X j; μ | ℱ j]) ω) / s n) atTop (𝓝 1)) :
    ∀ᵐ ω ∂μ, IsCompact (closure (range fun n => lilScaledPath (X · ω) s n (s n))) ∧
      ∀ y, MapClusterPt y atTop (fun n => lilScaledPath (X · ω) s n (s n)) ↔ y ∈ strassenBall := by
  have hXs : ∀ j, StronglyMeasurable (X j) := fun j => (hXm j).mono (ℱ.le _)
  set Z : ℕ → Ω → ℝ := truncAt (fun j _ => β j) X with hZdef
  have hZm : ∀ j, StronglyMeasurable (Z j) := fun j =>
    (hXs j).indicator (measurableSet_le (continuous_abs.measurable.comp (hXs j).measurable)
      measurable_const)
  have hZ : ∀ j, MemLp (Z j) 2 μ := fun j =>
    MemLp.of_bound (hZm j).aestronglyMeasurable |β j| (ae_of_all _ (abs_truncAt_le _ X j))
  set R : ℕ → Ω → ℝ := fun j => {ω | β j < |X j ω|}.indicator fun ω => |X j ω| with hR
  have hset : ∀ j, MeasurableSet {ω | β j < |X j ω|} := fun j =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hXs j).measurable)
  have hRi : ∀ j, Integrable (R j) μ := fun j => (hX j).abs.indicator (hset j)
  have hR0 : ∀ j ω, 0 ≤ R j ω := fun j ω => indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hXZ : ∀ j ω, |X j ω - Z j ω| ≤ R j ω := fun j ω => by
    by_cases h : |X j ω| ≤ β j
    · have e : Z j ω = X j ω := indicator_of_mem (show ω ∈ {ω | |X j ω| ≤ β j} from h) _
      rw [e, sub_self, abs_zero]
      exact hR0 j ω
    · have e : Z j ω = 0 := indicator_of_notMem (show ω ∉ {ω | |X j ω| ≤ β j} from h) _
      have e' : R j ω = |X j ω| :=
        indicator_of_mem (show ω ∈ {ω | β j < |X j ω|} from not_le.1 h) _
      rw [e, e', sub_zero]
  have hmean : ∀ j, ∀ᵐ ω ∂μ, |(μ[Z j | ℱ j]) ω| ≤ (μ[R j | ℱ j]) ω := fun j => by
    have hZi := (hZ j).integrable one_le_two
    have hd : Integrable (X j - Z j) μ := (hX j).sub hZi
    have h1 := condExp_mono (m := ℱ j) hd (hRi j)
      (ae_of_all _ fun ω => (le_abs_self _).trans (hXZ j ω))
    have h2 := condExp_mono (m := ℱ j) hd.neg (hRi j)
      (ae_of_all _ fun ω => (neg_le_abs _).trans (hXZ j ω))
    filter_upwards [h1, h2, condExp_sub (hX j) hZi (ℱ j), condExp_neg (X j - Z j) (ℱ j), hmd j]
      with ω h1 h2 h3 h4 h5
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at h3 h4 h5
    rw [h4, h3, h5] at h2
    rw [h3, h5] at h1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set b : ℕ → ℝ := fun j => posBoundary (s (j + 1)) with hb
  have hb0 : ∀ j, 0 < b j := fun j => one_pos.trans_le (one_le_posBoundary _)
  have hbm : Monotone b := fun i j h => posBoundary_mono (hs (Nat.succ_le_succ h))
  have hsh := tendsto_add_atTop_nat 1
  have hbeq : ∀ᶠ j in atTop, b j = lilBoundary (s (j + 1)) := by
    filter_upwards [hsh.eventually (hstop.eventually_ge_atTop (Real.exp (Real.exp 1)))] with j h
    exact posBoundary_eq h
  have hbtop : Tendsto b atTop atTop :=
    ((tendsto_lilBoundary.comp hstop).comp hsh).congr' (hbeq.mono fun j h => h.symm)
  have hsum' : Summable fun j => (∫ ω, R j ω ∂μ) / b j := by
    refine (summable_congr_cofinite ?_).1 hsum
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hbeq] with j h
    rw [h]
  have hD : ∀ᵐ ω ∂μ, Summable fun j => (R j ω + (μ[R j | ℱ j]) ω) / b j := by
    refine ae_summable_of_summable_integral (fun j => ((hRi j).add integrable_condExp).div_const _)
      (fun j => ?_) ?_
    · filter_upwards [condExp_nonneg (μ := μ) (m := ℱ j) (ae_of_all _ (hR0 j))] with ω h
      exact div_nonneg (add_nonneg (hR0 j ω) h) (hb0 j).le
    · refine (hsum'.mul_left 2).congr fun j => ?_
      rw [integral_div, integral_add (hRi j) integrable_condExp, integral_condExp (ℱ.le j)]
      ring
  filter_upwards [ae_functional_iteratedLog_of_trunc (μ := μ) (B := fun j _ => β j) hXm
    (fun _ => stronglyMeasurable_const) hZ, hD, hV, ae_all_iff.2 hmean,
    ae_all_iff.2 fun j => ae_all_iff.2 (hsX j)] with ω key h1 h2 h3 hflat
  refine key s hs hs0 hflat hstop h2 hβ ?_
  have h4 : Tendsto (fun n => (∑ j ∈ Finset.range (n + 1), (R j ω + (μ[R j | ℱ j]) ω)) / b n)
      atTop (𝓝 0) := by
    refine tendsto_sum_div_of_tendsto_sum_div hb0 hbm hbtop
      (C := ∑' j, (R j ω + (μ[R j | ℱ j]) ω) / b j) h1.hasSum.tendsto_sum_nat
  refine (tendsto_add_atTop_iff_nat 1).1 (squeeze_zero_norm' ?_ h4)
  filter_upwards [hbeq] with n h5
  rw [← h5, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (hb0 n).le]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)) (hb0 n).le
  exact (abs_add_le _ _).trans (add_le_add (hXZ j ω) (h3 j))

/-! ### Truncation levels for a variable with finite variance -/

/-- A diagonal choice from countably many convergent series. -/
private theorem exists_diagonal {f : ℕ → ℕ → ℝ} (h0 : ∀ m j, 0 ≤ f m j)
    (hf : ∀ m, Summable (f m)) {P : ℕ → ℕ → Prop} (hP : ∀ m, ∀ᶠ j in atTop, P m j) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ (Summable fun j => f (m j) j) ∧
      ∀ᶠ j in atTop, P (m j) j := by
  classical
  have h1 : ∀ m, ∃ N : ℕ, (∀ j ≥ N, P m j) ∧
      ∀ t : Finset ℕ, (∀ j ∈ t, N ≤ j) → ∑ j ∈ t, f m j ≤ (1 / 2) ^ m := fun m => by
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hP m)
    obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.1 (hf m) ((1 / 2) ^ m) (by positivity)
    refine ⟨max N₁ (u.sup id + 1), fun j hj => hN₁ j ((le_max_left _ _).trans hj), fun t ht => ?_⟩
    refine (le_abs_self _).trans (hu t (Finset.disjoint_left.2 fun j hj hju => ?_)).le
    have h2 := (le_max_right _ _).trans (ht j hj)
    have h3 : j ≤ u.sup id := Finset.le_sup (f := id) hju
    omega
  choose N hNP hN using h1
  set m : ℕ → ℕ := fun j => Nat.findGreatest (fun k => N k ≤ j) j with hm
  have hmj : ∀ j, N 0 ≤ j → N (m j) ≤ j := fun j hj =>
    Nat.findGreatest_spec (P := fun k => N k ≤ j) (Nat.zero_le j) hj
  refine ⟨m, tendsto_atTop.2 fun M => ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (N M)] with j h2 h3
    exact Nat.le_findGreatest h2 h3
  · rw [← summable_nat_add_iff (N 0)]
    refine summable_of_sum_range_le (c := 2) (fun j => h0 _ _) fun K => ?_
    have hmap : ∀ j ∈ Finset.range K, m (j + N 0) ∈ Finset.range (K + N 0) := fun j hj => by
      have h2 : m (j + N 0) ≤ j + N 0 := Nat.findGreatest_le _
      have h3 := Finset.mem_range.1 hj
      exact Finset.mem_range.2 (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine (Finset.sum_le_sum fun k _ => ?_).trans
      (sum_geometric_two_le (K + N 0))
    have h2 : ∑ j ∈ Finset.range K with m (j + N 0) = k, f (m (j + N 0)) (j + N 0) =
        ∑ i ∈ ({j ∈ Finset.range K | m (j + N 0) = k} : Finset ℕ).map (addRightEmbedding (N 0)), f k i := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(Finset.mem_filter.1 hj).2]
      rfl
    rw [h2]
    refine hN k _ fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    have h3 := hmj (j + N 0) (Nat.le_add_left _ _)
    rw [(Finset.mem_filter.1 hj).2] at h3
    exact h3
  · filter_upwards [eventually_ge_atTop (N 0)] with j hj
    exact hNP _ _ (hmj j hj)

/-- The sum of `a j` over the indices where `a 0 + … + a j < y` is at most `y`. -/
private theorem sum_ite_lt_le {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) {y : ℝ} (hy : 0 ≤ y) (N : ℕ) :
    ∑ j ∈ Finset.range N, (if ∑ i ∈ Finset.range (j + 1), a i < y then a j else 0) ≤ y := by
  induction N with
  | zero => simpa using hy
  | succ N ih =>
    by_cases h : ∑ i ∈ Finset.range (N + 1), a i < y
    · refine (Finset.sum_le_sum fun j _ => ?_).trans h.le
      split_ifs
      exacts [le_rfl, ha j]
    · rw [Finset.sum_range_succ, ite_eq_right h, add_zero]
      exact ih

private theorem sum_inv_sqrt_le (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / √((i : ℝ) + 1) ≤ 2 * √n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ n + 1 by positivity)
    have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have h4 : 1 / √((n : ℝ) + 1) ≤ 2 * √((n : ℝ) + 1) - 2 * √n := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (√((n : ℝ) + 1) - √n)]
    push_cast
    linarith

/-- The sums `∑_{i≤j} 1 / √(2 s log log s)`, `s = τ (i + 1)`, are of the order `√(s / log log s)`. -/
private theorem eventually_sum_inv_le {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ j : ℕ in atTop, (∑ i ∈ Finset.range (j + 1), 1 / posBoundary (τ * ((i : ℝ) + 1))) ^ 2 *
      Real.log (Real.log (τ * ((j : ℝ) + 1))) / (τ * ((j : ℝ) + 1)) ≤ (4 / τ) ^ 2 := by
  have hS : Tendsto (fun j : ℕ => τ * ((j : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hτ
  have hq : Tendsto (fun s : ℝ => √(√s)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop
  filter_upwards [hS.eventually eventually_loglog_le, hS.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hS).eventually_gt_atTop 0,
    ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hS).eventually_ge_atTop
      (4 * Real.log 4 + 1),
    (hq.comp hS).eventually_ge_atTop (Real.exp (Real.exp 1))] with j h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h3 h4 h5
  set S := τ * ((j : ℝ) + 1) with hSdef
  set L := Real.log (Real.log S) with hL
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := by linarith
  have hS0 : 0 < S := by linarith
  have hqS : √(√S) ≤ √(S / L) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hL0]
    calc √S * L ≤ √S * √S := by gcongr; exact h1.1
      _ = S := Real.mul_self_sqrt hS0.le
  have hterm : ∀ i ∈ Finset.range (j + 1), 1 / posBoundary (τ * ((i : ℝ) + 1)) ≤
      √2 / (√τ * √L) * (1 / √((i : ℝ) + 1)) +
        (if ∑ k ∈ Finset.range (i + 1), (1 : ℝ) < √(√S) / τ then 1 else 0) := fun i _ => by
    have hi : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hu : 0 < τ * ((i : ℝ) + 1) := by positivity
    have hp : 0 ≤ √2 / (√τ * √L) * (1 / √((i : ℝ) + 1)) := by positivity
    split_ifs with h
    · have := one_le_posBoundary (τ * ((i : ℝ) + 1))
      have : 1 / posBoundary (τ * ((i : ℝ) + 1)) ≤ 1 := by
        rw [div_le_one (by linarith)]; exact this
      linarith
    · have h6 : √(√S) ≤ τ * ((i : ℝ) + 1) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, not_lt] at h
        rw [div_le_iff₀ hτ] at h
        push_cast at h
        linarith
      have h7 : Real.log S / 4 ≤ Real.log (τ * ((i : ℝ) + 1)) := by
        have := Real.log_le_log (Real.sqrt_pos.2 (Real.sqrt_pos.2 hS0)) h6
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hS0.le] at this
        linarith
      have h8 : L / 4 ≤ Real.log (Real.log (τ * ((i : ℝ) + 1))) := by
        have := Real.log_le_log (by positivity) h7
        rw [Real.log_div h3.ne' (by norm_num)] at this
        linarith
      rw [add_zero, posBoundary_eq (h5.trans h6)]
      have h9 : √(τ * ((i : ℝ) + 1) * (L / 2)) ≤ lilBoundary (τ * ((i : ℝ) + 1)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      refine (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) h9).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hu.le, Real.sqrt_mul hτ.le, Real.sqrt_div hL0.le]
      have := Real.sqrt_pos.2 hτ
      have := Real.sqrt_pos.2 hL0
      have := Real.sqrt_pos.2 hi
      field_simp
  have hsum := (Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib
  rw [← Finset.mul_sum] at hsum
  have h6 := sum_ite_lt_le (a := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    (show 0 ≤ √(√S) / τ by positivity) (j + 1)
  have h7 := sum_inv_sqrt_le (j + 1)
  push_cast at h7
  have h8 : √2 / (√τ * √L) * (2 * √((j : ℝ) + 1)) = 2 * √2 / τ * √(S / L) := by
    rw [Real.sqrt_div hS0.le, hSdef, Real.sqrt_mul hτ.le]
    have h9 := Real.sqrt_pos.2 hτ
    have h10 := Real.sqrt_pos.2 hL0
    have h11 := Real.mul_self_sqrt hτ.le
    field_simp
    rw [sq, h11]
  have h9 : √2 ≤ 3 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hc : ∑ i ∈ Finset.range (j + 1), 1 / posBoundary (τ * ((i : ℝ) + 1)) ≤
      4 / τ * √(S / L) := by
    have h10 : √2 / (√τ * √L) * ∑ i ∈ Finset.range (j + 1), 1 / √((i : ℝ) + 1) ≤
        2 * √2 / τ * √(S / L) := by
      rw [← h8]; gcongr
    have h11 : 2 * √2 / τ * √(S / L) ≤ 3 / τ * √(S / L) := by gcongr; linarith
    have h12 : √(√S) / τ ≤ 1 / τ * √(S / L) := by
      rw [div_mul_eq_mul_div, one_mul]; gcongr
    calc _ ≤ 3 / τ * √(S / L) + 1 / τ * √(S / L) := by linarith
      _ = _ := by ring
  have hc0 : 0 ≤ ∑ i ∈ Finset.range (j + 1), 1 / posBoundary (τ * ((i : ℝ) + 1)) :=
    Finset.sum_nonneg fun i _ =>
      (one_div_pos.2 (one_pos.trans_le (one_le_posBoundary (τ * ((i : ℝ) + 1))))).le
  rw [mul_div_assoc]
  calc _ ≤ (4 / τ * √(S / L)) ^ 2 * (L / S) := by gcongr
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp

/-- For a square-integrable variable there are truncation levels that are small enough for the bounded
law and large enough for the tails to be negligible. -/
private theorem exists_truncation {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ β : ℕ → ℝ, Tendsto β atTop atTop ∧
      Tendsto (fun n : ℕ => β n ^ 2 * Real.log (Real.log (τ * ((n + 1 : ℕ) : ℝ))) /
        (τ * ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) ∧
      Summable fun j : ℕ => (∫ ω, {ω | β j < |Y ω|}.indicator (fun ω => |Y ω|) ω ∂μ) /
        lilBoundary (τ * ((j + 1 : ℕ) : ℝ)) := by
  set a : ℕ → ℝ := fun i => 1 / posBoundary (τ * ((i : ℝ) + 1)) with ha
  have hpb : ∀ i : ℕ, 0 < posBoundary (τ * ((i : ℝ) + 1)) := fun i =>
    one_pos.trans_le (one_le_posBoundary _)
  have ha0 : ∀ i, 0 < a i := fun i => one_div_pos.2 (hpb i)
  set c : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j + 1), a i with hc
  have hS : Tendsto (fun j : ℕ => τ * ((j : ℝ) + 1)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop hτ
  have hbeq : ∀ᶠ j : ℕ in atTop,
      posBoundary (τ * ((j : ℝ) + 1)) = lilBoundary (τ * ((j : ℝ) + 1)) := by
    filter_upwards [hS.eventually_ge_atTop (Real.exp (Real.exp 1))] with j h using posBoundary_eq h
  have hctop : Tendsto c atTop atTop := by
    have hq : Tendsto (fun s : ℝ => √(√s) / (2 * τ)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).atTop_div_const (by positivity)
    refine tendsto_atTop_mono' _ ?_ (hq.comp hS)
    filter_upwards [hbeq, hS.eventually eventually_loglog_le, hS.eventually_gt_atTop 0]
      with j h1 h2 h3
    have h4 : ((j : ℝ) + 1) * a j ≤ c j := by
      have : ∑ _i ∈ Finset.range (j + 1), a j ≤ c j := by
        refine Finset.sum_le_sum fun i hi => ?_
        refine one_div_le_one_div_of_le (hpb i) (posBoundary_mono ?_)
        have : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
      simpa using this
    refine le_trans ?_ h4
    simp only [Function.comp_apply, ha]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (hpb j), h1]
    set S := τ * ((j : ℝ) + 1) with hSd
    have h5 : lilBoundary S ≤ 2 * (√S * √(√S)) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, mul_pow, Real.sq_sqrt h3.le, Real.sq_sqrt (Real.sqrt_nonneg _)]
      nlinarith [h2.1, mul_le_mul_of_nonneg_left h2.1 h3.le, mul_nonneg h3.le (Real.sqrt_nonneg S)]
    calc √(√S) * lilBoundary S ≤ √(√S) * (2 * (√S * √(√S))) := by gcongr
      _ = 2 * (√S * (√(√S) * √(√S))) := by ring
      _ = 2 * S := by rw [Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt h3.le]
      _ = _ := by rw [hSd]; ring
  -- the tails are summable at the levels `c j / (m + 1)`
  set f : ℕ → ℕ → ℝ := fun m j =>
    (∫ ω, {ω | c j / ((m : ℝ) + 1) < |Y ω|}.indicator (fun ω => |Y ω|) ω ∂μ) * a j with hf
  have hYi : Integrable (fun ω => |Y ω|) μ := (hY.integrable one_le_two).abs
  have hset : ∀ r : ℝ, NullMeasurableSet {ω | r < |Y ω|} μ := fun r =>
    nullMeasurableSet_lt aemeasurable_const hYi.aestronglyMeasurable.aemeasurable
  have hf0 : ∀ m j, 0 ≤ f m j := fun m j => mul_nonneg
    (integral_nonneg fun ω => indicator_nonneg (fun _ _ => abs_nonneg _) _) (ha0 j).le
  have hfs : ∀ m, Summable (f m) := fun m => by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine summable_of_sum_range_le (c := ∫ ω, ((m : ℝ) + 1) * Y ω ^ 2 ∂μ) (hf0 m) fun N => ?_
    have hi : ∀ j ∈ Finset.range N, Integrable (fun ω =>
        {ω | c j / ((m : ℝ) + 1) < |Y ω|}.indicator (fun ω => |Y ω|) ω * a j) μ := fun j _ =>
      (hYi.indicator₀ (hset _)).mul_const _
    simp only [hf, ← integral_mul_const]
    rw [← integral_finsetSum _ hi]
    refine integral_mono (integrable_finsetSum _ hi) (hY.integrable_sq.const_mul _) fun ω => ?_
    have h1 := sum_ite_lt_le (fun j => (ha0 j).le)
      (show 0 ≤ ((m : ℝ) + 1) * |Y ω| by positivity) N
    calc ∑ j ∈ Finset.range N,
          {ω | c j / ((m : ℝ) + 1) < |Y ω|}.indicator (fun ω => |Y ω|) ω * a j =
        |Y ω| * ∑ j ∈ Finset.range N, (if c j < ((m : ℝ) + 1) * |Y ω| then a j else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [indicator_apply, mem_ofPred_eq, div_lt_iff₀' hm]
          split_ifs <;> simp
      _ ≤ |Y ω| * (((m : ℝ) + 1) * |Y ω|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = ((m : ℝ) + 1) * Y ω ^ 2 := by rw [← sq_abs (Y ω)]; ring
  obtain ⟨m, hmtop, hsum, hmc⟩ := exists_diagonal hf0 hfs
    (P := fun m j => ((m : ℝ) + 1) ^ 2 ≤ c j) fun m => hctop.eventually_ge_atTop _
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => (ha0 i).le
  refine ⟨fun j => c j / ((m j : ℝ) + 1), ?_, ?_, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (Real.tendsto_sqrt_atTop.comp hctop)
    filter_upwards [hmc] with j h
    have h1 : (m j : ℝ) + 1 ≤ √(c j) := Real.le_sqrt_of_sq_le h
    simp only [Function.comp_apply]
    rw [le_div_iff₀ (by positivity)]
    calc √(c j) * ((m j : ℝ) + 1) ≤ √(c j) * √(c j) := by gcongr
      _ = c j := Real.mul_self_sqrt (hc0 j)
  · have h1 : Tendsto (fun j => (4 / τ) ^ 2 * (1 / ((m j : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hmtop
      simpa using this.const_mul ((4 / τ) ^ 2)
    have hll := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp hS
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [hll.eventually_ge_atTop 0] with j h
      simp only [Function.comp_apply] at h
      push_cast
      positivity
    · filter_upwards [eventually_sum_inv_le hτ, hll.eventually_ge_atTop 0] with j h h'
      simp only [Function.comp_apply] at h'
      push_cast
      have h2 : (1 : ℝ) ≤ (m j : ℝ) + 1 := by linarith [(m j).cast_nonneg (α := ℝ)]
      have e : (c j / ((m j : ℝ) + 1)) ^ 2 * Real.log (Real.log (τ * ((j : ℝ) + 1))) /
          (τ * ((j : ℝ) + 1)) = c j ^ 2 * Real.log (Real.log (τ * ((j : ℝ) + 1))) /
          (τ * ((j : ℝ) + 1)) * (1 / ((m j : ℝ) + 1) ^ 2) := by
        field_simp
      rw [e]
      refine mul_le_mul h ?_ (by positivity) (by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · refine (summable_congr_cofinite ?_).1 hsum
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hbeq] with j h
    simp only [hf, ha]
    push_cast
    rw [h, mul_one_div]

/-! ### Independent and identically distributed variables -/

/-- The filtration generated by the first variables: the `j`-th σ-field is that of `X 0, …,
X (j - 1)`. -/
private def pastFiltration (X : ℕ → Ω → ℝ) (hX : ∀ j, Measurable (X j)) : Filtration ℕ mΩ where
  seq k := ⨆ i ∈ Iio k, MeasurableSpace.comap (X i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi => lt_of_lt_of_le hi h
  le' _ := iSup₂_le fun i _ => (hX i).comap_le

private theorem condExp_past (hXm : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) (j : ℕ)
    {g : ℝ → ℝ} (hg : Measurable g) :
    μ[fun ω => g (X j ω) | pastFiltration X hXm j] =ᵐ[μ] fun _ => ∫ ω, g (X j ω) ∂μ := by
  have h2 := indep_iSup_of_disjoint (fun i => (hXm i).comap_le) hind
    (S := {j}) (T := Iio j) (by simp)
  refine condExp_indep_eq (m₁ := ⨆ i ∈ ({j} : Set ℕ), MeasurableSpace.comap (X i) inferInstance)
    (iSup₂_le fun i _ => (hXm i).comap_le) ((pastFiltration X hXm).le j) ?_ h2
  rw [iSup_singleton]
  exact (hg.comp (comap_measurable _)).stronglyMeasurable

/-- **Strassen's functional law of the iterated logarithm.** Let `X j` be independent and identically
distributed with mean zero and variance `τ ∈ (0, ∞)`. Almost surely, the paths on `[0, 1]` with value
`S k / √(2 n τ log log (n τ))` at time `k / n`, linear in between, are relatively compact in
`C([0, 1])`, and their limit points are exactly the elements of Strassen's ball. The usual norming
`√(2 n τ log log n)` is asymptotically equivalent, and it is the same for `τ = 1`. -/
theorem ae_functional_iteratedLog_of_iid (hXm : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {τ : ℝ} (hτ : 0 < τ) (hvar : ∫ ω, X 0 ω ^ 2 ∂μ = τ) :
    ∀ᵐ ω ∂μ, IsCompact (closure (range fun n : ℕ =>
        lilScaledPath (X · ω) (fun k => τ * k) n (τ * n))) ∧
      ∀ y, MapClusterPt y atTop (fun n : ℕ => lilScaledPath (X · ω) (fun k => τ * k) n (τ * n)) ↔
        y ∈ strassenBall := by
  obtain ⟨β, hβtop, hβ, hsum⟩ := exists_truncation hX hτ
  have hint : ∀ {g : ℝ → ℝ}, Measurable g → ∀ j, ∫ ω, g (X j ω) ∂μ = ∫ ω, g (X 0 ω) ∂μ :=
    fun hg j => ((hid j).comp hg).integral_eq
  have hXi : ∀ j, Integrable (X j) μ := fun j =>
    (hid j).integrable_iff.2 (hX.integrable one_le_two)
  -- the truncated variables
  set g : ℕ → ℝ → ℝ := fun j => {x | |x| ≤ β j}.indicator id with hg
  have hgm : ∀ j, Measurable (g j) := fun j =>
    measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)
  have hgle : ∀ j x, |g j x| ≤ |x| := fun j x => by
    by_cases h : |x| ≤ β j
    · rw [hg]; simp only; rw [indicator_of_mem (show x ∈ {x | |x| ≤ β j} from h)]; rfl
    · rw [hg]; simp only
      rw [indicator_of_notMem (show x ∉ {x | |x| ≤ β j} from h), abs_zero]; exact abs_nonneg x
  have hglim : ∀ x, Tendsto (fun j => g j x) atTop (𝓝 x) := fun x =>
    tendsto_const_nhds.congr' <| by
      filter_upwards [hβtop.eventually_ge_atTop |x|] with j h
      exact (indicator_of_mem (show x ∈ {x | |x| ≤ β j} from h) id).symm
  have hZ : ∀ j, truncAt (fun j _ => β j) X j = fun ω => g j (X j ω) := fun j => rfl
  have hgi : ∀ j, MemLp (fun ω => g j (X 0 ω)) 2 μ := fun j =>
    hX.mono ((hgm j).comp (hXm 0)).aestronglyMeasurable (ae_of_all _ fun ω => hgle j _)
  set e : ℕ → ℝ := fun j => ∫ ω, g j (X 0 ω) ∂μ with he
  set w : ℕ → ℝ := fun j => ∫ ω, (g j (X 0 ω) - e j) ^ 2 ∂μ with hw
  have hcv : ∀ j, Var[truncAt (fun j _ => β j) X j; μ | pastFiltration X hXm j] =ᵐ[μ]
      fun _ => w j := fun j => by
    have h1 : μ[truncAt (fun j _ => β j) X j | pastFiltration X hXm j] =ᵐ[μ] fun _ => e j := by
      rw [hZ]
      refine (condExp_past hXm hind j (hgm j)).trans (ae_of_all _ fun _ => hint (hgm j) j)
    have h2 : (truncAt (fun j _ => β j) X j -
        μ[truncAt (fun j _ => β j) X j | pastFiltration X hXm j]) ^ 2 =ᵐ[μ]
        fun ω => (g j (X j ω) - e j) ^ 2 := by
      filter_upwards [h1] with ω h
      simp only [Pi.pow_apply, Pi.sub_apply]
      rw [h]
      rfl
    have hgm2 : Measurable fun x => (g j x - e j) ^ 2 := ((hgm j).sub_const _).pow_const 2
    exact (condExp_congr_ae h2).trans ((condExp_past hXm hind j hgm2).trans
      (ae_of_all _ fun _ => hint hgm2 j))
  have he0 : Tendsto e atTop (𝓝 0) := by
    rw [← hmean]
    exact tendsto_integral_of_dominated_convergence (fun ω => |X 0 ω|)
      (fun j => (hgi j).aestronglyMeasurable) (hX.integrable one_le_two).abs
      (fun j => ae_of_all _ fun ω => hgle j _) (ae_of_all _ fun ω => hglim _)
  have hsq : Tendsto (fun j => ∫ ω, g j (X 0 ω) ^ 2 ∂μ) atTop (𝓝 τ) := by
    rw [← hvar]
    refine tendsto_integral_of_dominated_convergence (fun ω => X 0 ω ^ 2)
      (fun j => (hgi j).integrable_sq.aestronglyMeasurable) hX.integrable_sq
      (fun j => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => (hglim _).pow 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.2 (hgle j _)
  have hwlim : Tendsto w atTop (𝓝 τ) := by
    have h1 := hsq.sub (he0.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
    refine h1.congr fun j => ?_
    have hi := (hgi j).integrable one_le_two
    have e1 : ∀ ω, (g j (X 0 ω) - e j) ^ 2 = g j (X 0 ω) ^ 2 - 2 * e j * g j (X 0 ω) + e j ^ 2 :=
      fun ω => by ring
    simp only [hw, e1]
    have e2 : ∫ ω, (g j (X 0 ω) ^ 2 - 2 * e j * g j (X 0 ω) + e j ^ 2) ∂μ =
        ∫ ω, (g j (X 0 ω) ^ 2 - 2 * e j * g j (X 0 ω)) ∂μ + ∫ _, e j ^ 2 ∂μ :=
      integral_add ((hgi j).integrable_sq.sub (hi.const_mul _)) (integrable_const _)
    have e3 : ∫ ω, (g j (X 0 ω) ^ 2 - 2 * e j * g j (X 0 ω)) ∂μ =
        ∫ ω, g j (X 0 ω) ^ 2 ∂μ - 2 * e j * e j := by
      rw [integral_sub (hgi j).integrable_sq (hi.const_mul _), integral_const_mul]
    rw [e2, e3, integral_const, probReal_univ, one_smul]
    ring
  have hs : StrictMono fun k : ℕ => τ * (k : ℝ) := fun i j h =>
    mul_lt_mul_of_pos_left (by exact_mod_cast h) hτ
  refine ae_functional_iteratedLog_of_summable (ℱ := pastFiltration X hXm) (β := β) (fun j => ?_)
    hXi (fun j => ?_) hs.monotone (by simp)
    (fun j h => absurd h (hs j.lt_succ_self).ne') (tendsto_natCast_atTop_atTop.const_mul_atTop hτ) hβ ?_ ?_
  · refine Measurable.stronglyMeasurable (Measurable.of_comap_le ?_)
    exact le_iSup₂_of_le (f := fun i (_ : i ∈ Iio (j + 1)) =>
      MeasurableSpace.comap (X i) inferInstance) j (Nat.lt_succ_self j) le_rfl
  · refine (condExp_past hXm hind j measurable_id).trans (ae_of_all _ fun _ => ?_)
    exact (hint measurable_id j).trans hmean
  · refine hsum.congr fun j => ?_
    have h1 : Measurable fun x : ℝ => {x | β j < |x|}.indicator (fun x => |x|) x :=
      continuous_abs.measurable.indicator
        (measurableSet_lt measurable_const continuous_abs.measurable)
    exact congrArg (· / _) (hint h1 j).symm
  · filter_upwards [ae_all_iff.2 hcv] with ω h
    have h1 := (hwlim.cesaro).const_mul τ⁻¹
    rw [inv_mul_cancel₀ hτ.ne'] at h1
    refine h1.congr fun n => ?_
    simp only [h]
    rw [div_eq_inv_mul, mul_inv, mul_assoc]

private theorem lilScaledPath_one {x : ℕ → ℝ} {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 0 < n) :
    lilScaledPath x (fun k => τ * k) n (τ * n) 1 =
      (∑ j ∈ Finset.range n, x j) / lilBoundary (τ * n) := by
  have hn' : 0 < τ * (n : ℝ) := by positivity
  have hs : StrictMono fun k : ℕ => τ * (k : ℝ) := fun i j h =>
    mul_lt_mul_of_pos_left (by exact_mod_cast h) hτ
  have h1 := lilScaledPath_div (x := x) (v := fun k : ℕ => τ * (k : ℝ)) hs.monotone
    (fun j h => absurd h (hs j.lt_succ_self).ne') (le_refl n) hn'
    (by rw [div_self hn'.ne']; exact unitInterval.one_mem)
  rw [← h1]
  exact congrArg _ (Subtype.ext (div_self hn'.ne').symm)

/-- **The law of the iterated logarithm of Hartman and Wintner**: for i.i.d. variables with mean zero
and variance `τ ∈ (0, ∞)`, `limsup S n / √(2 n τ log log (n τ)) = 1` almost surely. -/
theorem ae_limsup_iteratedLog_of_iid (hXm : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {τ : ℝ} (hτ : 0 < τ) (hvar : ∫ ω, X 0 ω ^ 2 ∂μ = τ) :
    ∀ᵐ ω ∂μ, limsup (fun n : ℕ => (∑ j ∈ Finset.range n, X j ω) / lilBoundary (τ * n)) atTop =
      1 := by
  filter_upwards [ae_functional_iteratedLog_of_iid hXm hind hid hX hmean hτ hvar] with ω h
  rw [← sSup_eval_one_strassenBall,
    ← limsup_comp_eq_sSup_image h.1 h.2 (continuous_eval_const (1 : I))]
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (lilScaledPath_one hτ hn).symm

/-- The lower half of the Hartman–Wintner law: `liminf S n / √(2 n τ log log (n τ)) = -1` almost
surely. -/
theorem ae_liminf_iteratedLog_of_iid (hXm : ∀ j, Measurable (X j)) (hind : iIndepFun X μ)
    (hid : ∀ j, IdentDistrib (X j) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {τ : ℝ} (hτ : 0 < τ) (hvar : ∫ ω, X 0 ω ^ 2 ∂μ = τ) :
    ∀ᵐ ω ∂μ, liminf (fun n : ℕ => (∑ j ∈ Finset.range n, X j ω) / lilBoundary (τ * n)) atTop =
      -1 := by
  filter_upwards [ae_functional_iteratedLog_of_iid hXm hind hid hX hmean hτ hvar] with ω h
  rw [← sInf_eval_one_strassenBall,
    ← liminf_comp_eq_sInf_image h.1 h.2 (continuous_eval_const (1 : I))]
  refine liminf_congr ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (lilScaledPath_one hτ hn).symm

end MartingaleLimit
