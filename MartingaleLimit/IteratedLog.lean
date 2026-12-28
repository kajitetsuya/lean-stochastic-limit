/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The law of the iterated logarithm: upper bounds

If `S` is sub-`ψ` with variance process `V`, and `ψ r ~ r² / 2` as `r → 0+`, then
`limsup S n / √(2 V n log log V n) ≤ 1` almost surely on the event `V n → ∞`. Nothing else is
assumed about `V`. In particular the bound holds for every square-integrable martingale with
`V = ([S] + 2⟨S⟩) / 3`, with no condition on the increments.

The proof uses one exponential bound for each epoch `η ^ k ≤ V n < η ^ (k + 1)`, as in Howard,
Ramdas, McAuliffe, and Sekhon (2021), *Ann. Statist.* 49, 1055–1080.

## Main statements

* `ae_eventually_le_of_epoch_bounds`: the common argument.
* `IsSubPsi.ae_eventually_le_iteratedLog`: sub-`ψ` processes.
* `ae_eventually_abs_le_iteratedLog_selfNormalized`: every square-integrable martingale.
* `ae_eventually_le_iteratedLog_of_predictable_bound`: increments bounded by a quantity that is
  known in advance and small relative to the conditional variance.
* `ae_eventually_abs_le_iteratedLog_of_abs_le`: bounded increments, with the conditional variance.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

/-- The boundary `√(2 v log log v)` of the law of the iterated logarithm. -/
noncomputable def lilBoundary (v : ℝ) : ℝ := √(2 * v * Real.log (Real.log v))

/-- The level `(1 + ε) log k` used in the epoch `k`. -/
noncomputable def epochLevel (ε : ℝ) (k : ℕ) : ℝ := (1 + ε) * Real.log k

/-- The argument `√(2 (1 + ε) log k / η ^ k)` used in the epoch `k`. -/
noncomputable def epochArg (ε η : ℝ) (k : ℕ) : ℝ := √(2 * epochLevel ε k / η ^ k)

private theorem tendsto_log_div_pow {η : ℝ} (hη : 1 < η) :
    Tendsto (fun k : ℕ => Real.log k / η ^ k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (k : ℝ) / η ^ k) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hη
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have : 0 ≤ Real.log k := Real.log_natCast_nonneg k
    positivity
  · filter_upwards with k
    gcongr
    exact (Real.log_le_self (Nat.cast_nonneg k))

theorem tendsto_epochArg {ε η : ℝ} (hη : 1 < η) :
    Tendsto (epochArg ε η) atTop (𝓝 0) := by
  have h3 := ((tendsto_log_div_pow hη).const_mul (2 * (1 + ε))).sqrt
  rw [mul_zero, Real.sqrt_zero] at h3
  refine h3.congr fun k => ?_
  rw [epochArg, epochLevel]
  congr 1
  ring

theorem epochArg_pos {ε η : ℝ} (hε : 0 < ε) (hη : 1 < η) {k : ℕ} (hk : 2 ≤ k) :
    0 < epochArg ε η k := by
  have h1 : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have h2 : 0 < η ^ k := pow_pos (by linarith) k
  unfold epochArg epochLevel
  positivity

/-- The deterministic step: exponential bounds for each epoch imply the boundary up to the factor
`(1 + ε) ^ 3`. -/
theorem eventually_le_of_epoch_bounds {s v : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hv : Tendsto v atTop atTop)
    (h : ∀ᶠ k : ℕ in atTop, ∀ n, v n ≤ (1 + ε) ^ (k + 1) →
      epochArg ε (1 + ε) k * s n <
        epochLevel ε k + (1 + ε) * epochArg ε (1 + ε) k ^ 2 / 2 * v n) :
    ∀ᶠ n in atTop, s n ≤ (1 + ε) ^ 3 * lilBoundary (v n) := by
  have hη : 1 < 1 + ε := by linarith
  have hη0 : 0 < 1 + ε := by linarith
  have hlη : 0 < Real.log (1 + ε) := Real.log_pos hη
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 h
  have hloglog : Tendsto (fun n => Real.log (Real.log (v n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hv)
  filter_upwards [hv.eventually_ge_atTop ((1 + ε) ^ (max k₀ 2)), hv.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop (-Real.log (Real.log (1 + ε)) / ε)] with n h1 h2 h3
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h2 hη
  have hkk : max k₀ 2 ≤ k := by
    by_contra hc
    have : (1 + ε) ^ (k + 1) ≤ (1 + ε) ^ (max k₀ 2) :=
      pow_le_pow_right₀ hη.le (not_le.1 hc)
    linarith
  have hk2' : 2 ≤ k := (le_max_right _ _).trans hkk
  have h4 := hk₀ k ((le_max_left _ _).trans hkk) n hk2.le
  set r := epochArg ε (1 + ε) k with hr
  have hr0 : 0 < r := epochArg_pos hε hη hk2'
  have hv0 : 0 < v n := by linarith
  have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk2')
  have hp : 0 < (1 + ε) ^ k := by positivity
  have hrsq : r ^ 2 * (1 + ε) ^ k = 2 * epochLevel ε k := by
    rw [hr, epochArg, Real.sq_sqrt (by unfold epochLevel; positivity)]
    field_simp
  -- `S ≤ (1 + ε) r V`
  have h5 : s n ≤ (1 + ε) * (r * v n) := by
    have h6 : epochLevel ε k ≤ r ^ 2 * v n / 2 := by
      have := mul_le_mul_of_nonneg_left hk1 (sq_nonneg r)
      linarith
    have h7 : r * s n ≤ r * ((1 + ε) * (r * v n)) := by nlinarith [mul_pos (sq_pos_of_pos hr0) hv0]
    exact le_of_mul_le_mul_left h7 hr0
  -- `log k ≤ (1 + ε) log log V`
  have h8 : Real.log k ≤ (1 + ε) * Real.log (Real.log (v n)) := by
    have h9 : (k : ℝ) * Real.log (1 + ε) ≤ Real.log (v n) := by
      rw [← Real.log_pow]; exact Real.log_le_log hp hk1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h10 := Real.log_le_log (by positivity) h9
    rw [Real.log_mul hk0.ne' hlη.ne'] at h10
    rw [div_le_iff₀ hε] at h3
    linarith
  have h11 : r * v n ≤ (1 + ε) ^ 2 * lilBoundary (v n) := by
    have hL : 0 ≤ Real.log (Real.log (v n)) := by
      by_contra hc
      nlinarith
    have h12 : (r * v n) ^ 2 ≤ ((1 + ε) ^ 2 * lilBoundary (v n)) ^ 2 := by
      have h13 : ((1 + ε) ^ 2 * lilBoundary (v n)) ^ 2 =
          (1 + ε) ^ 4 * (2 * v n * Real.log (Real.log (v n))) := by
        rw [mul_pow, lilBoundary, Real.sq_sqrt (by positivity)]; ring
      rw [h13]
      have h14 : v n ≤ (1 + ε) * (1 + ε) ^ k := by rw [← pow_succ']; exact hk2.le
      calc (r * v n) ^ 2 = r ^ 2 * v n * v n := by ring
        _ ≤ r ^ 2 * ((1 + ε) * (1 + ε) ^ k) * v n := by gcongr
        _ = (1 + ε) * (r ^ 2 * (1 + ε) ^ k) * v n := by ring
        _ = 2 * (1 + ε) ^ 2 * v n * Real.log k := by rw [hrsq, epochLevel]; ring
        _ ≤ 2 * (1 + ε) ^ 2 * v n * ((1 + ε) * Real.log (Real.log (v n))) := by gcongr
        _ = (1 + ε) ^ 3 * (2 * v n * Real.log (Real.log (v n))) := by ring
        _ ≤ (1 + ε) ^ 4 * (2 * v n * Real.log (Real.log (v n))) := by
            gcongr
            · exact hη.le
            · norm_num
    exact le_of_sq_le_sq h12 (by unfold lilBoundary; positivity)
  calc s n ≤ (1 + ε) * (r * v n) := h5
    _ ≤ (1 + ε) * ((1 + ε) ^ 2 * lilBoundary (v n)) := by gcongr
    _ = _ := by ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
  {S V : ℕ → Ω → ℝ}

/-- **Upper bound of the law of the iterated logarithm from exponential bounds in epochs.** The
bound for the epoch `k` may concern a process `T k` that agrees with `S` in that epoch once `k` is
large, on the event `P`. -/
theorem ae_eventually_le_of_epoch_bounds [IsFiniteMeasure μ] {P : Ω → Prop}
    (h : ∀ ε > 0, ε ≤ 1 → ∃ T : ℕ → ℕ → Ω → ℝ,
      (∀ᵐ ω ∂μ, P ω → ∀ᶠ k : ℕ in atTop, ∀ n, V n ω ≤ (1 + ε) ^ (k + 1) → T k n ω = S n ω) ∧
      ∀ᶠ k : ℕ in atTop, μ.real {ω | ∃ n, V n ω ≤ (1 + ε) ^ (k + 1) ∧
        epochLevel ε k + (1 + ε) * epochArg ε (1 + ε) k ^ 2 / 2 * V n ω ≤
          epochArg ε (1 + ε) k * T k n ω} ≤ Real.exp (-epochLevel ε k))
    {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂μ, P ω → Tendsto (fun n => V n ω) atTop atTop →
      ∀ᶠ n in atTop, S n ω ≤ c * lilBoundary (V n ω) := by
  set ε : ℝ := min 1 ((c - 1) / 7) with hεd
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε7 : ε ≤ (c - 1) / 7 := min_le_right _ _
  have hc3 : (1 + ε) ^ 3 ≤ c := by
    have h1 := mul_nonneg hε.le (sub_nonneg.2 hε1)
    have h2 := mul_nonneg hε.le h1
    nlinarith
  obtain ⟨T, hT, hT'⟩ := h ε hε hε1
  set A : ℕ → Set Ω := fun k => {ω | ∃ n, V n ω ≤ (1 + ε) ^ (k + 1) ∧
      epochLevel ε k + (1 + ε) * epochArg ε (1 + ε) k ^ 2 / 2 * V n ω ≤
        epochArg ε (1 + ε) k * T k n ω} with hA
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hT'
  have hsum : Summable fun k : ℕ => μ.real (A (k + (k₀ + 1))) := by
    have h1 : Summable fun k : ℕ => (((k + (k₀ + 1) : ℕ) : ℝ) ^ (1 + ε))⁻¹ :=
      (summable_nat_add_iff (k₀ + 1)).2 (Real.summable_nat_rpow_inv.2 (by linarith))
    refine h1.of_nonneg_of_le (fun _ => measureReal_nonneg) fun k => ?_
    refine (hk₀ _ (by omega)).trans (le_of_eq ?_)
    have : (0 : ℝ) < ((k + (k₀ + 1) : ℕ) : ℝ) := by positivity
    rw [epochLevel, Real.rpow_def_of_pos this, ← Real.exp_neg, mul_comm]
  have hBC : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, ω ∉ A (k + (k₀ + 1)) := by
    refine ae_eventually_notMem ?_
    have h2 : ∑' k, μ (A (k + (k₀ + 1))) = ∑' k, ENNReal.ofReal (μ.real (A (k + (k₀ + 1)))) := by
      exact tsum_congr fun k => (ofReal_measureReal (measure_ne_top _ _)).symm
    rw [h2]
    exact hsum.tsum_ofReal_ne_top
  filter_upwards [hBC, hT] with ω hω hTω hP hV
  have h3 : ∀ᶠ k in atTop, ω ∉ A k := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hω
    filter_upwards [eventually_ge_atTop (N + (k₀ + 1))] with k hk
    have := hN (k - (k₀ + 1)) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have h4 := eventually_le_of_epoch_bounds (s := fun n => S n ω) (v := fun n => V n ω) hε hV
    ((h3.and (hTω hP)).mono fun k hk n hn => not_le.1 fun hc =>
      hk.1 ⟨n, hn, by rwa [hk.2 n hn]⟩)
  filter_upwards [h4] with n hn
  refine hn.trans ?_
  have : 0 ≤ lilBoundary (V n ω) := Real.sqrt_nonneg _
  gcongr

/-- **Law of the iterated logarithm for sub-`ψ` processes, upper bound.** If `ψ r / r² → 1 / 2` as
`r → 0+`, then for every `c > 1`, almost surely on `V n → ∞`,
`S n ≤ c √(2 V n log log V n)` eventually. -/
theorem IsSubPsi.ae_eventually_le_iteratedLog [IsFiniteMeasure μ] {ψ : ℝ → ℝ} {R : Set ℝ}
    (h : IsSubPsi S V ψ R ℱ μ) (hV : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω) (hR : R ∈ 𝓝[>] (0 : ℝ))
    (hψ : Tendsto (fun r => ψ r / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 2))) {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => V n ω) atTop atTop →
      ∀ᶠ n in atTop, S n ω ≤ c * lilBoundary (V n ω) := by
  suffices h' : ∀ᵐ ω ∂μ, True → Tendsto (fun n => V n ω) atTop atTop →
      ∀ᶠ n in atTop, S n ω ≤ c * lilBoundary (V n ω) by simpa using h'
  refine ae_eventually_le_of_epoch_bounds (fun ε hε _ => ⟨fun _ => S, ae_of_all _ fun _ _ =>
    Eventually.of_forall fun _ _ _ => rfl, ?_⟩) hc
  have hη : 1 < 1 + ε := by linarith
  have h1 : Tendsto (epochArg ε (1 + ε)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_epochArg hη,
      (eventually_ge_atTop 2).mono fun k hk => epochArg_pos hε hη hk⟩
  filter_upwards [h1.eventually hR, eventually_ge_atTop 2,
    (hψ.comp h1).eventually_le_const (show 1 / 2 < (1 + ε) / 2 by linarith)] with k hk hk2 hk3
  have hr := epochArg_pos hε hη hk2
  simp only [Function.comp_apply] at hk3
  rw [div_le_iff₀ (by positivity)] at hk3
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    (h.measureReal_exists_line_le hk (epochLevel ε k))
  filter_upwards [ae_all_iff.2 hV] with ω hω ⟨n, _, hn⟩
  refine ⟨n, le_trans ?_ hn⟩
  have := mul_le_mul_of_nonneg_right hk3 (hω n)
  linarith

/-- The sub-Gaussian function satisfies the condition on `ψ`. -/
theorem tendsto_gaussian_div_sq :
    Tendsto (fun r : ℝ => r ^ 2 / 2 / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : r ≠ 0 := (mem_Ioi.1 hr).ne'
  field_simp

/-- The Bernstein function satisfies the condition on `ψ`. -/
theorem tendsto_bernstein_div_sq (c : ℝ) :
    Tendsto (fun r : ℝ => r ^ 2 / (2 * (1 - c * r / 3)) / r ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun r : ℝ => 1 / (2 * (1 - c * r / 3))) (𝓝 0) (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun r : ℝ => 2 * (1 - c * r / 3)) (𝓝 0) (𝓝 2) :=
      (by fun_prop : Continuous fun r : ℝ => 2 * (1 - c * r / 3)).tendsto' 0 2 (by simp)
    exact tendsto_const_nhds.div h0 two_ne_zero
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : r ≠ 0 := (mem_Ioi.1 hr).ne'
  rw [div_right_comm, div_self (pow_ne_zero 2 this)]

section Martingale

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
private theorem condExp_neg_eq_zero (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (j : ℕ) :
    μ[-X j | ℱ j] =ᵐ[μ] 0 := by
  filter_upwards [condExp_neg (μ := μ) (m := ℱ j) (X j), hmd j] with ω h1 h2
  rw [h1, Pi.neg_apply, h2, Pi.zero_apply, neg_zero]

/-- **Law of the iterated logarithm for every square-integrable martingale, upper bound.** With
`V n = (∑_{j<n} X j ² + 2 ∑_{j<n} E[X j ² | ℱ j]) / 3`, almost surely on `V n → ∞`,
`|∑_{j<n} X j| ≤ c √(2 V n log log V n)` eventually, for every `c > 1`. The increments need not
satisfy any condition. -/
theorem ae_eventually_abs_le_iteratedLog_selfNormalized
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (∑ j ∈ Finset.range n, X j ω ^ 2 +
        2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3) atTop atTop →
      ∀ᶠ n in atTop, |∑ j ∈ Finset.range n, X j ω| ≤
        c * lilBoundary ((∑ j ∈ Finset.range n, X j ω ^ 2 +
          2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3) := by
  have hV : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ (∑ j ∈ Finset.range n, X j ω ^ 2 +
      2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3 := fun n => by
    filter_upwards [ae_compensator_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => X j ω ^ 2)
      (fun _ _ => sq_nonneg _) n] with ω hω
    have : 0 ≤ ∑ j ∈ Finset.range n, X j ω ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have h1 := (isSubPsi_selfNormalized hXm hX hmd).ae_eventually_le_iteratedLog hV univ_mem
    tendsto_gaussian_div_sq hc
  have h2' := isSubPsi_selfNormalized (X := fun j => -X j) (fun j => (hXm j).neg)
    (fun j => (hX j).neg) (condExp_neg_eq_zero hmd)
  simp only [Pi.neg_apply, neg_sq] at h2'
  have h2 := h2'.ae_eventually_le_iteratedLog hV univ_mem tendsto_gaussian_div_sq hc
  filter_upwards [h1, h2] with ω h1 h2 hω
  filter_upwards [h1 hω, h2 hω] with n h3 h4
  rw [Finset.sum_neg_distrib] at h4
  exact abs_le.2 ⟨by linarith, h3⟩

/-- **Law of the iterated logarithm for bounded increments, upper bound**, with the conditional
variance `∑ E[X j ² | ℱ j]`. -/
theorem ae_eventually_abs_le_iteratedLog_of_abs_le
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {b : ℝ} (hXb : ∀ j ω, |X j ω| ≤ b) {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      ∀ᶠ n in atTop, |∑ j ∈ Finset.range n, X j ω| ≤
        c * lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hb : 0 ≤ b := (abs_nonneg _).trans (hXb 0 hΩ.some)
  have hX : ∀ j, MemLp (X j) 2 μ := fun j =>
    MemLp.of_bound ((hXm j).mono (ℱ.le _)).aestronglyMeasurable b (ae_of_all _ (hXb j))
  have hR : {r : ℝ | 0 ≤ r ∧ b * r < 3} ∈ 𝓝[>] (0 : ℝ) := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 0, b * r < 3 :=
      (show Continuous fun r : ℝ => b * r by fun_prop).tendsto 0 |>.eventually_lt_const (by simp)
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with r h2 h3
    exact ⟨(mem_Ioi.1 h3).le, h2⟩
  have hV := fun n => ae_compensator_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => X j ω ^ 2)
      (fun _ _ => sq_nonneg _) n
  have h1 := (isSubPsi_bernstein hXm hX hmd hb fun j ω =>
    (le_abs_self _).trans (hXb j ω)).ae_eventually_le_iteratedLog hV hR
      (tendsto_bernstein_div_sq b) hc
  have h2' := isSubPsi_bernstein (X := fun j => -X j) (fun j => (hXm j).neg)
    (fun j => (hX j).neg) (condExp_neg_eq_zero hmd) hb fun j ω =>
      (neg_le_abs _).trans (hXb j ω)
  simp only [Pi.neg_apply, neg_sq] at h2'
  have h2 := h2'.ae_eventually_le_iteratedLog hV hR (tendsto_bernstein_div_sq b) hc
  filter_upwards [h1, h2] with ω h1 h2 hω
  filter_upwards [h1 hω, h2 hω] with n h3 h4
  rw [Finset.sum_neg_distrib] at h4
  exact abs_le.2 ⟨by linarith, h3⟩

/-- If `b j ² log log v (j + 1) / v (j + 1) → 0`, then `b j` is small on the scale of every epoch
that `v` has reached after time `j`. -/
private theorem eventually_epochArg_mul_le {v b : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hmono : Monotone v) (hb0 : ∀ j, 0 ≤ b j)
    (hb : Tendsto (fun n => b n ^ 2 * Real.log (Real.log (v (n + 1))) / v (n + 1)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n, v n ≤ (1 + ε) ^ (k + 1) → ∀ j < n,
      epochArg ε (1 + ε) k * b j ≤ ε := by
  have hη : 1 < 1 + ε := by linarith
  have hlη : 0 < Real.log (1 + ε) := Real.log_pos hη
  set ζ : ℝ := ε ^ 2 / (4 * (1 + ε) ^ 2) with hζ
  have hζ0 : 0 < ζ := by positivity
  have hζ1 : ζ ≤ 1 := by
    rw [hζ, div_le_one (by positivity)]; nlinarith
  have hv1 := hv.comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hb.eventually_le_const hζ0).and
    ((hv1.eventually_gt_atTop 0).and ((Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hv1)).eventually_ge_atTop 1)))
  have e1 : ∀ᶠ k : ℕ in atTop, epochArg ε (1 + ε) k * ∑ i ∈ Finset.range N, b i ≤ ε := by
    have := (tendsto_epochArg (ε := ε) hη).mul_const (∑ i ∈ Finset.range N, b i)
    rw [zero_mul] at this
    exact this.eventually_le_const hε
  have hsq : 1 < √(1 + ε) := Real.lt_sqrt_of_sq_lt (by linarith)
  have e2 : ∀ᶠ k : ℕ in atTop, 2 * (1 + ε) * (Real.log k / √(1 + ε) ^ k) ≤ ε ^ 2 := by
    have := (tendsto_log_div_pow hsq).const_mul (2 * (1 + ε))
    rw [mul_zero] at this
    exact this.eventually_le_const (by positivity)
  have e3 : ∀ᶠ k : ℕ in atTop, 2 / Real.log (1 + ε) ≤ √(k : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [e1, e2, e3, eventually_ge_atTop 2] with k h1 h2 h3 h4 n hn j hj
  set r := epochArg ε (1 + ε) k with hr
  have hr0 : 0 < r := epochArg_pos hε hη h4
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlk : 0 < Real.log k := Real.log_pos (by exact_mod_cast h4)
  have hrsq : r ^ 2 * (1 + ε) ^ k = 2 * (1 + ε) * Real.log k := by
    rw [hr, epochArg, epochLevel, Real.sq_sqrt (by positivity)]
    field_simp
  rcases lt_or_ge j N with hjN | hjN
  · refine le_trans ?_ h1
    gcongr
    exact Finset.single_le_sum (fun i _ => hb0 i) (Finset.mem_range.2 hjN)
  obtain ⟨h5, h6, h7⟩ := hN j hjN
  simp only [Function.comp_apply] at h6 h7
  rw [div_le_iff₀ h6] at h5
  suffices h8 : (r * b j) ^ 2 ≤ ε ^ 2 from le_of_sq_le_sq h8 hε.le
  rw [mul_pow]
  have hw : √(1 + ε) ^ k * √(1 + ε) ^ k = (1 + ε) ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt (by linarith)]
  have hw0 : 0 < √(1 + ε) ^ k := by positivity
  rcases le_total (v (j + 1)) (√(1 + ε) ^ k) with h9 | h9
  · have h10 : b j ^ 2 ≤ √(1 + ε) ^ k := by
      calc b j ^ 2 ≤ b j ^ 2 * Real.log (Real.log (v (j + 1))) :=
            le_mul_of_one_le_right (sq_nonneg _) h7
        _ ≤ ζ * v (j + 1) := h5
        _ ≤ 1 * v (j + 1) := by gcongr
        _ ≤ _ := by rw [one_mul]; exact h9
    calc r ^ 2 * b j ^ 2 ≤ r ^ 2 * √(1 + ε) ^ k := by gcongr
      _ = 2 * (1 + ε) * (Real.log k / √(1 + ε) ^ k) := by
          rw [← mul_div_assoc, ← hrsq, ← hw]; field_simp
      _ ≤ _ := h2
  · have h10 : Real.log k / 2 ≤ Real.log (Real.log (v (j + 1))) := by
      have h11 : (k : ℝ) * (Real.log (1 + ε) / 2) ≤ Real.log (v (j + 1)) := by
        rw [← Real.log_sqrt (by linarith), ← Real.log_pow]
        exact Real.log_le_log hw0 h9
      have h12 : √(k : ℝ) ≤ k * (Real.log (1 + ε) / 2) := by
        rw [div_le_iff₀ hlη] at h3
        have h13 := Real.mul_self_sqrt hk0.le
        have h14 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (k : ℝ))
        nlinarith
      rw [← Real.log_sqrt hk0.le]
      exact Real.log_le_log (Real.sqrt_pos.2 hk0) (h12.trans h11)
    have h11 : v (j + 1) ≤ (1 + ε) ^ k * (1 + ε) := by
      rw [← pow_succ]; exact (hmono hj).trans hn
    have h12 : r ^ 2 * b j ^ 2 * (Real.log k / 2) ≤ ε ^ 2 * (Real.log k / 2) := by
      calc _ ≤ r ^ 2 * b j ^ 2 * Real.log (Real.log (v (j + 1))) := by gcongr
        _ = r ^ 2 * (b j ^ 2 * Real.log (Real.log (v (j + 1)))) := by ring
        _ ≤ r ^ 2 * (ζ * ((1 + ε) ^ k * (1 + ε))) := by
            refine mul_le_mul_of_nonneg_left (h5.trans ?_) (sq_nonneg r)
            gcongr
        _ = r ^ 2 * (1 + ε) ^ k * (ζ * (1 + ε)) := by ring
        _ = _ := by rw [hrsq, hζ]; field_simp; ring
    exact le_of_mul_le_mul_right h12 (by positivity)

/-- **Law of the iterated logarithm for martingales, upper bound.** Let `|X j| ≤ B j` with `B j`
known at time `j`. For every `c > 1`, almost surely on the event where `V n → ∞` and
`B n ² log log V (n + 1) / V (n + 1) → 0`, one has `S n ≤ c √(2 V n log log V n)` eventually. Here
`V n = ∑_{j<n} E[X j ² | ℱ j]`. -/
theorem ae_eventually_le_iteratedLog_of_predictable_bound {B : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      Tendsto (fun n => B n ω ^ 2 *
        Real.log (Real.log (compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω)) /
          compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω) atTop (𝓝 0) →
      ∀ᶠ n in atTop, ∑ j ∈ Finset.range n, X j ω ≤
        c * lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) := by
  set V := compensator (fun j ω => X j ω ^ 2) ℱ μ with hVd
  have hq := ae_condExp_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => X j ω ^ 2)
    fun _ _ => sq_nonneg _
  have key := ae_eventually_le_of_epoch_bounds (μ := μ) (V := V)
    (S := fun n ω => ∑ j ∈ Finset.range n, X j ω)
    (P := fun ω => Tendsto (fun n => V n ω) atTop atTop ∧ Tendsto (fun n => B n ω ^ 2 *
        Real.log (Real.log (V (n + 1) ω)) / V (n + 1) ω) atTop (𝓝 0)) (fun ε hε hε1 => ?_) hc
  · filter_upwards [key] with ω h h1 h2 using h ⟨h1, h2⟩ h1
  have hη : 1 < 1 + ε := by linarith
  set r := epochArg ε (1 + ε) with hr
  set A : ℕ → ℕ → Set Ω := fun k j => {ω | r k * B j ω ≤ ε} with hA
  set A' : ℕ → Set Ω := fun j => {ω | |X j ω| ≤ B j ω} with hA'
  have hAm : ∀ k j, MeasurableSet[ℱ j] (A k j) := fun k j =>
    measurableSet_le ((hBm j).measurable.const_mul _) measurable_const
  have hAm' : ∀ j, MeasurableSet[ℱ (j + 1)] (A' j) := fun j =>
    measurableSet_le (continuous_abs.measurable.comp (hXm j).measurable)
      ((hBm j).mono (ℱ.mono j.le_succ)).measurable
  set Y : ℕ → ℕ → Ω → ℝ := fun k j => (A k j ∩ A' j).indicator (X j) with hY
  have hYA : ∀ k j, Y k j =ᵐ[μ] (A k j).indicator (X j) := fun k j => by
    filter_upwards [hXB j] with ω hω
    by_cases h : ω ∈ A k j
    · rw [hY]
      simp only
      rw [indicator_of_mem h, indicator_of_mem (show ω ∈ A k j ∩ A' j from ⟨h, hω⟩)]
    · rw [hY]
      simp only
      rw [indicator_of_notMem h, indicator_of_notMem fun h' : ω ∈ A k j ∩ A' j => h h'.1]
  refine ⟨fun k n ω => ∑ j ∈ Finset.range n, Y k j ω, ?_, ?_⟩
  · filter_upwards [hq, ae_all_iff.2 hXB] with ω h1 h2 ⟨h3, h4⟩
    have hmono : Monotone fun n => V n ω := monotone_nat_of_le_succ fun n => by
      simp only [hVd, compensator, Finset.sum_range_succ]
      linarith [h1 n]
    filter_upwards [eventually_epochArg_mul_le h3 hmono (fun j => (abs_nonneg _).trans (h2 j)) h4
      hε] with k h5 n h6
    exact Finset.sum_congr rfl fun j hj =>
      indicator_of_mem (show ω ∈ A k j ∩ A' j from
        ⟨h5 n h6 j (Finset.mem_range.1 hj), h2 j⟩) _
  · filter_upwards [eventually_ge_atTop 2] with k hk
    have hr0 : 0 < r k := epochArg_pos hε hη hk
    have hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y k j) := fun j =>
      (hXm j).indicator ((ℱ.mono j.le_succ _ (hAm k j)).inter (hAm' j))
    have hY2 : ∀ j, MemLp (Y k j) 2 μ := fun j =>
      (hX j).indicator (((ℱ.le j _ (hAm k j)).inter (ℱ.le _ _ (hAm' j))).nullMeasurableSet)
    have hYmd : ∀ j, μ[Y k j | ℱ j] =ᵐ[μ] 0 := fun j => by
      filter_upwards [condExp_congr_ae (m := ℱ j) (hYA k j),
        condExp_indicator ((hX j).integrable one_le_two) (hAm k j), hmd j] with ω h1 h2 h3
      rw [h1, h2, indicator_apply_eq_zero.2 fun _ => h3, Pi.zero_apply]
    have hYb : ∀ j ω, Y k j ω ≤ ε / r k := fun j ω => by
      rw [le_div_iff₀ hr0]
      by_cases h : ω ∈ A k j ∩ A' j
      · simp only [hY, indicator_of_mem h]
        have h1 : r k * B j ω ≤ ε := h.1
        have h2 : X j ω ≤ B j ω := (le_abs_self _).trans h.2
        have := mul_le_mul_of_nonneg_left h2 hr0.le
        linarith
      · simp only [hY, indicator_of_notMem h]
        linarith
    have hψ := isSubPsi_bernstein hYm hY2 hYmd (by positivity : 0 ≤ ε / r k) hYb
    have hcomp : ∀ᵐ ω ∂μ, ∀ n, compensator (fun j ω => Y k j ω ^ 2) ℱ μ n ω ≤ V n ω := by
      have h1 : ∀ j, μ[fun ω => Y k j ω ^ 2 | ℱ j] ≤ᵐ[μ] μ[fun ω => X j ω ^ 2 | ℱ j] := fun j => by
        refine condExp_mono (hY2 j).integrable_sq (hX j).integrable_sq (ae_of_all _ fun ω => ?_)
        by_cases h : ω ∈ A k j ∩ A' j
        · simp only [hY, indicator_of_mem h, le_refl]
        · simp only [hY, indicator_of_notMem h]
          rw [zero_pow two_ne_zero]
          exact sq_nonneg _
      filter_upwards [ae_all_iff.2 h1] with ω h2 n
      exact Finset.sum_le_sum fun j _ => h2 j
    refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
      (hψ.measureReal_exists_line_le (r := r k) ⟨hr0.le, by
        rw [div_mul_cancel₀ _ hr0.ne']; linarith⟩ (epochLevel ε k))
    filter_upwards [hcomp, ae_all_iff.2 (fun n => ae_compensator_nonneg (μ := μ) (ℱ := ℱ)
      (Z := fun j ω => Y k j ω ^ 2) (fun _ _ => sq_nonneg _) n)] with ω h1 h0 ⟨n, _, hn⟩
    refine ⟨n, le_trans ?_ hn⟩
    rw [div_mul_cancel₀ _ hr0.ne']
    have h2 : r k ^ 2 / (2 * (1 - ε / 3)) ≤ (1 + ε) * r k ^ 2 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      have h3 : 1 ≤ (1 + ε) * (1 - ε / 3) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (r k))]
    have h3 := mul_le_mul h2 (h1 n) (h0 n) (by positivity)
    linarith

end Martingale

end MartingaleLimit
