/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.NormalTaylor
import MartingaleLimit.Rosenthal
import MartingaleLimit.VonBahrEsseen

/-!
# Moment bounds for the rate of convergence in the martingale central limit theorem

For martingale differences `X j` with conditional variances `v j`, this file studies the clock with the
steps `(X j ^ 2 + 2 v j) / 3`. It lies between the sum of squares and the conditional variance, and the
third-order term of an expansion in `X j` and the step has conditional mean zero. The file bounds the
distance of the clock from the conditional variance, and moments of the steps, by `∑ E|X j| ^ p`,
`2 < p ≤ 4`.

## Main definitions

* `condVarPos`: the conditional variance `v j`, in a version that is nonnegative everywhere.
* `mixedStep`: the step `(X j ^ 2 + 2 v j) / 3`.

## Main results

* `integral_abs_sum_mixedStep_sub_le`: `E|∑ (mixedStep - v)| ^ (p / 2) ≤ 4 ∑ E|X j| ^ p`.
* `integral_abs_sum_rpow_le_rosenthal`: the Burkholder–Rosenthal inequality with Bochner integrals.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

/-! ### A clock that removes the third-order term -/

/-- If a clock `T k = ∑_{j < k} τ j` with nonnegative steps is stopped at the first time at which it
exceeds one, the steps after that sum up to at most `(T k - 1)⁺`. -/
theorem sum_late_steps_le {τ : ℕ → ℝ} (hτ : ∀ j, 0 ≤ τ j) (k : ℕ) :
    ∑ j ∈ Finset.range k, (if ∑ i ∈ Finset.range j, τ i ≤ 1 then 0 else τ j) ≤
      max 0 (∑ j ∈ Finset.range k, τ j - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ _ k]
    have := hτ k
    split_ifs with h
    · rw [max_eq_left (by linarith)] at ih
      exact (by linarith : _ ≤ (0 : ℝ)).trans (le_max_left _ _)
    · rw [max_eq_right (by linarith)] at ih
      exact le_max_of_le_right (by linarith)

/-- The stopped clock agrees with the clock while it is at most one. -/
theorem sum_clockLeOneIndicator_steps_eq {τ : ℕ → ℝ} (hτ : ∀ j, 0 ≤ τ j) (x : ℕ → ℝ) {k : ℕ}
    (hk : ∑ i ∈ Finset.range k, τ i ≤ 1) :
    ∑ j ∈ Finset.range k, (if ∑ i ∈ Finset.range j, τ i ≤ 1 then x j else 0) =
      ∑ j ∈ Finset.range k, x j :=
  Finset.sum_congr rfl fun _ hj => ite_eq_left ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Finset.mem_range.1 hj).le) fun i _ _ => hτ i).trans hk)

/-- The stopped clock is within `ε` of one if the clock is. -/
theorem one_sub_le_sum_clockLeOneIndicator {τ : ℕ → ℝ} (hτ : ∀ j, 0 ≤ τ j) (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hk : 1 - ε ≤ ∑ i ∈ Finset.range k, τ i) :
    1 - ε ≤ ∑ j ∈ Finset.range k, (if ∑ i ∈ Finset.range j, τ i ≤ 1 then τ j else 0) := by
  have h1 := sum_late_steps_le hτ k
  have h2 : ∑ j ∈ Finset.range k, (if ∑ i ∈ Finset.range j, τ i ≤ 1 then τ j else 0) +
      ∑ j ∈ Finset.range k, (if ∑ i ∈ Finset.range j, τ i ≤ 1 then 0 else τ j) =
      ∑ j ∈ Finset.range k, τ j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rcases le_total (∑ j ∈ Finset.range k, τ j - 1) 0 with h3 | h3
  · rw [max_eq_left h3] at h1; linarith
  · rw [max_eq_right h3] at h1; linarith

/-! ### Moments -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {p : ℝ}

/-- The nonnegative version of the conditional variance of `X j`. -/
noncomputable def condVarPos (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (j : ℕ) (ω : Ω) : ℝ :=
  max 0 ((μ[fun ω => X j ω ^ 2 | ℱ j]) ω)

/-- The step `(x² + 2 v) / 3` of the clock. Its conditional mean is the conditional variance, and it
cancels the third-order term in the expansion. -/
noncomputable def mixedStep (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (j : ℕ) (ω : Ω) : ℝ :=
  (X j ω ^ 2 + 2 * condVarPos X ℱ μ j ω) / 3

theorem condVarPos_nonneg (j : ℕ) (ω : Ω) : 0 ≤ condVarPos X ℱ μ j ω := le_max_left _ _

theorem mixedStep_nonneg (j : ℕ) (ω : Ω) : 0 ≤ mixedStep X ℱ μ j ω := by
  have := condVarPos_nonneg (X := X) (ℱ := ℱ) (μ := μ) j ω
  unfold mixedStep; positivity

theorem stronglyMeasurable_condVarPos (j : ℕ) : StronglyMeasurable[ℱ j] (condVarPos X ℱ μ j) :=
  have h : Measurable[ℱ j] (μ[fun ω => X j ω ^ 2 | ℱ j]) := stronglyMeasurable_condExp.measurable
  (measurable_const.max h).stronglyMeasurable

theorem stronglyMeasurable_mixedStep (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (j : ℕ) :
    StronglyMeasurable[ℱ (j + 1)] (mixedStep X ℱ μ j) :=
  have h1 : Measurable[ℱ (j + 1)] (X j) := (hXm j).measurable
  have h2 : Measurable[ℱ (j + 1)] (condVarPos X ℱ μ j) :=
    ((stronglyMeasurable_condVarPos j).mono (ℱ.mono (Nat.le_succ j))).measurable
  (((h1.pow_const 2).add (h2.const_mul 2)).div_const 3).stronglyMeasurable

theorem condVarPos_ae_eq (j : ℕ) : condVarPos X ℱ μ j =ᵐ[μ] μ[fun ω => X j ω ^ 2 | ℱ j] := by
  filter_upwards [condExp_nonneg (μ := μ) (m := ℱ j) (ae_of_all _ fun ω => sq_nonneg (X j ω))] with ω h
  exact max_eq_right h

theorem integrable_rpow_of_memLp (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |f ω| ^ p) μ := by
  have := hf.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using this

theorem integral_rpow_eq_toReal_eLpNorm (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ ω, |f ω| ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  have h := hf.eLpNorm_eq_integral_rpow_norm (by simpa using hp) ENNReal.ofReal_ne_top
  have h0 : 0 ≤ ∫ ω, |f ω| ^ p ∂μ := integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  rw [h, ENNReal.toReal_ofReal hp.le]
  simp only [Real.norm_eq_abs]
  rw [ENNReal.toReal_ofReal (by positivity), ← Real.rpow_mul h0, inv_mul_cancel₀ hp.ne', Real.rpow_one]

theorem sq_rpow_half (x p : ℝ) : (x ^ 2) ^ (p / 2) = |x| ^ p := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  congr 1; push_cast; ring

theorem memLp_sq_half (hp : 0 < p) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    MemLp (fun ω => f ω ^ 2) (ENNReal.ofReal (p / 2)) μ := by
  have hp2 : 0 < p / 2 := by positivity
  have hm : AEStronglyMeasurable (fun ω => f ω ^ 2) μ := hf.aestronglyMeasurable.pow 2
  rw [← integrable_norm_rpow_iff hm (by simpa using hp)
    ENNReal.ofReal_ne_top]
  refine (integrable_rpow_of_memLp hp hf).congr (ae_of_all _ fun ω => ?_)
  change |f ω| ^ p = ‖f ω ^ 2‖ ^ (ENNReal.ofReal (p / 2)).toReal
  rw [ENNReal.toReal_ofReal hp2.le, Real.norm_of_nonneg (sq_nonneg _), sq_rpow_half]

theorem memLp_condVarPos (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (j : ℕ) :
    MemLp (condVarPos X ℱ μ j) (ENNReal.ofReal (p / 2)) μ := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ((memLp_sq_half (by linarith) (hX j)).condExp h1).ae_eq (condVarPos_ae_eq j).symm

/-- Conditional Jensen inequality: `E v^(p/2) ≤ E |X|^p` for the conditional variance `v`. -/
theorem integral_condVarPos_rpow_le (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (j : ℕ) :
    ∫ ω, condVarPos X ℱ μ j ω ^ (p / 2) ∂μ ≤ ∫ ω, |X j ω| ^ p ∂μ := by
  have hp0 : 0 < p / 2 := by linarith
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hs := memLp_sq_half (by linarith) (hX j)
  have e1 : ∫ ω, condVarPos X ℱ μ j ω ^ (p / 2) ∂μ = ∫ ω, |condVarPos X ℱ μ j ω| ^ (p / 2) ∂μ := by
    simp only [abs_of_nonneg (condVarPos_nonneg j _)]
  have e2 : ∫ ω, |X j ω| ^ p ∂μ = ∫ ω, |X j ω ^ 2| ^ (p / 2) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change _ = |X j ω ^ 2| ^ (p / 2)
    rw [abs_of_nonneg (sq_nonneg (X j ω)), sq_rpow_half]
  rw [e1, e2, integral_rpow_eq_toReal_eLpNorm hp0 (memLp_condVarPos hp hX j),
    integral_rpow_eq_toReal_eLpNorm hp0 hs]
  gcongr
  · exact hs.eLpNorm_ne_top
  · rw [eLpNorm_congr_ae (condVarPos_ae_eq j)]
    exact eLpNorm_condExp_le_eLpNorm _ h1

/-- A mean of two nonnegative numbers is at most their maximum. -/
theorem mixedStep_rpow_le (hp : 0 ≤ p) (j : ℕ) (ω : Ω) :
    mixedStep X ℱ μ j ω ^ (p / 2) ≤ |X j ω| ^ p + condVarPos X ℱ μ j ω ^ (p / 2) := by
  have hv := condVarPos_nonneg (X := X) (ℱ := ℱ) (μ := μ) j ω
  rw [← sq_rpow_half]
  have hx := sq_nonneg (X j ω)
  have h1 := Real.rpow_nonneg hx (p / 2)
  have h2 := Real.rpow_nonneg hv (p / 2)
  rcases le_total (X j ω ^ 2) (condVarPos X ℱ μ j ω) with h | h
  · refine (Real.rpow_le_rpow (mixedStep_nonneg j ω) ?_ (by positivity)).trans (le_add_of_nonneg_left h1)
    unfold mixedStep; linarith
  · refine (Real.rpow_le_rpow (mixedStep_nonneg j ω) ?_ (by positivity)).trans (le_add_of_nonneg_right h2)
    unfold mixedStep; linarith

theorem integrable_condVarPos_rpow (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (j : ℕ) :
    Integrable (fun ω => condVarPos X ℱ μ j ω ^ (p / 2)) μ := by
  have := integrable_rpow_of_memLp (by linarith) (memLp_condVarPos (ℱ := ℱ) hp hX j)
  simpa only [abs_of_nonneg (condVarPos_nonneg j _)] using this

theorem integrable_mixedStep_rpow (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (j : ℕ) :
    Integrable (fun ω => mixedStep X ℱ μ j ω ^ (p / 2)) μ := by
  refine ((integrable_rpow_of_memLp (by linarith) (hX j)).add
    (integrable_condVarPos_rpow (ℱ := ℱ) hp hX j)).mono' ?_ (ae_of_all _ fun ω => ?_)
  · have h1 : AEMeasurable (mixedStep X ℱ μ j) μ :=
      (((hX j).aestronglyMeasurable.aemeasurable.pow_const 2).add
        ((((stronglyMeasurable_condVarPos j).mono (ℱ.le j)).measurable.aemeasurable).const_mul 2)).div_const 3
    exact (h1.pow_const _).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg (mixedStep_nonneg j ω) _)]
    exact mixedStep_rpow_le (by linarith) j ω

theorem integral_mixedStep_rpow_le (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (j : ℕ) :
    ∫ ω, mixedStep X ℱ μ j ω ^ (p / 2) ∂μ ≤ 2 * ∫ ω, |X j ω| ^ p ∂μ := by
  have h1 := integrable_rpow_of_memLp (by linarith) (hX j)
  have h2 := integrable_condVarPos_rpow (ℱ := ℱ) hp hX j
  calc _ ≤ ∫ ω, (|X j ω| ^ p + condVarPos X ℱ μ j ω ^ (p / 2)) ∂μ :=
        integral_mono (integrable_mixedStep_rpow hp hX j) (h1.add h2) fun ω =>
          mixedStep_rpow_le (by linarith) j ω
    _ ≤ _ := by
        rw [integral_add h1 h2]
        linarith [integral_condVarPos_rpow_le (ℱ := ℱ) hp hX j]

/-- The Burkholder–Rosenthal inequality with Bochner integrals. -/
theorem integral_abs_sum_rpow_le_rosenthal [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (N : ℕ) :
    ∫ ω, |∑ j ∈ Finset.range N, X j ω| ^ p ∂μ ≤ (rosenthalConst p).toReal *
      (∫ ω, (∑ j ∈ Finset.range N, condVarPos X ℱ μ j ω) ^ (p / 2) ∂μ +
        ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ p ∂μ) := by
  have hp0 : 0 < p := by linarith
  have hX2 : ∀ j, MemLp (X j) 2 μ := fun j => (hX j).mono_exponent (by
    rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp)
  have hS : MemLp (fun ω => ∑ j ∈ Finset.range N, X j ω) (ENNReal.ofReal p) μ :=
    memLp_finsetSum _ fun j _ => hX j
  have hV : MemLp (fun ω => ∑ j ∈ Finset.range N, condVarPos X ℱ μ j ω) (ENNReal.ofReal (p / 2)) μ :=
    memLp_finsetSum _ fun j _ => memLp_condVarPos hp hX j
  have hV0 : ∀ ω, 0 ≤ ∑ j ∈ Finset.range N, condVarPos X ℱ μ j ω := fun ω =>
    Finset.sum_nonneg fun j _ => condVarPos_nonneg j ω
  have hVi : Integrable (fun ω => (∑ j ∈ Finset.range N, condVarPos X ℱ μ j ω) ^ (p / 2)) μ := by
    simpa only [abs_of_nonneg (hV0 _)] using integrable_rpow_of_memLp (by linarith) hV
  have h := lintegral_iSup_range_rpow_le_rosenthal hXm hX2 hmd hp0 N
  have hof : ∀ {f : Ω → ℝ}, MemLp f (ENNReal.ofReal p) μ →
      ∫⁻ ω, ‖f ω‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ ω, |f ω| ^ p ∂μ) := fun {f} hf => by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_rpow_of_memLp hp0 hf)
      (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun ω => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  have hVof : ∫⁻ ω, ENNReal.ofReal (compensator (fun j ω => X j ω ^ 2) ℱ μ N ω ^ (p / 2)) ∂μ =
      ENNReal.ofReal (∫ ω, (∑ j ∈ Finset.range N, condVarPos X ℱ μ j ω) ^ (p / 2) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hVi (ae_of_all _ fun ω => Real.rpow_nonneg (hV0 ω) _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j => condVarPos_ae_eq (X := X) (ℱ := ℱ) (μ := μ) j] with ω hω
    simp only [compensator, hω]
  have hJ : ∀ j, 0 ≤ ∫ ω, |X j ω| ^ p ∂μ := fun j =>
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hV1 : 0 ≤ ∫ ω, (∑ j ∈ Finset.range N, condVarPos X ℱ μ j ω) ^ (p / 2) ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (hV0 ω) _
  rw [hVof, Finset.sum_congr rfl fun j _ => hof (hX j), ← ENNReal.ofReal_sum_of_nonneg fun j _ => hJ j,
    ← ENNReal.ofReal_add hV1 (Finset.sum_nonneg fun j _ => hJ j),
    ← ENNReal.ofReal_toReal (rosenthalConst_ne_top p), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg
    (add_nonneg hV1 (Finset.sum_nonneg fun j _ => hJ j))), ← hof hS]
  refine le_trans (lintegral_mono fun ω => ENNReal.rpow_le_rpow ?_ hp0.le) h
  exact le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.range (N + 1)) => ‖∑ j ∈ Finset.range k, X j ω‖ₑ) N
    (Finset.self_mem_range_succ N) le_rfl

private theorem abs_third_sub_rpow_le {x v q : ℝ} (hx : 0 ≤ x) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    |1 / 3 * (x - v)| ^ q ≤ x ^ q + v ^ q := by
  have hx' := Real.rpow_nonneg hx q
  have hv' := Real.rpow_nonneg hv q
  rcases le_total x v with h | h
  · have h1 : |1 / 3 * (x - v)| ≤ v := abs_le.2 ⟨by linarith, by linarith⟩
    exact (Real.rpow_le_rpow (abs_nonneg _) h1 hq).trans (le_add_of_nonneg_left hx')
  · have h1 : |1 / 3 * (x - v)| ≤ x := abs_le.2 ⟨by linarith, by linarith⟩
    exact (Real.rpow_le_rpow (abs_nonneg _) h1 hq).trans (le_add_of_nonneg_right hv')

/-- The clock is close to the sum of the conditional variances. -/
theorem integral_abs_sum_mixedStep_sub_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hp : 2 < p) (hp4 : p ≤ 4) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |∑ j ∈ Finset.range N, (mixedStep X ℱ μ j ω - condVarPos X ℱ μ j ω)| ^ (p / 2) ∂μ ≤
      4 * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ p ∂μ := by
  have hp1 : 0 < p / 2 := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have e : ∀ j ω, mixedStep X ℱ μ j ω - condVarPos X ℱ μ j ω =
      (1 / 3) * (X j ω ^ 2 - condVarPos X ℱ μ j ω) := fun j ω => by unfold mixedStep; ring
  set Y : ℕ → Ω → ℝ := fun j ω => mixedStep X ℱ μ j ω - condVarPos X ℱ μ j ω with hY
  have hsq := fun j => memLp_sq_half (by linarith) (hX j)
  have hYp : ∀ j, MemLp (Y j) (ENNReal.ofReal (p / 2)) μ := fun j => by
    simp only [hY, e]
    exact ((hsq j).sub (memLp_condVarPos hp.le hX j)).const_mul _
  have hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j) := fun j =>
    (stronglyMeasurable_mixedStep hXm j).sub
      ((stronglyMeasurable_condVarPos j).mono (ℱ.mono (Nat.le_succ j)))
  have hYmd : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0 := fun j => by
    have h1 : Integrable (fun ω => X j ω ^ 2) μ := (hsq j).integrable h1p
    have h2 : Integrable (condVarPos X ℱ μ j) μ := (memLp_condVarPos hp.le hX j).integrable h1p
    have h3 : Y j = (1 / 3 : ℝ) • ((fun ω => X j ω ^ 2) - condVarPos X ℱ μ j) := by
      funext ω; exact e j ω
    rw [h3]
    filter_upwards [condExp_smul (μ := μ) (1 / 3 : ℝ) ((fun ω => X j ω ^ 2) - condVarPos X ℱ μ j) (ℱ j),
      condExp_sub h1 h2 (ℱ j), condVarPos_ae_eq (X := X) (ℱ := ℱ) (μ := μ) j] with ω h4 h5 h6
    rw [h4, Pi.smul_apply, h5, Pi.sub_apply,
      condExp_of_stronglyMeasurable (ℱ.le j) (stronglyMeasurable_condVarPos j) h2, h6, sub_self,
      smul_zero, Pi.zero_apply]
  have hYs : ∀ n, StronglyMeasurable[ℱ (n + 1)] fun ω => ∑ t ∈ Finset.range (n + 1), Y t ω := fun n =>
    Finset.stronglyMeasurable_fun_sum _ fun t ht =>
      (hYm t).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.1 ht)))
  have h := integral_abs_sum_rpow_le_of_condExp_eq_zero (μ := μ) (p := p / 2) (X := Y) hp1 (by linarith)
    (G := fun n => ℱ (n + 1)) (fun n => ℱ.le (n + 1)) hYs (fun n => hYmd (n + 1)) hYp N
  refine h.trans ?_
  have e4 : 4 * ∑ j ∈ Finset.range N, ∫ ω, |X j ω| ^ p ∂μ =
      2 * ∑ j ∈ Finset.range N, 2 * ∫ ω, |X j ω| ^ p ∂μ := by rw [← Finset.mul_sum]; ring
  rw [e4]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) zero_le_two
  have i1 := integrable_rpow_of_memLp (by linarith) (hX j)
  have i2 := integrable_condVarPos_rpow (ℱ := ℱ) hp.le hX j
  calc ∫ ω, |Y j ω| ^ (p / 2) ∂μ ≤ ∫ ω, (|X j ω| ^ p + condVarPos X ℱ μ j ω ^ (p / 2)) ∂μ := by
        refine integral_mono (integrable_rpow_of_memLp hp1 (hYp j)) (i1.add i2) fun ω => ?_
        have h1 := abs_third_sub_rpow_le (sq_nonneg (X j ω))
          (condVarPos_nonneg (X := X) (ℱ := ℱ) (μ := μ) j ω) hp1.le
        rw [sq_rpow_half (X j ω) p, ← e] at h1
        exact h1
    _ ≤ _ := by
        rw [integral_add i1 i2]
        linarith [integral_condVarPos_rpow_le (ℱ := ℱ) hp.le hX j]

end MartingaleLimit
