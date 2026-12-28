/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimitExamples.Variance
import LongRunVarianceExamples.Autoregression

/-!
# An autoregression

`tendstoInDistribution_ar`: the functional central limit theorem for a stationary first-order autoregression with
bounded independent innovations, from the theorem for near-epoch dependent arrays. The conditions are checked in
the same way as in `LongRunVarianceExamples.neweyWest_ar`.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open LongRunVarianceExamples
open scoped ENNReal NNReal InnerProductSpace

namespace FunctionalLimitExamples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q] {ρ : ℝ}

/-- The variance of the partial sums of an autoregression: `E S_n² / n → v / (1 - ρ)²`. -/
theorem tendsto_integral_sq_sum_ar (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hb : ∀ t ω, |ε t ω| ≤ 1) (hz : ∀ t, ∫ ω, ε t ω ∂P = 0) {v : ℝ} (hv : ∀ t, ∫ ω, ε t ω ^ 2 ∂P = v) :
    Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), ar ρ ε t ω) ^ 2 ∂P) / n) atTop
      (𝓝 ((1 - ρ)⁻¹ ^ 2 * v)) := by
  have hρ : 0 < 1 - ρ := by linarith
  have hm2 : ∀ t, MemLp (ε t) 2 P := fun t =>
    .of_bound (hm t).aestronglyMeasurable 1 (.of_forall fun ω => hb t ω)
  have ha2 : ∀ t, MemLp (ar ρ ε t) 2 P := fun t =>
    .of_bound (measurable_ar hm t).aestronglyMeasurable _ (.of_forall fun ω => abs_ar_le h0 h1 hb t ω)
  have hA := tendsto_integral_add_sq_div (P := P) (A := fun n ω => (1 - ρ)⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), ε t ω)
    (B := fun n ω => (1 - ρ)⁻¹ * (ρ * (ar ρ ε (-1) ω - ar ρ ε (n - 1) ω))) (v := (1 - ρ)⁻¹ ^ 2 * v)
    (C := ((1 - ρ)⁻¹ * (ρ * (2 * (1 - ρ)⁻¹))) ^ 2)
    (fun n => (memLp_finsetSum _ fun t _ => hm2 t).const_mul _)
    (fun n => (((ha2 _).sub (ha2 _)).const_mul _).const_mul _) (fun n => ?_) (fun n => ?_)
  · refine hA.congr fun n => ?_
    congr 2; ext ω
    have e : ∑ t ∈ Finset.Ico 0 (n : ℤ), ar ρ ε t ω =
        ρ * ∑ t ∈ Finset.Ico 0 (n : ℤ), ar ρ ε (t - 1) ω + ∑ t ∈ Finset.Ico 0 (n : ℤ), ε t ω := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => ar_eq h0 h1 hb t ω
    rw [sum_Ico_sub_one (fun t => ar ρ ε t ω)] at e
    congr 1
    rw [← mul_add, inv_mul_eq_iff_eq_mul₀ hρ.ne']
    linarith
  · simp only [mul_pow]
    rw [integral_const_mul, integral_sq_sum_of_iIndepFun hm2 hi hz hv]; ring
  · refine (integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _) (integrable_const
      (((1 - ρ)⁻¹ * (ρ * (2 * (1 - ρ)⁻¹))) ^ 2)) (.of_forall fun ω => ?_)).trans (by simp)
    have h2 : |ar ρ ε (-1) ω - ar ρ ε (n - 1) ω| ≤ 2 * (1 - ρ)⁻¹ := by
      have := abs_sub (ar ρ ε (-1) ω) (ar ρ ε (n - 1) ω)
      linarith [abs_ar_le h0 h1 hb (-1) ω, abs_ar_le h0 h1 hb (n - 1) ω]
    refine sq_le_sq' ?_ ?_ <;> [skip; skip]
    · have := (abs_le.1 h2).1
      rw [← mul_neg, ← mul_neg]
      gcongr
    · have := (abs_le.1 h2).2
      gcongr

/-- The normalized autoregression is near-epoch dependent on its innovations, which are strong mixing. -/
theorem isNearEpochArray_ar (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hb : ∀ t ω, |ε t ω| ≤ 1) (hz : ∀ t, ∫ ω, ε t ω ∂P = 0) :
    ∃ C, IsNearEpochArray (fun _ : ℕ => P) (fun _ => base ε) (fun m => if m = 0 then 1 else 0) 4 (1 / 2) 1 C
      ((1 - ρ)⁻¹ ^ 2) (fun n : ℕ => Finset.Ico 0 (n : ℤ)) (fun n _ => (1 - ρ)⁻¹ * (√(n : ℝ))⁻¹)
      (fun n t ω => (√(n : ℝ))⁻¹ * ar ρ ε t ω) := by
  obtain ⟨L, hL⟩ : ∃ L, L = (1 - ρ)⁻¹ := ⟨_, rfl⟩
  rw [← hL]
  have hL0 : 0 < L := hL ▸ inv_pos.2 (by linarith)
  have hle : ∀ s, base ε s ≤ mΩ := fun s => (hm s).comap_le
  set X : ℕ → ℤ → Ω → ℝ := fun n t ω => (√(n : ℝ))⁻¹ * ar ρ ε t ω with hXdef
  have hXm : ∀ n t, Measurable (X n t) := fun n t => (measurable_ar hm t).const_mul _
  have hXb : ∀ n t ω, ‖X n t ω‖ ≤ L * (√(n : ℝ))⁻¹ := fun n t ω => by
    rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hL ▸ abs_ar_le h0 h1 hb t ω) (by positivity)
  have hXp : ∀ n t (q : ℝ≥0∞), MemLp (X n t) q P := fun n t q =>
    .of_bound (hXm n t).aestronglyMeasurable _ (.of_forall (hXb n t))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ m : ℕ, (m : ℝ) * ρ ^ m ≤ C := by
    obtain ⟨C, hC⟩ := (tendsto_self_mul_const_pow_of_lt_one h0 h1).bddAbove_range
    exact ⟨C, fun m => hC ⟨m, rfl⟩⟩
  have hc : ∀ (n : ℕ) (_ : ℤ), 0 ≤ L * (√(n : ℝ))⁻¹ := fun _ _ => by positivity
  have hsq : ∀ n : ℕ, (L * (√(n : ℝ))⁻¹) ^ 2 = L ^ 2 * (n : ℝ)⁻¹ := fun n => by
    rw [mul_pow, inv_pow (√_), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hS : ∀ n : ℕ, ∑ t ∈ Finset.Ico 0 (n : ℤ), (L * (√(n : ℝ))⁻¹) ^ 2 ≤ L ^ 2 := fun n => by
    rw [Finset.sum_const, hsq, Int.card_Ico, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp; positivity
    · simp; field_simp; rfl
  have hmix : ∀ (n : ℕ) t (m : ℕ), StrongMixing.AlphaMixingLE P (pastSigmaAlgebra (base ε) t)
      (futureSigmaAlgebra (base ε) (t + m)) (if m = 0 then 1 else 0) := fun _ => mixing hm hi
  have hα : ∀ m : ℕ, (if m = 0 then 1 else 0 : ℝ) ≤
      1 * ((m : ℝ) + 1) ^ (-((1 + 2 * (1 / 2 : ℝ)) / (1 - 2 / 4))) := fun m => by
    split_ifs with h
    · simp [h]
    · positivity
  have hmom : ∀ n : ℕ, ∀ t ∈ Finset.Ico 0 (n : ℤ), ∫ ω, ‖X n t ω‖ ^ (4 : ℝ) ∂P ≤ (L * (√(n : ℝ))⁻¹) ^ (4 : ℝ) :=
    fun n t _ => by
      have h := integral_mono_of_nonneg (μ := P) (.of_forall fun ω => by positivity)
        (integrable_const ((L * (√(n : ℝ))⁻¹) ^ (4 : ℝ)))
        (.of_forall fun ω => Real.rpow_le_rpow (norm_nonneg _) (hXb n t ω) (by norm_num))
      simpa using h
  have hmean : ∀ n : ℕ, ∀ t ∈ Finset.Ico 0 (n : ℤ), ∫ ω, X n t ω ∂P = 0 := fun n t _ => by
    simp only [hXdef, integral_const_mul, integral_ar h0 h1 hm hb hz, mul_zero]
  have hNED : ∀ n : ℕ, ∀ t ∈ Finset.Ico 0 (n : ℤ), ∀ m : ℕ,
      ∫ ω, ‖X n t ω - P[X n t | windowSigmaAlgebra (base ε) (t - m) (t + m)] ω‖ ^ 2 ∂P ≤
        (L * (√(n : ℝ))⁻¹ * (C * ((m : ℝ) + 1) ^ (-(1 / 2 + 1 / 2 : ℝ)))) ^ 2 := fun n t _ m => by
    set W := windowSigmaAlgebra (base ε) (t - m) (t + m)
    have hW : W ≤ mΩ := windowSigmaAlgebra_le hle _ _
    set Y : Ω → ℝ := fun ω => (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range (m + 1), ρ ^ j * ε (t - j) ω
    have hYW : StronglyMeasurable[W] Y := by
      refine Measurable.stronglyMeasurable (Measurable.const_mul (Finset.measurable_fun_sum _ fun j hj => ?_) _)
      have hj' := Finset.mem_range.1 hj
      have : base ε (t - j) ≤ W := le_iSup₂_of_le (t - (j : ℤ)) (by rw [Set.mem_Icc]; omega) le_rfl
      exact ((comap_measurable (ε (t - j))).mono this le_rfl).const_mul _
    have hd : ∀ ω, ‖X n t ω - Y ω‖ ≤ L * (√(n : ℝ))⁻¹ * ρ ^ (m + 1) := fun ω => by
      simp only [hXdef, Y]
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ (√(n : ℝ))⁻¹ * (ρ ^ (m + 1) * L) :=
            mul_le_mul_of_nonneg_left (hL ▸ abs_ar_sub_le h0 h1 hb t ω _) (by positivity)
        _ = _ := by ring
    have hY2 : MemLp Y 2 P := .of_bound (hYW.mono hW).aestronglyMeasurable
      (L * (√(n : ℝ))⁻¹ + L * (√(n : ℝ))⁻¹ * ρ ^ (m + 1)) (.of_forall fun ω => by
        have := norm_sub_le (X n t ω) (X n t ω - Y ω)
        rw [sub_sub_cancel] at this
        linarith [hXb n t ω, hd ω])
    calc _ ≤ ∫ ω, ‖X n t ω - Y ω‖ ^ 2 ∂P := integral_sub_condExp_le hW (hXp n t 2) hY2 hYW
      _ ≤ ∫ _, (L * (√(n : ℝ))⁻¹ * ρ ^ (m + 1)) ^ 2 ∂P :=
          integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _) (integrable_const _)
            (.of_forall fun ω => pow_le_pow_left₀ (norm_nonneg _) (hd ω) 2)
      _ ≤ _ := by
          rw [integral_const, probReal_univ, one_smul]
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
          have h2 := hC (m + 1)
          rw [show -(1 / 2 + 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          push_cast at h2; linarith
  exact ⟨C, by norm_num, by norm_num, one_pos, fun _ => hle, hmix, hα, hc, hS, fun n t _ => hXp n t _, hmom, hmean,
    hNED⟩

/-- **The functional central limit theorem for an autoregression** `X t = ρ X (t - 1) + ε t` with bounded
independent innovations of variance `v`, from the near-epoch theorem. The limit is a Brownian motion with
variance `v / (1 - ρ)²`. -/
theorem tendstoInDistribution_ar (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hb : ∀ t ω, |ε t ω| ≤ 1) (hz : ∀ t, ∫ ω, ε t ω ∂P = 0) {v : ℝ≥0} (hv : ∀ t, ∫ ω, ε t ω ^ 2 ∂P = v)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W Q) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess
        (fun j : ℕ => normalizedRow (ar ρ ε) n j ω) n (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W (((1 - ρ)⁻¹ ^ 2 * v).toNNReal * ⟨t, t.2.1⟩) ω',
        (hWc ω').comp (by fun_prop)⟩ : C(unitInterval, ℝ))) (fun _ => P) Q := by
  obtain ⟨C, key⟩ := isNearEpochArray_ar h0 h1 hm hi hb hz
  refine tendstoInDistribution_of_nearEpoch key (uniformlyNegligible_stationary _) monotone_linearClock
    (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2)
    (η := fun t => ((1 - ρ)⁻¹ ^ 2 * v).toNNReal * ⟨t, t.2.1⟩) (by fun_prop)
    (fun s t hst => mul_le_mul_of_nonneg_left (show (⟨s, _⟩ : ℝ≥0) ≤ ⟨t, _⟩ from hst) zero_le) (fun t => ?_)
    hW hWm hWc
  have := tendsto_integral_sq_sum_floor (tendsto_integral_sq_sum_ar h0 h1 hm hi hb hz hv) t
  have e : ∀ a : ℝ, 0 ≤ a → ((a.toNNReal * ⟨t, t.2.1⟩ : ℝ≥0) : ℝ) = a * t := fun a ha =>
    congrArg (· * (t : ℝ)) (Real.coe_toNNReal a ha)
  exact this.mono_right (le_of_eq (congrArg 𝓝 (e _ (by positivity)).symm))

end FunctionalLimitExamples
