/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.RhoMixingFCLT
import FunctionalLimit.Stationary

/-!
# Functional central limit theorem for identically distributed ρ-mixing sequences

For identically distributed, centered, and square-integrable variables whose maximal correlation
coefficients `r j` at the distances `2 ^ j` are summable, the convergence of `E S_n ^ 2 / n` to `σ²` implies
that the interpolated partial sums converge to `t ↦ W (σ² t)`. The sequence need not be stationary. No
condition is stated on the higher moments or on the rate of mixing beyond the summability.

## Main results

* `isRhoMixingArray_normalizedRow`: the rows `n ^ (-1/2) X t`, `0 ≤ t < n`, satisfy the conditions of
  `IsRhoMixingArray`.
* `tendstoInDistribution_of_rhoMixing`: the functional central limit theorem.
* `tendstoInDistribution_of_iIndepFun`: Donsker's theorem as the special case of independent variables, in
  which all coefficients are zero.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒜 : ℤ → MeasurableSpace Ω} {r : ℕ → ℝ}

/-- The second moment above a level that tends to infinity. -/
theorem tendsto_tailSecondMoment {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {a : ι → ℝ} (ha : Tendsto a l atTop) :
    Tendsto (fun n => tailSecondMoment μ (a n) f) l (𝓝 0) := by
  have e : ∀ n, tailSecondMoment μ (a n) f = ∫ ω, (if a n < ‖f ω‖ then ‖f ω‖ ^ 2 else 0) ∂μ := fun n =>
    (setIntegral_eq_integral_ite hf (a n)).2
  simp_rw [e]
  rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ω, (0 : ℝ) ∂μ) by rw [integral_zero]]
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖f ω‖ ^ 2)
    (.of_forall fun n => (setIntegral_eq_integral_ite hf (a n)).1.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun ω => ?_) hf.norm.integrable_sq (.of_forall fun ω => ?_)
  · split_ifs
    · rw [norm_pow, norm_norm]
    · rw [norm_zero]; positivity
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually_ge_atTop ‖f ω‖] with n hn
    rw [ite_eq_right (not_lt.2 hn)]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℤ → Ω → E}

/-- The Lindeberg condition for the normalized rows of identically distributed random vectors. -/
theorem lindeberg_normalizedRow (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) {ε : ℝ}
    (hε : 0 < ε) {η : ℝ} (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
      ∑ t ∈ Finset.Ico 0 (n : ℤ), tailSecondMoment μ ε (normalizedRow X n t) ≤ η := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := tendsto_tailSecondMoment hX (hsqrt.const_mul_atTop hε)
  filter_upwards [h1.eventually (ge_mem_nhds hη), eventually_gt_atTop 0] with n h2 hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0'
  have h3 : ∀ t, tailSecondMoment μ ε (normalizedRow X n t) = (n : ℝ)⁻¹ * tailSecondMoment μ (ε * √(n : ℝ)) (X 0) :=
    fun t => by
    have hφ : Measurable fun x : E => if ε * √(n : ℝ) < ‖x‖ then ‖x‖ ^ 2 else 0 :=
      Measurable.ite (measurableSet_lt measurable_const measurable_norm) (measurable_norm.pow_const 2)
        measurable_const
    have e1 := ((hid t).comp hφ).integral_eq
    have hs' : MemLp (normalizedRow X n t) 2 μ := (hm t).const_smul _
    rw [tailSecondMoment, tailSecondMoment, (setIntegral_eq_integral_ite hs' _).2,
      (setIntegral_eq_integral_ite hX _).2]
    simp only [Function.comp_def] at e1
    rw [← e1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    have h4 : ‖normalizedRow X n t ω‖ = (√(n : ℝ))⁻¹ * ‖X t ω‖ := by
      rw [normalizedRow, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h5 : ε < (√(n : ℝ))⁻¹ * ‖X t ω‖ ↔ ε * √(n : ℝ) < ‖X t ω‖ := by
      rw [← div_eq_inv_mul, lt_div_iff₀ hs]
    beta_reduce
    rw [h4]
    simp only [h5, mul_pow, inv_pow, Real.sq_sqrt hn0'.le, mul_ite, mul_zero]
  simp only [h3, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
  rwa [← mul_assoc, mul_inv_cancel₀ hn0'.ne', one_mul]

theorem isRhoMixingArray_normalizedRow (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (j : ℕ) t, RhoMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + 2 ^ j)) (r j))
    (hr : Summable r) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    IsRhoMixingArray atTop (fun _ : ℕ => μ) (fun _ => 𝒜) r (fun n => n)
      (fun n => (√(n : ℝ))⁻¹ * l2Norm μ (X 0)) (l2Norm μ (X 0) ^ 2) (normalizedRow X) := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have hn : ∀ t, l2Norm μ (X t) = l2Norm μ (X 0) := fun t => by rw [l2Norm, l2Norm, (hid t).eLpNorm_eq]
  have h0 := l2Norm_nonneg (μ := μ) (X 0)
  have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun _ => h𝒜, fun _ => hmix, fun j => (hmix j 0).nonneg, hr, fun n => by positivity, ?_,
    fun n => ?_, fun n t _ => (hm t).const_smul _, fun n t _ => (hXm t).const_smul _, fun n t _ => ?_,
    fun n t _ => ?_, fun ε hε η hη => ?_⟩
  · simpa using (tendsto_inv_atTop_zero.comp hsqrt).mul_const (l2Norm μ (X 0))
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simpa using sq_nonneg _
    · have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [mul_pow, inv_pow, Real.sq_sqrt hn0'.le, ← mul_assoc, mul_inv_cancel₀ hn0'.ne', one_mul]
  · change ∫ ω, (√(n : ℝ))⁻¹ • X t ω ∂μ = 0
    rw [integral_smul, (hid t).integral_eq, hmean, smul_zero]
  · refine (l2Norm_const_smul (hm t) (√(n : ℝ))⁻¹).trans_le ?_
    rw [abs_of_nonneg (by positivity), hn t]
  · exact lindeberg_normalizedRow hid hX hε hη

end

/-- If `E S_n ^ 2 / n → σ²`, the second moments of the normalized partial sums up to the linear clock
converge to `σ² t`. -/
theorem tendsto_integral_sum_normalizedRow_sq {X : ℤ → Ω → ℝ} {σ2 : ℝ}
    (hσ : Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂μ) / n) atTop (𝓝 σ2))
    (t : unitInterval) : Tendsto (fun n : ℕ => ∫ ω, (∑ s ∈ Finset.Ico 0 (⌊linearClock n t⌋₊ : ℤ),
      normalizedRow X n s ω) ^ 2 ∂μ) atTop (𝓝 (σ2 * t)) := by
  have hlim := tendsto_floor_linearClock_div t
  set m : ℕ → ℕ := fun n => ⌊linearClock n t⌋₊ with hm
  set a : ℕ → ℝ := fun k => (∫ ω, (∑ t ∈ Finset.Ico 0 (k : ℤ), X t ω) ^ 2 ∂μ) / k with ha
  have e : ∀ n : ℕ, ∫ ω, (∑ s ∈ Finset.Ico 0 (m n : ℤ), normalizedRow X n s ω) ^ 2 ∂μ =
      a (m n) * ((m n : ℝ) / n) := fun n => by
    have h1 : ∀ ω, (∑ s ∈ Finset.Ico 0 (m n : ℤ), normalizedRow X n s ω) ^ 2 =
        (n : ℝ)⁻¹ * (∑ s ∈ Finset.Ico 0 (m n : ℤ), X s ω) ^ 2 := fun ω => by
      simp only [normalizedRow, smul_eq_mul]
      rw [← Finset.mul_sum, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [h1]
    rw [integral_const_mul, ha]
    rcases Nat.eq_zero_or_pos (m n) with h2 | h2
    · simp [h2]
    · have : (m n : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
      beta_reduce
      field_simp
  change Tendsto (fun n : ℕ => ∫ ω, (∑ s ∈ Finset.Ico 0 (m n : ℤ), normalizedRow X n s ω) ^ 2 ∂μ) atTop
    (𝓝 (σ2 * t))
  simp_rw [e]
  rcases t.2.1.eq_or_lt with h0 | h0
  · have h1 : ∀ n, m n = 0 := fun n => by
      have : linearClock n t = t * n := mul_comm _ _
      simp only [hm]; rw [this, ← h0]; simp
    simp [h1, ← h0]
  · refine (hσ.comp ?_).mul hlim
    have h2 : Tendsto (fun n : ℕ => (t : ℝ) * n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop h0
    refine (tendsto_nat_floor_atTop.comp h2).congr fun n => ?_
    have : linearClock n t = t * n := mul_comm _ _
    simp only [hm, Function.comp]; rw [this]

/-- **Functional central limit theorem for identically distributed ρ-mixing sequences.** The variables are
centered and square-integrable, the maximal correlation of the past and the future at the distance `2 ^ j`
is at most `r j` with `∑ⱼ r j < ∞`, and `E S_n ^ 2 / n → σ²`. -/
theorem tendstoInDistribution_of_rhoMixing {X : ℤ → Ω → ℝ} (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (j : ℕ) t, RhoMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + 2 ^ j)) (r j))
    (hr : Summable r) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {σ2 : ℝ≥0} (hσ : Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂μ) / n) atTop
      (𝓝 (σ2 : ℝ))) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
        (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W (σ2 * ⟨t, t.2.1⟩) ω', (hWc ω').comp (by fun_prop)⟩ :
        C(unitInterval, ℝ))) (fun _ => μ) P := by
  refine (isRhoMixingArray_normalizedRow h𝒜 hmix hr hXm hid hX
    hmean).tendstoInDistribution_interpolatedProcess_timeChange (η := fun t => σ2 * ⟨t, t.2.1⟩)
    monotone_linearClock (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2) (by fun_prop)
    (fun s t hst => mul_le_mul_of_nonneg_left (show (⟨s, _⟩ : ℝ≥0) ≤ ⟨t, _⟩ from hst) zero_le) (fun t => ?_)
    hW hWm hWc
  exact tendsto_integral_sum_normalizedRow_sq hσ t

/-- **Donsker's theorem** for independent and identically distributed variables, as a special case. -/
theorem tendstoInDistribution_of_iIndepFun {X : ℤ → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hind : iIndepFun X μ) (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) {σ2 : ℝ≥0} (hσ : ∫ ω, X 0 ω ^ 2 ∂μ = σ2) {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
        (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W (σ2 * ⟨t, t.2.1⟩) ω', (hWc ω').comp (by fun_prop)⟩ :
        C(unitInterval, ℝ))) (fun _ => μ) P := by
  have hle : ∀ s, MeasurableSpace.comap (X s) inferInstance ≤ mΩ := fun s => (hXm s).comap_le
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have h0 : ∀ t, ∫ ω, X t ω ∂μ = 0 := fun t => by rw [(hid t).integral_eq, hmean]
  refine tendstoInDistribution_of_rhoMixing (𝒜 := fun t => MeasurableSpace.comap (X t) inferInstance)
    (r := fun _ => 0) hle (fun j t => ?_) summable_zero (fun t => (comap_measurable _).stronglyMeasurable) hid
    hX hmean ?_ hW hWm hWc
  · refine .of_indep (iSup₂_le fun s _ => hle s) (iSup₂_le fun s _ => hle s)
      (indep_iSup_of_disjoint hle hind (Set.disjoint_left.2 fun s h1 h2 => ?_))
    have h3 : (0 : ℤ) < 2 ^ j := by positivity
    simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2
    omega
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h1 : ∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂μ = n * σ2 := by
      have h2 := IndepFun.variance_sum (s := Finset.Ico 0 (n : ℤ)) (fun t _ => hm t)
        fun s _ t _ hst => hind.indepFun hst
      have h3 : ∀ t, Var[X t; μ] = σ2 := fun t => by
        rw [(hid t).variance_eq, variance_of_integral_eq_zero (hXm 0).aemeasurable hmean, hσ]
      have h4 : ∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t) ω ∂μ = 0 := by
        simp only [Finset.sum_apply]
        rw [integral_finsetSum _ fun t _ => (hm t).integrable one_le_two]
        exact Finset.sum_eq_zero fun t _ => h0 t
      rw [variance_of_integral_eq_zero (Finset.aemeasurable_sum _ fun t _ => (hXm t).aemeasurable) h4] at h2
      simpa [h3] using h2
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [h1, mul_div_cancel_left₀ _ hn0]

end FunctionalLimit
