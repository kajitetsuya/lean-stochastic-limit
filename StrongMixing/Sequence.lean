/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.RhoMixingSequence
import StrongMixing.ArrayFCLT
import StrongMixing.Conditions

/-!
# Limit theorems for strongly mixing sequences

The variables have the same distribution, mean zero, and satisfy the condition of Doukhan, Massart, and
Rio (1994), `mixingIntegral μ a (X 0) < ∞`. `StrongMixing.Conditions` derives it from moments and rates of
mixing. The covariances have to be stationary only for the formula of the variance.

## Main results

* `isStrongMixingArray_normalizedRow`: the normalized rows satisfy the conditions of
  `StrongMixing.ArrayFCLT`.
* `tendstoInDistribution_of_strongMixing`, `tendstoInDistribution_of_strongMixing_vector`: the functional
  central limit theorem, for variables and for random vectors.
* `tendstoInDistribution_sum_of_strongMixing`: the central limit theorem.
* `integral_sum_range_sq_eq`, `tendsto_integral_sum_range_sq_div`: the variance of the partial sums of a covariance
  stationary sequence indexed by the natural numbers.
* `summable_covariance_of_strongMixing`, `tendsto_integral_sum_sq_div`: the covariances are summable, and
  `E S_n ^ 2 / n → γ 0 + 2 ∑_{k ≥ 1} γ k`.
* `tendstoInDistribution_sum_of_covarianceStationary`,
  `tendstoInDistribution_of_covarianceStationary`: the two theorems with this variance.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped InnerProductSpace ENNReal NNReal

namespace StrongMixing

section Distribution

variable {Ω Ω₀ : Type*} {mΩ : MeasurableSpace Ω} {mΩ₀ : MeasurableSpace Ω₀} {μ : Measure Ω} {ν : Measure Ω₀}
  {E : Type*} [NormedAddCommGroup E]

/-- The quantile function depends only on the distribution. -/
theorem normQuantile_eq_of_identDistrib [MeasurableSpace E] [OpensMeasurableSpace E] {Y : Ω → E} {Z : Ω₀ → E}
    (h : IdentDistrib Y Z μ ν) (u : ℝ) : normQuantile μ Y u = normQuantile ν Z u := by
  have h1 : ∀ t : ℝ≥0∞, μ {ω | t < ‖Y ω‖ₑ} = ν {ω | t < ‖Z ω‖ₑ} := fun t =>
    (h.comp measurable_eNorm).measure_mem_eq measurableSet_Ioi
  simp only [normQuantile, tailQuantile, h1]

theorem normQuantile_const_smul [NormedSpace ℝ E] {c : ℝ} (hc : 0 < c) (Y : Ω → E) (u : ℝ) :
    normQuantile μ (fun ω => c • Y ω) u = ENNReal.ofReal c * normQuantile μ Y u := by
  rw [normQuantile, normQuantile, ← tailQuantile_const_mul _ (by simpa using hc) ENNReal.ofReal_ne_top]
  congr 1
  funext ω
  rw [← ofReal_norm, ← ofReal_norm, norm_smul, Real.norm_of_nonneg hc.le, ENNReal.ofReal_mul hc.le]

end Distribution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒜 : ℤ → MeasurableSpace Ω} {a : ℕ → ℝ}

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℤ → Ω → E}

theorem isStrongMixingArray_normalizedRow (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, 0 ≤ t → StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    IsStrongMixingArray atTop (fun _ : ℕ => μ) (fun _ => 𝒜) (fun _ => a) (fun n => n)
      (fun n => (√(n : ℝ))⁻¹) 1 (fun k => (∫⁻ u in Set.Ioo 0 (2 * a k), normQuantile μ (X 0) u ^ 2).toReal)
      (normalizedRow X) := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have hsqrt : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨fun _ => h𝒜, fun _ => hmix, fun k => ENNReal.toReal_nonneg, ENNReal.summable_toReal ha,
    fun n => by positivity, tendsto_inv_atTop_zero.comp hsqrt, fun n => ?_,
    fun n t _ => (hm t).const_smul _, fun n t ht => (hXm t (Finset.mem_Ico.1 ht).1).const_smul _, fun n t _ => ?_,
    fun n t ht k => ?_, fun ε hε η hη => lindeberg_normalizedRow hid hX hε hη⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
      rw [inv_pow, Real.sq_sqrt hn0'.le, mul_inv_cancel₀ hn0'.ne']
  · change ∫ ω, (√(n : ℝ))⁻¹ • X t ω ∂μ = 0
    rw [integral_smul, (hid t).integral_eq, hmean, smul_zero]
  · have hn0 : (0 : ℝ) < n := by
      have := Finset.mem_Ico.1 ht
      exact_mod_cast this.1.trans_lt this.2
    have hs : 0 < (√(n : ℝ))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hn0)
    have h1 : ∀ u, normQuantile μ (normalizedRow X n t) u ^ 2 =
        ENNReal.ofReal ((√(n : ℝ))⁻¹ ^ 2) * normQuantile μ (X 0) u ^ 2 := fun u => by
      rw [← normQuantile_eq_of_identDistrib (hid t), ENNReal.ofReal_pow hs.le, ← mul_pow,
        ← normQuantile_const_smul hs]
      rfl
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_toReal (ne_top_of_tsum_ne_top ha k)]

/-- **Functional central limit theorem for strongly mixing sequences of random vectors.** If
`E ⟪v, S_n⟫ ^ 2 / n → q v` for every `v`, the interpolated partial sum process converges in
`C([0, 1], E)` to the Gaussian process with independent increments and variance function `t q`. -/
theorem tendstoInDistribution_of_strongMixing_vector (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {q : E → ℝ} (hq : ∀ v, Tendsto (fun n : ℕ => (∫ ω, ⟪v, ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω⟫_ℝ ^ 2 ∂μ) / n)
      atTop (𝓝 (q v))) {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν]
    (hν : IsGaussianMartingaleLaw ν fun t v => q v * t) :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
        (linearClock n)) atTop id (fun _ => μ) ν := by
  refine (isStrongMixingArray_normalizedRow h𝒜 hmix ha (fun t _ => hXm t) hid hX
    hmean).tendstoInDistribution_interpolatedProcess monotone_linearClock (fun n => (linearClock_mem n 0).1)
    (fun n => (linearClock_mem n 1).2) (fun v => by fun_prop) (fun t v => ?_) hν
  have h := tendsto_integral_sum_normalizedRow_sq (μ := μ) (X := fun t ω => ⟪v, X t ω⟫_ℝ)
    (by simpa only [inner_sum] using hq v) t
  simpa only [normalizedRow, inner_sum, inner_smul_right, smul_eq_mul] using h

end Vector

variable {X : ℤ → Ω → ℝ}

/-- **Central limit theorem for strongly mixing sequences.** If `E S_n ^ 2 / n → σ²`, then `S_n / √n`
converges in distribution to `N(0, σ²)`. -/
theorem tendstoInDistribution_sum_of_strongMixing (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {σ2 : ℝ≥0} (hσ : Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂μ) / n) atTop
      (𝓝 (σ2 : ℝ))) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) atTop id
      (fun _ => μ) (gaussianReal 0 σ2) := by
  have e : ∀ (n : ℕ) ω, ∑ t ∈ Finset.Ico 0 (n : ℤ), normalizedRow X n t ω =
      (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω := fun n ω => by
    simp only [normalizedRow, smul_eq_mul, Finset.mul_sum]
  have h := (isStrongMixingArray_normalizedRow h𝒜 hmix ha (fun t _ => hXm t) hid hX hmean).tendstoInDistribution_sum
    (k := fun n => n) (fun _ => le_rfl) (v := σ2) ?_
  · simpa only [e] using h
  · refine hσ.congr fun n => ?_
    simp only [e, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    rw [integral_const_mul, div_eq_inv_mul]

/-- **Functional central limit theorem for strongly mixing sequences**, under the condition of Doukhan,
Massart, and Rio (1994). -/
theorem tendstoInDistribution_of_strongMixing (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {σ2 : ℝ≥0} (hσ : Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂μ) / n) atTop
      (𝓝 (σ2 : ℝ))) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
        (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W (σ2 * ⟨t, t.2.1⟩) ω', (hWc ω').comp (by fun_prop)⟩ :
        C(unitInterval, ℝ))) (fun _ => μ) P := by
  refine (isStrongMixingArray_normalizedRow h𝒜 hmix ha (fun t _ => hXm t) hid hX
    hmean).tendstoInDistribution_interpolatedProcess_timeChange (η := fun t => σ2 * ⟨t, t.2.1⟩)
    monotone_linearClock (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2) (by fun_prop)
    (fun s t hst => mul_le_mul_of_nonneg_left (show (⟨s, _⟩ : ℝ≥0) ≤ ⟨t, _⟩ from hst) zero_le) (fun t => ?_)
    hW hWm hWc
  exact tendsto_integral_sum_normalizedRow_sq hσ t

/-! ### The variance -/

/-- **Rio's covariance inequality** for two variables of a strongly mixing sequence. -/
theorem ofReal_abs_integral_mul_le (h𝒜 : ∀ s, 𝒜 s ≤ mΩ) {k : ℕ} {s : ℤ} {b : ℝ}
    (hmix : AlphaMixingLE μ (pastSigmaAlgebra 𝒜 s) (futureSigmaAlgebra 𝒜 (s + k)) b)
    (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t)) (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ)
    (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ENNReal.ofReal |∫ ω, X s ω * X (s + k) ω ∂μ| ≤
      2 * ∫⁻ u in Set.Ioo 0 (2 * b), normQuantile μ (X 0) u ^ 2 := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have h0 : ∫ ω, X s ω ∂μ = 0 := by rw [(hid s).integral_eq, hmean]
  have hp : 𝒜 s ≤ pastSigmaAlgebra 𝒜 s := le_iSup₂_of_le s (Set.mem_Iic.2 le_rfl) le_rfl
  have hf : 𝒜 (s + k) ≤ futureSigmaAlgebra 𝒜 (s + k) := le_iSup₂_of_le (s + (k : ℤ)) (Set.mem_Ici.2 le_rfl) le_rfl
  have h1 := ((hmix.levelMixingLE ((hXm (s + k)).measurable.mono hf le_rfl)).tailMixingLE
    ((hXm s).measurable.mono hp le_rfl)).ofReal_abs_covariance_le
      ((hXm s).measurable.mono (h𝒜 _) le_rfl) ((hXm (s + k)).measurable.mono (h𝒜 _) le_rfl)
      ((hm s).integrable one_le_two) ((hm _).integrable one_le_two) ((hm s).integrable_mul (hm (s + k)))
  rw [h0, zero_mul, sub_zero] at h1
  simpa only [normQuantile_eq_of_identDistrib (hid _), ← sq] using h1

/-- The covariances of a strongly mixing sequence are absolutely summable. -/
theorem summable_covariance_of_strongMixing (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) (s : ℤ) :
    Summable fun k : ℕ => |∫ ω, X s ω * X (s + k) ω ∂μ| := by
  have h1 : ∑' k : ℕ, ENNReal.ofReal |∫ ω, X s ω * X (s + k) ω ∂μ| ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun k =>
      ofReal_abs_integral_mul_le h𝒜 (hmix k s) hXm hid hX hmean)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by simp) ha
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h1

omit [IsProbabilityMeasure μ] in
/-- The variance of the sum of a covariance stationary sequence indexed by the natural numbers. -/
theorem integral_sum_range_sq_eq {X : ℕ → Ω → ℝ} (hm : ∀ t, MemLp (X t) 2 μ) {γ : ℕ → ℝ}
    (hγ : ∀ s k, ∫ ω, X s ω * X (s + k) ω ∂μ = γ k) (n : ℕ) :
    ∫ ω, (∑ t ∈ Finset.range n, X t ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range n, (γ 0 + 2 * ∑ k ∈ Finset.range i, γ (k + 1)) := by
  have hI : ∀ s t, Integrable (fun ω => X s ω * X t ω) μ := fun s t => (hm s).integrable_mul (hm t)
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : MemLp (fun ω => ∑ i ∈ Finset.range n, X i ω) 2 μ := memLp_finsetSum _ fun i _ => hm i
    have h1 : ∀ ω, (∑ i ∈ Finset.range (n + 1), X i ω) ^ 2 =
        (∑ i ∈ Finset.range n, X i ω) ^ 2 +
          (X n ω * X n ω + 2 * ∑ i ∈ Finset.range n, X i ω * X n ω) := fun ω => by
      rw [Finset.sum_range_succ, ← Finset.sum_mul]; ring
    have h2 : Integrable (fun ω => 2 * ∑ i ∈ Finset.range n, X i ω * X n ω) μ :=
      (integrable_finsetSum (Finset.range n) (f := fun i ω => X i ω * X n ω) fun i _ => hI i n).const_mul 2
    simp_rw [h1]
    have h3 : Integrable (fun ω => X n ω * X n ω + 2 * ∑ i ∈ Finset.range n, X i ω * X n ω) μ :=
      (hI n n).add h2
    rw [integral_add hS.integrable_sq h3, integral_add (hI n n) h2, integral_const_mul,
      integral_finsetSum (f := fun (i : ℕ) ω => X i ω * X n ω) _ fun i _ => hI i n, ih, Finset.sum_range_succ]
    congr 2
    · simpa using hγ n 0
    · congr 1
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      rw [← hγ (n - 1 - i) (i + 1), show n - 1 - i + (i + 1) = n by omega]

omit [IsProbabilityMeasure μ] in
/-- **The long-run variance of a covariance stationary sequence** indexed by the natural numbers, with summable
covariances. -/
theorem tendsto_integral_sum_range_sq_div {X : ℕ → Ω → ℝ} (hm : ∀ t, MemLp (X t) 2 μ) {γ : ℕ → ℝ}
    (hγ : ∀ s k, ∫ ω, X s ω * X (s + k) ω ∂μ = γ k) (hs : Summable γ) :
    Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.range n, X t ω) ^ 2 ∂μ) / n) atTop
      (𝓝 (γ 0 + 2 * ∑' k, γ (k + 1))) := by
  simp_rw [integral_sum_range_sq_eq hm hγ]
  have h1 : Tendsto (fun i => γ 0 + 2 * ∑ k ∈ Finset.range i, γ (k + 1)) atTop
      (𝓝 (γ 0 + 2 * ∑' k, γ (k + 1))) :=
    (((summable_nat_add_iff 1).2 hs).hasSum.tendsto_sum_nat.const_mul 2).const_add _
  refine h1.cesaro.congr fun n => ?_
  rw [div_eq_inv_mul]

theorem sum_Ico_zero_intCast (f : ℤ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Ico 0 (n : ℤ), f t = ∑ i ∈ Finset.range n, f i := by
  refine (Finset.sum_nbij' (fun i : ℕ => (i : ℤ)) Int.toNat (fun i hi => ?_) (fun t ht => ?_) (fun i _ => ?_)
    (fun t ht => ?_) fun i _ => rfl).symm <;> simp only [Finset.mem_Ico, Finset.mem_range] at * <;> omega

omit [IsProbabilityMeasure μ] in
/-- The variance of the sum of a covariance stationary sequence. -/
theorem integral_sum_sq_eq (hm : ∀ t, MemLp (X t) 2 μ) {γ : ℕ → ℝ}
    (hγ : ∀ (s : ℤ) (k : ℕ), ∫ ω, X s ω * X (s + k) ω ∂μ = γ k) (n : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range n, (γ 0 + 2 * ∑ k ∈ Finset.range i, γ (k + 1)) := by
  simp only [fun ω => sum_Ico_zero_intCast (fun t => X t ω) n]
  exact integral_sum_range_sq_eq (X := fun i : ℕ => X i) (fun t => hm t)
    (fun s k => by simpa using hγ s k) n

omit [IsProbabilityMeasure μ] in
/-- **The long-run variance of a covariance stationary sequence** with summable covariances. -/
theorem tendsto_integral_sum_sq_div (hm : ∀ t, MemLp (X t) 2 μ) {γ : ℕ → ℝ}
    (hγ : ∀ (s : ℤ) (k : ℕ), ∫ ω, X s ω * X (s + k) ω ∂μ = γ k) (hs : Summable γ) :
    Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂μ) / n) atTop
      (𝓝 (γ 0 + 2 * ∑' k, γ (k + 1))) := by
  simp only [fun (n : ℕ) ω => sum_Ico_zero_intCast (fun t => X t ω) n]
  exact tendsto_integral_sum_range_sq_div (X := fun i : ℕ => X i) (fun t => hm t)
    (fun s k => by simpa using hγ s k) hs

omit [IsProbabilityMeasure μ] in
theorem longRunVariance_nonneg (hm : ∀ t, MemLp (X t) 2 μ) {γ : ℕ → ℝ}
    (hγ : ∀ (s : ℤ) (k : ℕ), ∫ ω, X s ω * X (s + k) ω ∂μ = γ k) (hs : Summable γ) :
    0 ≤ γ 0 + 2 * ∑' k, γ (k + 1) :=
  ge_of_tendsto' (tendsto_integral_sum_sq_div hm hγ hs) fun n =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg n)

theorem summable_of_strongMixing (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ : ∀ (s : ℤ) (k : ℕ), ∫ ω, X s ω * X (s + k) ω ∂μ = γ k) : Summable γ := by
  have h := summable_covariance_of_strongMixing h𝒜 hmix ha hXm hid hX hmean 0
  simp only [hγ] at h
  exact h.of_abs

/-- **The central limit theorem of Doukhan, Massart, and Rio (1994).** The variables have the same
distribution and stationary covariances `γ`. The limit of `S_n / √n` is normal with variance
`γ 0 + 2 ∑_{k ≥ 1} γ k`. -/
theorem tendstoInDistribution_sum_of_covarianceStationary (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ : ∀ (s : ℤ) (k : ℕ), ∫ ω, X s ω * X (s + k) ω ∂μ = γ k) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) atTop id
      (fun _ => μ) (gaussianReal 0 (γ 0 + 2 * ∑' k, γ (k + 1)).toNNReal) := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have hs := summable_of_strongMixing h𝒜 hmix ha hXm hid hX hmean hγ
  refine tendstoInDistribution_sum_of_strongMixing h𝒜 hmix ha hXm hid hX hmean ?_
  rw [Real.coe_toNNReal _ (longRunVariance_nonneg hm hγ hs)]
  exact tendsto_integral_sum_sq_div hm hγ hs

/-- **The functional central limit theorem of Doukhan, Massart, and Rio (1994)**, with the variance
`γ 0 + 2 ∑_{k ≥ 1} γ k`. -/
theorem tendstoInDistribution_of_covarianceStationary (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {γ : ℕ → ℝ} (hγ : ∀ (s : ℤ) (k : ℕ), ∫ ω, X s ω * X (s + k) ω ∂μ = γ k)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
        (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W ((γ 0 + 2 * ∑' k, γ (k + 1)).toNNReal * ⟨t, t.2.1⟩) ω',
        (hWc ω').comp (by fun_prop)⟩ : C(unitInterval, ℝ))) (fun _ => μ) P := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have hs := summable_of_strongMixing h𝒜 hmix ha hXm hid hX hmean hγ
  refine tendstoInDistribution_of_strongMixing h𝒜 hmix ha hXm hid hX hmean ?_ hW hWm hWc
  rw [Real.coe_toNNReal _ (longRunVariance_nonneg hm hγ hs)]
  exact tendsto_integral_sum_sq_div hm hγ hs

end StrongMixing
