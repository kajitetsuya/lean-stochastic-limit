/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Sequence
import FunctionalLimit.GaussianLimit
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Limit theorems for strongly mixing sequences of random vectors

The limits are given explicitly: a multivariate normal distribution, or a combination of independent Brownian
motions. For covariance stationary sequences, the covariance matrix is `Γ 0 + ∑_{k ≥ 1} (Γ k + (Γ k)ᵀ)`. Applied to
`(f₁(ξ t), …, f_d(ξ t))`, the central limit theorem gives the convergence of the finite-dimensional distributions of
an empirical process; the σ-algebras are then those of the variables `ξ t`, which can take values in any measurable
space.

## Main results

* `exists_sum_inner_sq_eq`: a limit of positive semidefinite quadratic forms is a sum of squares `∑ᵢ ⟪a i, v⟫ ^ 2`.
* `tendstoInDistribution_sum_of_strongMixing_vector`: the central limit theorem, for a limit given by its
  one-dimensional projections.
* `tendstoInDistribution_sum_multivariateGaussian`: the central limit theorem with the covariance series
  (Rio 2017, Corollary 4.1).
* `tendstoInDistribution_brownianMotion_of_strongMixing`: the functional central limit theorem, with the limit built
  from independent Brownian motions, and `tendstoInDistribution_brownianMotion_of_covarianceStationary`, with the
  covariance series.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped InnerProductSpace ENNReal NNReal Matrix

namespace StrongMixing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Quadratic forms -/

/-- **A pointwise limit of positive semidefinite quadratic forms is a sum of squares.** The vectors `a i` play the
role of the columns of a square root of the covariance matrix. -/
theorem exists_sum_inner_sq_eq {f : ℕ → E → E → ℝ} (hadd : ∀ n v v' w, f n (v + v') w = f n v w + f n v' w)
    (hsmul : ∀ n (c : ℝ) v w, f n (c • v) w = c * f n v w) (hsymm : ∀ n v w, f n v w = f n w v)
    (hnn : ∀ n v, 0 ≤ f n v v) {q : E → ℝ} (hq : ∀ v, Tendsto (fun n => f n v v) atTop (𝓝 (q v))) :
    ∃ a : Fin (Module.finrank ℝ E) → E, ∀ v, ∑ i, ⟪a i, v⟫_ℝ ^ 2 = q v := by
  -- the limit of the bilinear forms
  set β : E → E → ℝ := fun v w => (q (v + w) - q v - q w) / 2 with hβ
  have hlim : ∀ v w, Tendsto (fun n => f n v w) atTop (𝓝 (β v w)) := fun v w => by
    refine ((((hq (v + w)).sub (hq v)).sub (hq w)).div_const 2).congr fun n => ?_
    rw [hadd, hsymm n v (v + w), hsymm n w (v + w), hadd, hadd, hsymm n w v]; ring
  have hβadd : ∀ v v' w, β (v + v') w = β v w + β v' w := fun v v' w =>
    tendsto_nhds_unique (hlim _ _) (((hlim v w).add (hlim v' w)).congr fun n => (hadd n v v' w).symm)
  have hβsmul : ∀ (c : ℝ) v w, β (c • v) w = c * β v w := fun c v w =>
    tendsto_nhds_unique (hlim _ _) (((hlim v w).const_mul c).congr fun n => (hsmul n c v w).symm)
  have hβsymm : ∀ v w, β v w = β w v := fun v w =>
    tendsto_nhds_unique (hlim _ _) ((hlim w v).congr fun n => hsymm n w v)
  have hβq : ∀ v, β v v = q v := fun v => tendsto_nhds_unique (hlim v v) (hq v)
  -- the operator of the limit
  let b := stdOrthonormalBasis ℝ E
  let T : E →ₗ[ℝ] E :=
    { toFun := fun v => ∑ i, β v (b i) • b i
      map_add' := fun v w => by simp only [hβadd, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [hβsmul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hT : ∀ v w, ⟪T v, w⟫_ℝ = β v w := fun v w => by
    let L : E →ₗ[ℝ] ℝ :=
      { toFun := fun w => β w v
        map_add' := fun w w' => hβadd w w' v
        map_smul' := fun c w => by simp [hβsmul] }
    have h1 : β v w = L (∑ i, ⟪b i, w⟫_ℝ • b i) := by rw [b.sum_repr' w]; exact hβsymm v w
    rw [h1, map_sum]
    change ⟪∑ i, β v (b i) • b i, w⟫_ℝ = _
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, map_smul, smul_eq_mul, mul_comm]
    exact congrArg _ (hβsymm v (b i))
  have hTs : T.IsSymmetric := fun v w => by
    rw [hT, real_inner_comm, hT, hβsymm]
  let e := hTs.eigenvectorBasis rfl
  let l := hTs.eigenvalues rfl
  have he : ∀ i, T (e i) = l i • e i := fun i => hTs.apply_eigenvectorBasis rfl i
  have hl : ∀ i, 0 ≤ l i := fun i => by
    have h1 : ⟪T (e i), e i⟫_ℝ = l i := by
      rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i]; ring
    rw [← h1, hT, hβq]
    exact ge_of_tendsto' (hq _) fun n => hnn n _
  refine ⟨fun i => √(l i) • e i, fun v => ?_⟩
  rw [← hβq, ← hT, ← e.sum_inner_mul_inner (T v) v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hTs v (e i), he, real_inner_smul_right, real_inner_smul_left, mul_pow, Real.sq_sqrt (hl i),
    real_inner_comm v (e i)]
  ring

/-! ### Limit theorems -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace E] [BorelSpace E] {𝒜 : ℤ → MeasurableSpace Ω} {a : ℕ → ℝ} {X : ℤ → Ω → E}

omit [MeasurableSpace E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem mixingIntegral_inner_ne_top (ha : mixingIntegral μ a (X 0) ≠ ∞) (v : E) :
    mixingIntegral μ a (fun ω => ⟪v, X 0 ω⟫_ℝ) ≠ ∞ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ‖v‖ ^ 2)) ha) ?_
  rw [mixingIntegral, mixingIntegral, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun u => normQuantile_inner_sq_le μ v (X 0) u

/-- **Central limit theorem for strongly mixing sequences of random vectors.** If `E ⟪v, S_n⟫ ^ 2 / n → q v` for
every `v`, then `S_n / √n` converges in distribution to the law whose projection on `v` is `N(0, q v)`. -/
theorem tendstoInDistribution_sum_of_strongMixing_vector (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {q : E → ℝ} (hq : ∀ v, Tendsto (fun n : ℕ => (∫ ω, ⟪v, ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω⟫_ℝ ^ 2 ∂μ) / n)
      atTop (𝓝 (q v))) {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : ∀ v, ν.map (fun x => ⟪v, x⟫_ℝ) = gaussianReal 0 (q v).toNNReal) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) atTop id
      (fun _ => μ) ν := by
  have hXm' : ∀ t, Measurable (X t) := fun t => ((hXm t).mono (h𝒜 t)).measurable
  refine MeasureTheory.TendstoInDistribution.of_inner measurable_id.aemeasurable
    (fun n => ((Finset.measurable_fun_sum _ fun t _ => hXm' t).const_smul _).aemeasurable) fun v => ?_
  have hq0 : 0 ≤ q v := ge_of_tendsto' (hq v) fun n =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg n)
  have h := tendstoInDistribution_sum_of_strongMixing (X := fun t ω => ⟪v, X t ω⟫_ℝ) (σ2 := (q v).toNNReal) h𝒜 hmix
    (mixingIntegral_inner_ne_top ha v) (fun t => stronglyMeasurable_const.inner (hXm t))
    (fun t => (hid t).comp (u := fun x => ⟪v, x⟫_ℝ) (by fun_prop)) (hX.const_inner v)
    (by rw [integral_inner (hX.integrable one_le_two), hmean, inner_zero_right])
    (by simpa only [Real.coe_toNNReal _ hq0, inner_sum] using hq v)
  have e : ∀ (n : ℕ) ω, ⟪(√(n : ℝ))⁻¹ • ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω, v⟫_ℝ =
      (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), ⟪v, X t ω⟫_ℝ := fun n ω => by
    rw [real_inner_comm, real_inner_smul_right, inner_sum]
  have e2 : ν.map (fun x => ⟪id x, v⟫_ℝ) = gaussianReal 0 (q v).toNNReal := by
    rw [← hν v]; congr 1; funext x; exact real_inner_comm _ _
  simp only [e]
  refine ⟨h.forall_aemeasurable, by fun_prop, ?_⟩
  have h2 := h.tendsto
  convert h2 using 2
  refine Subtype.ext ?_
  change ν.map _ = (gaussianReal 0 (q v).toNNReal).map id
  rw [e2, Measure.map_id]

/-- **Functional central limit theorem for strongly mixing sequences of random vectors, with an explicit limit.** If
`E ⟪v, S_n⟫ ^ 2 / n → ∑ᵢ ⟪b i, v⟫ ^ 2` for every `v`, the interpolated partial sum process converges in
`C([0, 1], E)` to `t ↦ ∑ᵢ W i t • b i`, for independent Brownian motions `W i`. Vectors `b i` with this property exist
whenever the limits exist (`exists_sum_inner_sq_eq`). -/
theorem tendstoInDistribution_brownianMotion_of_strongMixing (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
    (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
    (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {d : Type*} [Fintype d] {b : d → E}
    (hb : ∀ v, Tendsto (fun n : ℕ => (∫ ω, ⟪v, ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω⟫_ℝ ^ 2 ∂μ) / n)
      atTop (𝓝 (∑ i, ⟪b i, v⟫_ℝ ^ 2)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P] {W : d → ℝ≥0 → Ω' → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) P) (hWi : iIndepFun (fun i ω' t => W i t ω') P)
    (hWm : ∀ i t, Measurable (W i t)) (hWc : ∀ i ω', Continuous fun t => W i t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
        (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => ∑ i, W i ⟨t, t.2.1⟩ ω' • b i, continuous_finsetSum _ fun i _ =>
        ((hWc i ω').comp (by fun_prop)).smul continuous_const⟩ : C(unitInterval, E))) (fun _ => μ) P := by
  have hCc : ∀ (i : d) (_ : Unit), Continuous fun t : unitInterval => (⟨t, t.2.1⟩ : ℝ≥0) := fun _ _ => by fun_prop
  set G : Ω' → C(unitInterval, E) := fun ω' =>
    timeChangedBrownianPath (C := fun _ t _ => ⟨t, t.2.1⟩) hWc hCc (fun i _ => b i) ((), ω') with hG
  have hGm : Measurable G := (measurable_timeChangedBrownianPath_mk hWm hWc hCc ())
  have hlaw := isGaussianMartingaleLaw_map_timeChangedBrownianPath (C := fun _ (t : unitInterval) _ => ⟨t, t.2.1⟩)
    (a := fun i (_ : Unit) => b i) hW hWi hWm hWc hCc (ω := ()) (fun i s t h => h)
  have : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hGm.aemeasurable).2 inferInstance
  have h := tendstoInDistribution_of_strongMixing_vector h𝒜 hmix ha hXm hid hX hmean hb (ν := P.map G) (by
    convert hlaw using 3 with t v
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
  refine ⟨h.forall_aemeasurable, hGm.aemeasurable, ?_⟩
  have h2 := h.tendsto
  convert h2 using 2
  refine Subtype.ext ?_
  change P.map G = (P.map G).map id
  rw [Measure.map_id]

/-! ### The covariance series -/

section Series

variable {ι : Type*} [Fintype ι] {X : ℤ → Ω → EuclideanSpace ℝ ι} {Γ : ℕ → Matrix ι ι ℝ}

/-- The long-run covariance matrix `Γ 0 + ∑_{k ≥ 1} (Γ k + (Γ k)ᵀ)`. -/
noncomputable def longRunCovariance (Γ : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => Γ 0 i j + ∑' k, (Γ (k + 1) i j + Γ (k + 1) j i)

theorem dotProduct_mulVec_eq (M : Matrix ι ι ℝ) (v w : ι → ℝ) :
    v ⬝ᵥ M *ᵥ w = ∑ i, ∑ j, v i * w j * M i j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [IsProbabilityMeasure μ] in
theorem integral_inner_mul_inner (hm : ∀ t, MemLp (X t) 2 μ)
    (hΓ : ∀ (s : ℤ) (k : ℕ) i j, ∫ ω, X s ω i * X (s + k) ω j ∂μ = Γ k i j) (v : EuclideanSpace ℝ ι) (s : ℤ) (k : ℕ) :
    ∫ ω, ⟪v, X s ω⟫_ℝ * ⟪v, X (s + k) ω⟫_ℝ ∂μ = v ⬝ᵥ Γ k *ᵥ v := by
  have hmi : ∀ t i, MemLp (fun ω => X t ω i) 2 μ := fun t i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hm t)
  have hI : ∀ i j, Integrable (fun ω => v i * v j * (X s ω i * X (s + k) ω j)) μ := fun i j =>
    ((hmi s i).integrable_mul (hmi (s + k) j)).const_mul _
  have e : ∀ ω, ⟪v, X s ω⟫_ℝ * ⟪v, X (s + k) ω⟫_ℝ = ∑ i, ∑ j, v i * v j * (X s ω i * X (s + k) ω j) := fun ω => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hI i j, dotProduct_mulVec_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hI i j]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hΓ]

/-- The quadratic form of the long-run covariance matrix. -/
theorem dotProduct_longRunCovariance (hs : ∀ i j, Summable fun k => Γ (k + 1) i j + Γ (k + 1) j i) (v : ι → ℝ) :
    v ⬝ᵥ longRunCovariance Γ *ᵥ v = v ⬝ᵥ Γ 0 *ᵥ v + 2 * ∑' k, v ⬝ᵥ Γ (k + 1) *ᵥ v := by
  have h1 : ∀ k, 2 * (v ⬝ᵥ Γ (k + 1) *ᵥ v) = ∑ i, ∑ j, v i * v j * (Γ (k + 1) i j + Γ (k + 1) j i) := fun k => by
    simp only [mul_add, Finset.sum_add_distrib]
    rw [two_mul, dotProduct_mulVec_eq]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [← tsum_mul_left]
  simp_rw [h1]
  rw [Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => (hs i j).mul_left _, dotProduct_mulVec_eq,
    dotProduct_mulVec_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Summable.tsum_finsetSum fun j _ => (hs i j).mul_left _, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [longRunCovariance, Matrix.of_apply, tsum_mul_left]; ring

variable (h𝒜 : ∀ s, 𝒜 s ≤ mΩ)
  (hmix : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k))
  (ha : mixingIntegral μ a (X 0) ≠ ∞) (hXm : ∀ t, StronglyMeasurable[𝒜 t] (X t))
  (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
  (hΓ : ∀ (s : ℤ) (k : ℕ) i j, ∫ ω, X s ω i * X (s + k) ω j ∂μ = Γ k i j)

include h𝒜 hmix ha hXm hid hX hmean hΓ

theorem summable_dotProduct_mulVec (v : EuclideanSpace ℝ ι) : Summable fun k => v ⬝ᵥ Γ k *ᵥ v :=
  summable_of_strongMixing (X := fun t ω => ⟪v, X t ω⟫_ℝ) h𝒜 hmix (mixingIntegral_inner_ne_top ha v)
    (fun t => stronglyMeasurable_const.inner (hXm t)) (fun t => (hid t).comp (u := fun x => ⟪v, x⟫_ℝ) (by fun_prop))
    (hX.const_inner v) (by rw [integral_inner (hX.integrable one_le_two), hmean, inner_zero_right])
    (integral_inner_mul_inner (fun t => (hid t).memLp_iff.2 hX) hΓ v)

/-- The series in the long-run covariance matrix converge. -/
theorem summable_covariance_add_transpose (i j : ι) : Summable fun k => Γ (k + 1) i j + Γ (k + 1) j i := by
  classical
  have h := summable_dotProduct_mulVec h𝒜 hmix ha hXm hid hX hmean hΓ
  have h1 := ((h (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)).sub (h (EuclideanSpace.single i 1))).sub
    (h (EuclideanSpace.single j 1))
  refine ((summable_nat_add_iff 1).2 h1).congr fun k => ?_
  simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

/-- The variances of the normalized partial sums converge to the quadratic form of the long-run covariance
matrix. -/
theorem tendsto_integral_inner_sum_sq_div (v : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ => (∫ ω, ⟪v, ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω⟫_ℝ ^ 2 ∂μ) / n) atTop
      (𝓝 (v ⬝ᵥ longRunCovariance Γ *ᵥ v)) := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  rw [dotProduct_longRunCovariance (summable_covariance_add_transpose h𝒜 hmix ha hXm hid hX hmean hΓ)]
  simp_rw [inner_sum]
  exact tendsto_integral_sum_sq_div (γ := fun k => v ⬝ᵥ Γ k *ᵥ v) (fun t => (hm t).const_inner v)
    (integral_inner_mul_inner hm hΓ v) (summable_dotProduct_mulVec h𝒜 hmix ha hXm hid hX hmean hΓ v)

theorem posSemidef_longRunCovariance : (longRunCovariance Γ).PosSemidef := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, longRunCovariance, Matrix.of_apply, star_trivial]
    have h0 := hΓ 0 0 i j
    have h1 := hΓ 0 0 j i
    simp only [Nat.cast_zero, add_zero] at h0 h1
    rw [← h0, ← h1]
    congr 1
    · exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
    · exact tsum_congr fun k => add_comm _ _
  · exact ge_of_tendsto' (tendsto_integral_inner_sum_sq_div h𝒜 hmix ha hXm hid hX hmean hΓ (WithLp.toLp 2 v))
      fun n => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg n)

/-- **Central limit theorem for strongly mixing random vectors with the covariance series** (Rio 2017,
Corollary 4.1). The vectors have the same distribution and stationary covariances `Γ k`. The limit of `S_n / √n` is
normal with covariance matrix `Γ 0 + ∑_{k ≥ 1} (Γ k + (Γ k)ᵀ)`. -/
theorem tendstoInDistribution_sum_multivariateGaussian [DecidableEq ι] :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) atTop id
      (fun _ => μ) (multivariateGaussian 0 (longRunCovariance Γ)) := by
  refine tendstoInDistribution_sum_of_strongMixing_vector h𝒜 hmix ha hXm hid hX hmean
    (tendsto_integral_inner_sum_sq_div h𝒜 hmix ha hXm hid hX hmean hΓ) fun v => ?_
  rw [(measurePreserving_inner_multivariateGaussian
    (posSemidef_longRunCovariance h𝒜 hmix ha hXm hid hX hmean hΓ) v).map_eq, inner_zero_right]

/-- **Functional central limit theorem for strongly mixing random vectors with the covariance series.** The limit is
`t ↦ ∑ᵢ W i t • b i` for independent Brownian motions `W i`, and vectors `b i` with
`∑ᵢ ⟪b i, v⟫ ^ 2 = vᵀ (Γ 0 + ∑_{k ≥ 1} (Γ k + (Γ k)ᵀ)) v`, such as the columns of a square root of this matrix. -/
theorem tendstoInDistribution_brownianMotion_of_covarianceStationary
    {d : Type*} [Fintype d] {b : d → EuclideanSpace ℝ ι}
    (hb : ∀ v : EuclideanSpace ℝ ι, ∑ i, ⟪b i, v⟫_ℝ ^ 2 = v ⬝ᵥ longRunCovariance Γ *ᵥ v)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P] {W : d → ℝ≥0 → Ω' → ℝ}
    (hW : ∀ i, IsPreBrownianReal (W i) P) (hWi : iIndepFun (fun i ω' t => W i t ω') P)
    (hWm : ∀ i t, Measurable (W i t)) (hWc : ∀ i ω', Continuous fun t => W i t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
        (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => ∑ i, W i ⟨t, t.2.1⟩ ω' • b i, continuous_finsetSum _ fun i _ =>
        ((hWc i ω').comp (by fun_prop)).smul continuous_const⟩ : C(unitInterval, EuclideanSpace ℝ ι)))
      (fun _ => μ) P :=
  tendstoInDistribution_brownianMotion_of_strongMixing h𝒜 hmix ha hXm hid hX hmean
    (fun v => by rw [hb]; exact tendsto_integral_inner_sum_sq_div h𝒜 hmix ha hXm hid hX hmean hΓ v) hW hWi hWm hWc

end Series

end StrongMixing
