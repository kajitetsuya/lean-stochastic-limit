/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Vector

/-!
# Central limit theorems for strongly mixing sequences indexed by the natural numbers

The sequences here start at time zero, as Markov chains do. The past `𝒢 t` and the future `ℱ t` are two families of
σ-algebras, and the coefficients of `𝒢 t` and `ℱ (t + k)` are at most `a k`.

* `tendstoInDistribution_sum_range_of_strongMixing`: the central limit theorem of Doukhan, Massart, and Rio (1994).
* `tendstoInDistribution_sum_range_multivariateGaussian`: the version for random vectors, with the covariance series.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped InnerProductSpace ENNReal NNReal Matrix

namespace StrongMixing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 ℱ : ℕ → MeasurableSpace Ω} {a : ℕ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The σ-algebra of the null and the full event is independent of everything. -/
theorem alphaMixingLE_bot_left [IsZeroOrProbabilityMeasure μ] {m : MeasurableSpace Ω} {a : ℝ} (ha : 0 ≤ a) :
    AlphaMixingLE μ ⊥ m a := fun A B hA _ => by
  rcases MeasurableSpace.measurableSet_bot_iff.1 hA with rfl | rfl
  · simpa using ha
  · rcases eq_zero_or_isProbabilityMeasure μ with rfl | _
    · simpa using ha
    · simpa using ha

/-- The σ-algebras of the variables, extended by the trivial σ-algebra to negative times. -/
@[instance_reducible]
def sequenceSigmaAlgebra {E : Type*} [MeasurableSpace E] (X : ℕ → Ω → E) (t : ℤ) : MeasurableSpace Ω :=
  if 0 ≤ t then MeasurableSpace.comap (X t.toNat) inferInstance else ⊥

omit [IsProbabilityMeasure μ] in
theorem alphaMixingLE_sequenceSigmaAlgebra [IsZeroOrProbabilityMeasure μ] {E : Type*} [MeasurableSpace E] {X : ℕ → Ω → E}
    (h𝒢 : Monotone 𝒢) (hℱ : Antitone ℱ) (hXp : ∀ t, Measurable[𝒢 t] (X t)) (hXf : ∀ t, Measurable[ℱ t] (X t))
    (hmix : ∀ t k, AlphaMixingLE μ (𝒢 t) (ℱ (t + k)) (a k)) (k : ℕ) (t : ℤ) :
    AlphaMixingLE μ (pastSigmaAlgebra (sequenceSigmaAlgebra X) t) (futureSigmaAlgebra (sequenceSigmaAlgebra X) (t + k)) (a k) := by
  rcases lt_or_ge t 0 with ht | ht
  · refine (alphaMixingLE_bot_left (μ := μ) (hmix 0 k).nonneg).mono (iSup₂_le fun s hs => ?_) le_rfl le_rfl
    rw [sequenceSigmaAlgebra, ite_eq_right (not_le.2 (lt_of_le_of_lt hs ht))]
  · refine (hmix t.toNat k).mono (iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_) le_rfl
    · have hs' : s ≤ t := hs
      unfold sequenceSigmaAlgebra
      split_ifs with h
      · exact (hXp s.toNat).comap_le.trans (h𝒢 (by omega))
      · exact bot_le
    · have hs' : t + k ≤ s := hs
      rw [sequenceSigmaAlgebra, ite_eq_left (by omega)]
      exact (hXf s.toNat).comap_le.trans (hℱ (by omega))

section Real

variable {X : ℕ → Ω → ℝ}

/-- **Central limit theorem for strongly mixing sequences indexed by the natural numbers.** If `E S_n ^ 2 / n → σ²`,
then `S_n / √n` converges in distribution to `N(0, σ²)`. -/
theorem tendstoInDistribution_sum_range_of_strongMixing (h𝒢 : Monotone 𝒢) (h𝒢m : ∀ t, 𝒢 t ≤ mΩ) (hℱ : Antitone ℱ)
    (hXp : ∀ t, Measurable[𝒢 t] (X t)) (hXf : ∀ t, Measurable[ℱ t] (X t))
    (hmix : ∀ t k, AlphaMixingLE μ (𝒢 t) (ℱ (t + k)) (a k)) (ha : mixingIntegral μ a (X 0) ≠ ∞)
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
    {σ2 : ℝ≥0} (hσ : Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.range n, X t ω) ^ 2 ∂μ) / n) atTop
      (𝓝 (σ2 : ℝ))) :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, X t ω) atTop id
      (fun _ => μ) (gaussianReal 0 σ2) := by
  set Y : ℤ → Ω → ℝ := fun t => X t.natAbs with hY
  have hle : ∀ s, sequenceSigmaAlgebra X s ≤ mΩ := fun s => by
    unfold sequenceSigmaAlgebra
    split_ifs with h
    · exact (hXp s.toNat).comap_le.trans (h𝒢m _)
    · exact bot_le
  have hYm : ∀ t, 0 ≤ t → StronglyMeasurable[sequenceSigmaAlgebra X t] (Y t) := fun t ht => by
    rw [sequenceSigmaAlgebra, ite_eq_left ht]
    have h1 : t.toNat = t.natAbs := by omega
    rw [h1]
    exact (comap_measurable (X t.natAbs)).stronglyMeasurable
  have e : ∀ (n : ℕ) ω, ∑ t ∈ Finset.Ico 0 (n : ℤ), normalizedRow Y n t ω =
      (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, X t ω := fun n ω => by
    rw [sum_Ico_zero_intCast (fun t => normalizedRow Y n t ω), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [normalizedRow, hY]
  have h := (isStrongMixingArray_normalizedRow (X := Y) hle (alphaMixingLE_sequenceSigmaAlgebra h𝒢 hℱ hXp hXf hmix) ha hYm
    (fun t => hid _) hX hmean).tendstoInDistribution_sum (k := fun n => n) (fun _ => le_rfl) (v := σ2) ?_
  · simpa only [e] using h
  · refine hσ.congr fun n => ?_
    simp only [e, mul_pow, integral_const_mul]
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), div_eq_inv_mul]

/-- The covariances of a strongly mixing sequence are absolutely summable. -/
theorem summable_abs_integral_mul (h𝒢m : ∀ t, 𝒢 t ≤ mΩ)
    (hXp : ∀ t, Measurable[𝒢 t] (X t)) (hXf : ∀ t, Measurable[ℱ t] (X t))
    (hmix : ∀ t k, AlphaMixingLE μ (𝒢 t) (ℱ (t + k)) (a k)) (ha : mixingIntegral μ a (X 0) ≠ ∞)
    (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    Summable fun k : ℕ => |∫ ω, X 0 ω * X k ω ∂μ| := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  have hXm : ∀ t, Measurable (X t) := fun t => (hXp t).mono (h𝒢m t) le_rfl
  have h1 : ∑' k : ℕ, ENNReal.ofReal |∫ ω, X 0 ω * X k ω ∂μ| ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (g := fun k =>
      2 * ∫⁻ u in Set.Ioo 0 (2 * a k), normQuantile μ (X 0) u ^ 2) fun k => ?_)
    · rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_ne_top (by simp) ha
    · have h2 := (((hmix 0 k).levelMixingLE (show Measurable[ℱ (0 + k)] (X k) from (Nat.zero_add k).symm ▸ hXf k)).tailMixingLE (hXp 0)).ofReal_abs_covariance_le
        (hXm 0) (hXm k) ((hm 0).integrable one_le_two) ((hm k).integrable one_le_two) ((hm 0).integrable_mul (hm k))
      rw [hmean, zero_mul, sub_zero] at h2
      simpa only [normQuantile_eq_of_identDistrib (hid k), ← sq] using h2
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h1

end Real

section Vector

variable {ι : Type*} [Fintype ι] {X : ℕ → Ω → EuclideanSpace ℝ ι} {Γ : ℕ → Matrix ι ι ℝ}
  (h𝒢 : Monotone 𝒢) (h𝒢m : ∀ t, 𝒢 t ≤ mΩ) (hℱ : Antitone ℱ)
  (hXp : ∀ t, Measurable[𝒢 t] (X t)) (hXf : ∀ t, Measurable[ℱ t] (X t))
  (hmix : ∀ t k, AlphaMixingLE μ (𝒢 t) (ℱ (t + k)) (a k)) (ha : mixingIntegral μ a (X 0) ≠ ∞)
  (hid : ∀ t, IdentDistrib (X t) (X 0) μ μ) (hX : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0)
  (hΓ : ∀ s k i j, ∫ ω, X s ω i * X (s + k) ω j ∂μ = Γ k i j)

omit [IsProbabilityMeasure μ] in
theorem integral_inner_mul_inner_nat (hm : ∀ t, MemLp (X t) 2 μ)
    (hΓ : ∀ s k i j, ∫ ω, X s ω i * X (s + k) ω j ∂μ = Γ k i j) (v : EuclideanSpace ℝ ι) (s k : ℕ) :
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

include h𝒢m hXp hXf hmix ha hid hX hmean hΓ

theorem summable_dotProduct_mulVec_nat (v : EuclideanSpace ℝ ι) : Summable fun k => v ⬝ᵥ Γ k *ᵥ v := by
  have h := summable_abs_integral_mul (𝒢 := 𝒢) (ℱ := ℱ) (X := fun t ω => ⟪v, X t ω⟫_ℝ) h𝒢m
    (fun t => (continuous_const.inner continuous_id).measurable.comp (hXp t)) (fun t => (continuous_const.inner continuous_id).measurable.comp (hXf t)) hmix
    (mixingIntegral_inner_ne_top (X := fun t : ℤ => X t.natAbs) ha v)
    (fun t => (hid t).comp (u := fun x => ⟪v, x⟫_ℝ) (by fun_prop)) (hX.const_inner v)
    (by rw [integral_inner (hX.integrable one_le_two), hmean, inner_zero_right])
  refine h.of_abs.congr fun k => ?_
  simpa using integral_inner_mul_inner_nat (fun t => (hid t).memLp_iff.2 hX) hΓ v 0 k

theorem summable_covariance_add_transpose_nat (i j : ι) : Summable fun k => Γ (k + 1) i j + Γ (k + 1) j i := by
  classical
  have h := summable_dotProduct_mulVec_nat h𝒢m hXp hXf hmix ha hid hX hmean hΓ
  have h1 := ((h (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)).sub (h (EuclideanSpace.single i 1))).sub
    (h (EuclideanSpace.single j 1))
  refine ((summable_nat_add_iff 1).2 h1).congr fun k => ?_
  simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
  ring

theorem tendsto_integral_inner_sum_range_sq_div (v : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.range n, ⟪v, X t ω⟫_ℝ) ^ 2 ∂μ) / n) atTop
      (𝓝 (v ⬝ᵥ longRunCovariance Γ *ᵥ v)) := by
  have hm : ∀ t, MemLp (X t) 2 μ := fun t => (hid t).memLp_iff.2 hX
  rw [dotProduct_longRunCovariance (summable_covariance_add_transpose_nat h𝒢m hXp hXf hmix ha hid hX hmean hΓ)]
  exact tendsto_integral_sum_range_sq_div (γ := fun k => v ⬝ᵥ Γ k *ᵥ v) (fun t => (hm t).const_inner v)
    (integral_inner_mul_inner_nat hm hΓ v) (summable_dotProduct_mulVec_nat h𝒢m hXp hXf hmix ha hid hX hmean hΓ v)

theorem posSemidef_longRunCovariance_nat : (longRunCovariance Γ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, longRunCovariance, Matrix.of_apply, star_trivial]
    rw [← hΓ 0 0 i j, ← hΓ 0 0 j i]
    congr 1
    · exact integral_congr_ae (.of_forall fun ω => mul_comm _ _)
    · exact tsum_congr fun k => add_comm _ _
  · exact ge_of_tendsto' (tendsto_integral_inner_sum_range_sq_div h𝒢m hXp hXf hmix ha hid hX hmean hΓ
      (WithLp.toLp 2 v)) fun n => div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg n)

include h𝒢 hℱ

/-- **Central limit theorem for strongly mixing random vectors indexed by the natural numbers.** The vectors have the
same distribution and stationary covariances `Γ k`. The limit of `S_n / √n` is normal with covariance matrix
`Γ 0 + ∑_{k ≥ 1} (Γ k + (Γ k)ᵀ)`. -/
theorem tendstoInDistribution_sum_range_multivariateGaussian [DecidableEq ι] :
    TendstoInDistribution (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, X t ω) atTop id
      (fun _ => μ) (multivariateGaussian 0 (longRunCovariance Γ)) := by
  have hpsd := posSemidef_longRunCovariance_nat h𝒢m hXp hXf hmix ha hid hX hmean hΓ
  have hXm : ∀ t, Measurable (X t) := fun t => (hXp t).mono (h𝒢m t) le_rfl
  refine MeasureTheory.TendstoInDistribution.of_inner measurable_id.aemeasurable
    (fun n => ((Finset.measurable_fun_sum (Finset.range n) fun t _ => hXm t).const_smul (√(n : ℝ))⁻¹).aemeasurable) fun v => ?_
  have hq := tendsto_integral_inner_sum_range_sq_div h𝒢m hXp hXf hmix ha hid hX hmean hΓ v
  set q := v ⬝ᵥ longRunCovariance Γ *ᵥ v with hqdef
  have hq0 : 0 ≤ q := ge_of_tendsto' hq fun n =>
    div_nonneg (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg n)
  have h := tendstoInDistribution_sum_range_of_strongMixing (X := fun t ω => ⟪v, X t ω⟫_ℝ) (σ2 := q.toNNReal)
    h𝒢 h𝒢m hℱ (fun t => (continuous_const.inner continuous_id).measurable.comp (hXp t)) (fun t => (continuous_const.inner continuous_id).measurable.comp (hXf t))
    hmix (mixingIntegral_inner_ne_top (X := fun t : ℤ => X t.natAbs) ha v)
    (fun t => (hid t).comp (u := fun x => ⟪v, x⟫_ℝ) (by fun_prop)) (hX.const_inner v)
    (by rw [integral_inner (hX.integrable one_le_two), hmean, inner_zero_right])
    (by simpa only [Real.coe_toNNReal _ hq0] using hq)
  have e : ∀ (n : ℕ) ω, ⟪(√(n : ℝ))⁻¹ • ∑ t ∈ Finset.range n, X t ω, v⟫_ℝ =
      (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.range n, ⟪v, X t ω⟫_ℝ := fun n ω => by
    rw [real_inner_comm, real_inner_smul_right, inner_sum]
  have e2 : (multivariateGaussian 0 (longRunCovariance Γ)).map (fun x => ⟪id x, v⟫_ℝ) =
      gaussianReal 0 q.toNNReal := by
    have := (measurePreserving_inner_multivariateGaussian (μ := 0) hpsd v).map_eq
    rw [inner_zero_right] at this
    rw [← this]; congr 1; funext x; exact real_inner_comm _ _
  simp only [e]
  refine ⟨h.forall_aemeasurable, by fun_prop, ?_⟩
  convert h.tendsto using 2
  refine Subtype.ext ?_
  change (multivariateGaussian 0 (longRunCovariance Γ)).map _ = (gaussianReal 0 q.toNNReal).map id
  rw [e2, Measure.map_id]

end Vector

end StrongMixing
