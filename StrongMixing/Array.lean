/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Covariance
import StrongMixing.Projective

/-!
# Rows of strongly mixing arrays

Let `X n t`, `0 ≤ t < K n`, be centered random vectors, not necessarily stationary, with strong mixing
coefficients at most `a n k` at distance `k`. This file assumes that the integrals over `(0, 2 a n k)` of the
squared quantile functions of `‖X n t‖` are at most `c n ^ 2 * g k`, where `∑ₖ g k < ∞` and `K n * c n ^ 2` is
bounded. This is the condition of Doukhan, Massart, and Rio (1994), uniformly in the array: for one stationary
sequence it says that `∑ₖ ∫₀^{2 a k} Q² < ∞`, where `Q` is the quantile function of `|X 0|`.

## Main definitions

* `IsStrongMixingRow`: the conditions on one row. `StrongMixing.ArrayFCLT` has the arrays.

## Main results

* `lintegral_condExp_mul_condExp_le`: a bound for products of conditional means of random vectors.
* `IsStrongMixingRow.isProjectiveRow`: these rows satisfy the projective condition.
* `IsStrongMixingRow.integral_abs_sum_sq_windowSum_sub_le`: the law of large numbers for the squares of the
  sums over windows of a fixed length, with an explicit bound.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit Set
open scoped InnerProductSpace ENNReal NNReal

namespace StrongMixing

section Products

variable {Ω : Type*} {m m' mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The strong mixing coefficient is never above `1 / 4`. -/
theorem alphaMixingLE_quarter (h1 : m ≤ mΩ) (h2 : m' ≤ mΩ) : AlphaMixingLE μ m m' (1 / 4) :=
  fun A B hA hB => by
    have e1 := measureReal_inter_add_sdiff (μ := μ) (s := A) (h2 B hB)
    have e2 := measureReal_inter_add_sdiff (μ := μ) (s := B) (h1 A hA)
    rw [inter_comm] at e2
    have e3 : μ.real (A ∩ B) + μ.real (A \ B) + μ.real (B \ A) ≤ 1 := by
      rw [e1, ← measureReal_union disjoint_sdiff_right ((h2 B hB).diff (h1 A hA))]
      exact measureReal_le_one
    have h3 := measureReal_nonneg (μ := μ) (s := A ∩ B)
    have h4 := measureReal_nonneg (μ := μ) (s := A \ B)
    have h5 := measureReal_nonneg (μ := μ) (s := B \ A)
    rw [← e1, ← e2]
    generalize μ.real (A ∩ B) = x at *
    generalize μ.real (A \ B) = y at *
    generalize μ.real (B \ A) = z at *
    have h6 := mul_nonneg h3 (sub_nonneg.2 e3)
    have h7 := mul_nonneg h4 h5
    rw [show x - (x + y) * (x + z) = x * (1 - (x + y + z)) - y * z by ring, abs_le]
    constructor
    · nlinarith [sq_nonneg (y - z), mul_self_nonneg (1 - (y + z)), mul_nonneg (add_nonneg h4 h5)
        (show 0 ≤ 1 - (y + z) by linarith)]
    · nlinarith [sq_nonneg (2 * x - 1), mul_nonneg h3 (add_nonneg h4 h5)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem two_mul_mul_le_sq_add_sq (x y : ℝ≥0∞) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  wlog h : x ≤ y generalizing x y
  · rw [add_comm, show 2 * x * y = 2 * y * x by ring]; exact this y x (le_of_not_ge h)
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  calc 2 * x * (x + d) ≤ 2 * x * (x + d) + d ^ 2 := le_self_add
    _ = _ := by ring

/-- **Products of conditional means of random vectors** given `m`, one of which depends little on `m`. -/
theorem lintegral_condExp_mul_condExp_le {a : ℝ} (h : AlphaMixingLE μ m m' a) (hm : m ≤ mΩ) (hm' : m' ≤ mΩ)
    {X Y : Ω → E} (hX : Integrable X μ) (hY : Integrable Y μ) (hYm : StronglyMeasurable[m'] Y)
    (hY0 : ∫ ω, Y ω ∂μ = 0) :
    ∫⁻ ω, ‖(μ[X | m]) ω‖ₑ * ‖(μ[Y | m]) ω‖ₑ ∂μ ≤ Module.finrank ℝ E *
      ((∫⁻ u in Ioo 0 (2 * a), normQuantile μ X u ^ 2) + ∫⁻ u in Ioo 0 (2 * a), normQuantile μ Y u ^ 2) := by
  let b := stdOrthonormalBasis ℝ E
  have hb : ∀ j x, ‖⟪b j, x⟫_ℝ‖ ≤ ‖x‖ := fun j x => by
    simpa [b.orthonormal.1 j] using norm_inner_le_norm (𝕜 := ℝ) (b j) x
  have hf : Measurable[m] fun ω => ‖(μ[X | m]) ω‖ₑ := stronglyMeasurable_condExp.eNorm
  have h1 : ∀ᵐ ω ∂μ, ‖(μ[X | m]) ω‖ₑ * ‖(μ[Y | m]) ω‖ₑ ≤
      ∑ j, ‖(μ[X | m]) ω‖ₑ * ‖(μ[fun ω => ⟪b j, Y ω⟫_ℝ | m]) ω‖ₑ := by
    have h2 : ∀ j, ∀ᵐ ω ∂μ, (μ[fun ω => ⟪b j, Y ω⟫_ℝ | m]) ω = ⟪b j, (μ[Y | m]) ω⟫_ℝ := fun j =>
      ((innerSL ℝ (b j)).comp_condExp_comm (m := m) hY).mono fun ω h => h.symm
    filter_upwards [ae_all_iff.2 h2] with ω hω
    rw [← Finset.mul_sum]
    refine mul_le_mul_right ?_ _
    simp only [hω]
    conv_lhs => rw [← b.sum_repr ((μ[Y | m]) ω)]
    refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [eNorm_smul, b.repr_apply_apply]
    have h3 : ‖b j‖ₑ = 1 := by rw [← ofReal_norm, b.orthonormal.1 j, ENNReal.ofReal_one]
    rw [h3, mul_one]
  refine (lintegral_mono_ae h1).trans ?_
  have hms : ∀ j, Measurable fun ω => ‖(μ[X | m]) ω‖ₑ * ‖(μ[fun ω => ⟪b j, Y ω⟫_ℝ | m]) ω‖ₑ := fun j =>
    (hf.mono hm le_rfl).mul (stronglyMeasurable_condExp.mono hm).eNorm
  rw [lintegral_finsetSum _ fun j _ => hms j]
  refine (Finset.sum_le_card_nsmul _ _ ((∫⁻ u in Ioo 0 (2 * a), normQuantile μ X u ^ 2) +
    ∫⁻ u in Ioo 0 (2 * a), normQuantile μ Y u ^ 2) fun j _ => ?_).trans
      (le_of_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  have hYj : StronglyMeasurable[m'] fun ω => ⟪b j, Y ω⟫_ℝ := stronglyMeasurable_const.inner hYm
  have h4 := (h.levelMixingLE hYj.measurable).lintegral_mul_condExp_sub_le hm
    (hYj.mono hm').measurable (hY.const_inner _) hf
  rw [integral_inner hY, hY0, inner_zero_right] at h4
  simp only [sub_zero] at h4
  refine h4.trans ?_
  have hq : Antitone (normQuantile μ fun ω => ⟪b j, Y ω⟫_ℝ) := tailQuantile_antitone _ _
  refine (mul_le_mul_right (lintegral_normQuantile_condExp_mul_le hm hX hq (2 * a)) 2).trans ?_
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun u => ?_
  have h5 : normQuantile μ (fun ω => ⟪b j, Y ω⟫_ℝ) u ≤ normQuantile μ Y u :=
    tailQuantile_mono_ae (.of_forall fun ω => eNorm_le_iff_norm_le.2 (hb j _)) u
  refine (mul_le_mul_right (mul_le_mul_right h5 _) 2).trans ?_
  rw [← mul_assoc]
  exact two_mul_mul_le_sq_add_sq _ _

end Products

theorem measurable_clip_windowSum {Ω : Type*} {m : MeasurableSpace Ω} {X : ℤ → Ω → ℝ} {t : ℤ} {M : ℕ}
    (h : ∀ i, t ≤ i → i < t + M → Measurable (X i)) (ε : ℝ) :
    Measurable fun ω => min (windowSum X t M ω ^ 2) (ε ^ 2) :=
  ((Finset.measurable_fun_sum _ fun i hi => h i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2).pow_const
    2).min measurable_const

/-! ### One row -/

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {𝒜 : ℤ → MeasurableSpace Ω} {a : ℕ → ℝ} {c : ℝ} {g : ℕ → ℝ} {X : ℤ → Ω → E}

/-- The conditions on one row that is defined for all times. -/
structure IsStrongMixingRow (μ : Measure Ω) (𝒜 : ℤ → MeasurableSpace Ω) (a : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ)
    (X : ℤ → Ω → E) : Prop where
  le : ∀ s, 𝒜 s ≤ mΩ
  mixing : ∀ (k : ℕ) t, AlphaMixingLE μ (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + k)) (a k)
  g_nonneg : ∀ k, 0 ≤ g k
  summable : Summable g
  memLp : ∀ t, MemLp (X t) 2 μ
  stronglyMeasurable : ∀ t, StronglyMeasurable[𝒜 t] (X t)
  mean : ∀ t, ∫ ω, X t ω ∂μ = 0
  quantile_le : ∀ t k, ∫⁻ u in Ioo 0 (2 * a k), normQuantile μ (X t) u ^ 2 ≤ ENNReal.ofReal (c ^ 2 * g k)

/-- The sums of the tails of `g`. -/
noncomputable def tailSum (g : ℕ → ℝ) (q : ℕ) : ℝ := ∑' i, g (q + i)

theorem tendsto_tailSum (g : ℕ → ℝ) : Tendsto (tailSum g) atTop (𝓝 0) := by
  have h := tendsto_sum_nat_add g
  refine h.congr fun q => tsum_congr fun i => by rw [add_comm]

theorem tailSum_nonneg (hg : ∀ k, 0 ≤ g k) (q : ℕ) : 0 ≤ tailSum g q := tsum_nonneg fun _ => hg _

/-! #### The law of large numbers for squares of sums over windows -/

theorem lintegral_tailQuantile_windowSum_sq_le {X : ℤ → Ω → ℝ} (hm : ∀ t, AEMeasurable (X t) μ) {s : ℝ}
    {B : ℝ≥0∞} (h : ∀ t, ∫⁻ u in Ioo 0 s, normQuantile μ (X t) u ^ 2 ≤ B) (t : ℤ) (M : ℕ) :
    ∫⁻ u in Ioo 0 s, tailQuantile μ (fun ω => ENNReal.ofReal (windowSum X t M ω ^ 2)) u ≤
      ENNReal.ofReal (M ^ 2) * B := by
  have hw : AEMeasurable (fun ω => windowSum X t M ω) μ := Finset.aemeasurable_fun_sum _ fun i _ => hm i
  refine lintegral_tailQuantile_le_of_forall (hw.pow_const 2).ennreal_ofReal fun ν _ h1 h2 => ?_
  have h3 : ∀ ω, ENNReal.ofReal (windowSum X t M ω ^ 2) ≤
      M * ∑ i ∈ Finset.Ico t (t + M), ‖X i ω‖ₑ ^ 2 := fun ω => by
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.Ico t (t + M)) (f := fun i => X i ω)
    rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at h4
    refine (ENNReal.ofReal_le_ofReal h4).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  have hm2 : ∀ i, AEMeasurable (fun ω => ‖X i ω‖ₑ ^ 2) μ := fun i => (hm i).eNorm.pow_const 2
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    lintegral_finsetSum' _ fun i _ => (hm2 i).mono_measure h1]
  have h5 : ∀ i, ∫⁻ ω, ‖X i ω‖ₑ ^ 2 ∂ν ≤ B := fun i => by
    refine (lintegral_le_tailQuantile h1 h2 (hm2 i)).trans (le_trans (le_of_eq ?_) (h i))
    refine lintegral_congr fun u => ?_
    have := tailQuantile_rpow (μ := μ) (fun ω => ‖X i ω‖ₑ) two_pos u
    simpa only [ENNReal.rpow_two] using this
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ B fun i _ => h5 i) _).trans (le_of_eq ?_)
  rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul, ← mul_assoc,
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, sq]

/-- A double sum of terms that depend on the distance. -/
theorem sum_sum_natAbs_le {G : ℕ → ℝ} (hG : ∀ k, 0 ≤ G k) (hs : Summable G) (J : Finset ℤ) :
    ∑ a ∈ J, ∑ b ∈ J, G (b - a).natAbs ≤ J.card * (2 * ∑' k, G k) := by
  classical
  refine (Finset.sum_le_card_nsmul _ _ (2 * ∑' k, G k) fun a _ => ?_).trans_eq (nsmul_eq_mul _ _)
  rw [← Finset.sum_filter_add_sum_filter_not J (a ≤ ·), two_mul]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_image (f := G) (g := fun b => (b - a).natAbs) fun b hb b' hb' h => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb hb'; dsimp only at h; omega]
    exact hs.sum_le_tsum _ fun i _ => hG i
  · rw [← Finset.sum_image (f := G) (g := fun b => (b - a).natAbs) fun b hb b' hb' h => by
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb hb'; dsimp only at h; omega]
    exact hs.sum_le_tsum _ fun i _ => hG i

/-- The bound for the covariances at the distance `j` of functions of sums over windows of `M` times. -/
noncomputable def windowCoeff (M : ℕ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < M then 4 * tailSum g 0 else g (j + 1 - M)

theorem windowCoeff_nonneg (M : ℕ) (hg : ∀ k, 0 ≤ g k) (j : ℕ) : 0 ≤ windowCoeff M g j := by
  rw [windowCoeff]; split_ifs
  · have := tailSum_nonneg hg 0; positivity
  · exact hg _

theorem summable_windowCoeff (M : ℕ) (hs : Summable g) : Summable (windowCoeff M g) := by
  refine (summable_nat_add_iff M).1 (((summable_nat_add_iff 1).2 hs).congr fun j => ?_)
  rw [windowCoeff, ite_eq_right (by omega), show j + M + 1 - M = j + 1 by omega]

namespace IsStrongMixingRow

theorem futureSigmaAlgebra_le (hX : IsStrongMixingRow μ 𝒜 a c g X) (t : ℤ) : futureSigmaAlgebra 𝒜 t ≤ mΩ :=
  iSup₂_le fun s _ => hX.le s

theorem integral_condExp_mul_condExp_le [FiniteDimensional ℝ E] (hX : IsStrongMixingRow μ 𝒜 a c g X)
    (q i : ℕ) (t : ℤ) :
    ∫ ω, ‖(μ[X t | pastSigmaAlgebra 𝒜 (t - q)]) ω‖ * ‖(μ[X (t + i) | pastSigmaAlgebra 𝒜 (t - q)]) ω‖ ∂μ ≤
      c ^ 2 * (2 * Module.finrank ℝ E * g (q + i)) := by
  have hm : pastSigmaAlgebra 𝒜 (t - q) ≤ mΩ := (pastFiltration 𝒜 hX.le).le _
  have h1 := lintegral_condExp_mul_condExp_le (hX.mixing (q + i) (t - q)) hm (hX.futureSigmaAlgebra_le _)
    ((hX.memLp t).integrable one_le_two) ((hX.memLp (t + i)).integrable one_le_two)
    ((hX.stronglyMeasurable (t + i)).mono (le_biSup 𝒜 (Set.mem_Ici.2 (by push_cast; omega))))
    (hX.mean _)
  have h2 := h1.trans (mul_le_mul_right (add_le_add (hX.quantile_le t (q + i))
    (hX.quantile_le (t + i) (q + i))) _)
  have h0 : 0 ≤ c ^ 2 * g (q + i) := mul_nonneg (sq_nonneg _) (hX.g_nonneg _)
  rw [← ENNReal.ofReal_add h0 h0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h2
  have h3 : AEStronglyMeasurable (fun ω => ‖(μ[X t | pastSigmaAlgebra 𝒜 (t - q)]) ω‖ *
      ‖(μ[X (t + i) | pastSigmaAlgebra 𝒜 (t - q)]) ω‖) μ :=
    integrable_condExp.aestronglyMeasurable.norm.mul integrable_condExp.aestronglyMeasurable.norm
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => by positivity) h3]
  refine ENNReal.toReal_le_of_le_ofReal (by have := hX.g_nonneg (q + i); positivity) ?_
  refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) (h2.trans (ENNReal.ofReal_le_ofReal (by
    apply le_of_eq; ring)))
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]

theorem isProjectiveRow [FiniteDimensional ℝ E] (hX : IsStrongMixingRow μ 𝒜 a c g X) :
    IsProjectiveRow μ (pastFiltration 𝒜 hX.le) c (fun q => 2 * Module.finrank ℝ E * tailSum g q) X where
  memLp := hX.memLp
  stronglyMeasurable t := (hX.stronglyMeasurable t).mono (le_biSup 𝒜 (Set.mem_Iic.2 le_rfl))
  sum_le q t v := by
    refine (Finset.sum_le_sum fun i _ => hX.integral_condExp_mul_condExp_le q i t).trans ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hs : Summable fun i => g (q + i) := by
      simpa only [add_comm] using (summable_nat_add_iff q).2 hX.summable
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (hs.sum_le_tsum _ fun i _ => hX.g_nonneg _) (by positivity)) (sq_nonneg _)

variable {X : ℤ → Ω → ℝ}

theorem abs_covariance_clip_le (hX : IsStrongMixingRow μ 𝒜 a c g X) (hc : 0 ≤ c) (M : ℕ) (ε : ℝ)
    {s t : ℤ} (hst : s ≤ t) :
    |∫ ω, min (windowSum X (s - M + 1) M ω ^ 2) (ε ^ 2) * min (windowSum X (t - M + 1) M ω ^ 2) (ε ^ 2) ∂μ -
      (∫ ω, min (windowSum X (s - M + 1) M ω ^ 2) (ε ^ 2) ∂μ) *
        ∫ ω, min (windowSum X (t - M + 1) M ω ^ 2) (ε ^ 2) ∂μ| ≤
      2 * ε ^ 2 * (M ^ 2 * (c ^ 2 * windowCoeff M g (t - s).natAbs)) := by
  set f : ℤ → Ω → ℝ := fun s ω => min (windowSum X (s - M + 1) M ω ^ 2) (ε ^ 2) with hf
  have hWm : ∀ s, MemLp (windowSum X (s - M + 1) M) 2 μ := fun s => memLp_windowSum hX.memLp _ _
  have hXm : ∀ t, Measurable (X t) := fun t => ((hX.stronglyMeasurable t).mono (hX.le t)).measurable
  have hf0 : ∀ s ω, 0 ≤ f s ω := fun s ω => le_min (sq_nonneg _) (sq_nonneg _)
  have hf1 : ∀ s ω, f s ω ≤ ε ^ 2 := fun s ω => min_le_right _ _
  have hf2 : ∀ s ω, f s ω ≤ windowSum X (s - M + 1) M ω ^ 2 := fun s ω => min_le_left _ _
  have hfm : ∀ s, Measurable (f s) := fun s =>
    ((Finset.measurable_fun_sum _ fun i _ => hXm i).pow_const 2).min measurable_const
  have hfi : ∀ s, Integrable (f s) μ := fun s => Integrable.of_bound (hfm s).aestronglyMeasurable (ε ^ 2)
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hf0 s ω)]; exact hf1 s ω)
  have hffi : Integrable (fun ω => f s ω * f t ω) μ :=
    Integrable.of_bound ((hfm s).mul (hfm t)).aestronglyMeasurable (ε ^ 2 * ε ^ 2) (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (mul_nonneg (hf0 _ _) (hf0 _ _))]
      exact mul_le_mul (hf1 _ _) (hf1 _ _) (hf0 _ _) (sq_nonneg _))
  change |∫ ω, f s ω * f t ω ∂μ - (∫ ω, f s ω ∂μ) * ∫ ω, f t ω ∂μ| ≤ _
  by_cases hj : (t - s).natAbs < M
  · -- close windows
    rw [windowCoeff, ite_eq_left hj]
    have hT := tailSum_nonneg hX.g_nonneg 0
    have h1 : ∫ ω, f t ω ∂μ ≤ M ^ 2 * (c ^ 2 * (4 * tailSum g 0)) := by
      have h2 := integral_norm_sq_le_of_l2Norm_le (hWm t) (hX.isProjectiveRow.l2Norm_windowSum_le hc
        (fun q => by have := tailSum_nonneg hX.g_nonneg q; positivity) _ M)
      simp only [Real.norm_eq_abs, sq_abs, Module.finrank_self, Nat.cast_one, mul_one] at h2
      refine (integral_mono (hfi t) (hWm t).integrable_sq (hf2 t)).trans (h2.trans ?_)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg _)]
      have h3 : (M : ℝ) ≤ M ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero M
      calc _ = M * (c ^ 2 * (4 * tailSum g 0)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by positivity)
    have h4 : ∫ ω, f s ω * f t ω ∂μ ≤ ε ^ 2 * ∫ ω, f t ω ∂μ := by
      rw [← integral_const_mul]
      exact integral_mono hffi ((hfi t).const_mul _) fun ω =>
        mul_le_mul_of_nonneg_right (hf1 _ _) (hf0 _ _)
    have h5 : ∫ ω, f s ω ∂μ ≤ ε ^ 2 := by
      simpa using integral_mono (hfi s) (integrable_const (ε ^ 2)) (hf1 s)
    have h6 : 0 ≤ ∫ ω, f s ω * f t ω ∂μ := integral_nonneg fun ω => mul_nonneg (hf0 _ _) (hf0 _ _)
    have h7 : 0 ≤ ∫ ω, f s ω ∂μ := integral_nonneg (hf0 s)
    have h8 : 0 ≤ ∫ ω, f t ω ∂μ := integral_nonneg (hf0 t)
    have h9 := mul_le_mul_of_nonneg_right h5 h8
    have h10 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    have h11 := mul_nonneg h7 h8
    rw [abs_le]
    constructor <;> nlinarith
  · rw [windowCoeff, ite_eq_right hj]
    set k := (t - s).natAbs + 1 - M with hk
    have hks : t - M + 1 = s + k := by omega
    -- the windows are at the distance `k`
    have hfs : Measurable[pastSigmaAlgebra 𝒜 s] (f s) :=
      measurable_clip_windowSum (m := pastSigmaAlgebra 𝒜 s) (fun i _ hi => (hX.stronglyMeasurable i).measurable.mono
        (le_biSup 𝒜 (Set.mem_Iic.2 (by omega))) le_rfl) ε
    have hft : Measurable[futureSigmaAlgebra 𝒜 (s + k)] (f t) :=
      measurable_clip_windowSum (m := futureSigmaAlgebra 𝒜 (s + k)) (fun i hi _ =>
        (hX.stronglyMeasurable i).measurable.mono (le_biSup 𝒜 (Set.mem_Ici.2 (by omega))) le_rfl) ε
    have h1 := (((hX.mixing k s).levelMixingLE hft).tailMixingLE hfs).ofReal_abs_covariance_le
      (hfm s) (hfm t) (hfi s) (hfi t) hffi
    have h0 : 0 ≤ M ^ 2 * (c ^ 2 * g k) := by have := hX.g_nonneg k; positivity
    have h2 : ∀ u, normQuantile μ (f s) u ≤ ENNReal.ofReal (ε ^ 2) := fun u =>
      tailQuantile_le_of_ae_le (.of_forall fun ω => by
        rw [← ofReal_norm, Real.norm_of_nonneg (hf0 s ω)]; exact ENNReal.ofReal_le_ofReal (hf1 s ω)) u
    have h3 : ∀ u, normQuantile μ (f t) u ≤
        tailQuantile μ (fun ω => ENNReal.ofReal (windowSum X (t - M + 1) M ω ^ 2)) u := fun u =>
      tailQuantile_mono_ae (.of_forall fun ω => by
        rw [← ofReal_norm, Real.norm_of_nonneg (hf0 t ω)]; exact ENNReal.ofReal_le_ofReal (hf2 t ω)) u
    have h4 := lintegral_tailQuantile_windowSum_sq_le (fun t => (hXm t).aemeasurable)
      (fun t => hX.quantile_le t k) (t - M + 1) M
    rw [← ENNReal.ofReal_mul (sq_nonneg _)] at h4
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans ?_)
    calc _ ≤ 2 * ∫⁻ u in Ioo 0 (2 * a k), ENNReal.ofReal (ε ^ 2) *
          tailQuantile μ (fun ω => ENNReal.ofReal (windowSum X (t - M + 1) M ω ^ 2)) u := by
          gcongr with u
          · exact h2 u
          · exact h3 u
      _ ≤ 2 * (ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (M ^ 2 * (c ^ 2 * g k))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; gcongr
      _ = _ := by
          rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (sq_nonneg ε),
            ENNReal.ofReal_ofNat]

/-- **The law of large numbers for the squares of the sums over windows**, with an explicit bound. -/
theorem integral_abs_sum_sq_windowSum_sub_le (hX : IsStrongMixingRow μ 𝒜 a c g X) (hc : 0 ≤ c) (M : ℕ) {ε η : ℝ}
    (hε : 0 ≤ ε) (N : ℕ)
    (hη : ∑ s ∈ Finset.Ico (0 : ℤ) N, tailSecondMoment μ ε (windowSum X (s - M + 1) M) ≤ η) :
    ∫ ω, |∑ s ∈ Finset.Ico (0 : ℤ) N, (windowSum X (s - M + 1) M ω ^ 2 -
      ∫ ω, windowSum X (s - M + 1) M ω ^ 2 ∂μ)| ∂μ ≤
        ε * (2 * M * (c * √N) * √(∑' k, windowCoeff M g k)) + 2 * η := by
  set f : ℤ → Ω → ℝ := fun s ω => min (windowSum X (s - M + 1) M ω ^ 2) (ε ^ 2) with hf
  set J := Finset.Ico (0 : ℤ) N
  have hWm : ∀ s, MemLp (windowSum X (s - M + 1) M) 2 μ := fun s => memLp_windowSum hX.memLp _ _
  have hXm : ∀ t, Measurable (X t) := fun t => ((hX.stronglyMeasurable t).mono (hX.le t)).measurable
  have hf0 : ∀ s ω, 0 ≤ f s ω := fun s ω => le_min (sq_nonneg _) (sq_nonneg _)
  have hf1 : ∀ s ω, f s ω ≤ ε ^ 2 := fun s ω => min_le_right _ _
  have hf2 : ∀ s ω, f s ω ≤ windowSum X (s - M + 1) M ω ^ 2 := fun s ω => min_le_left _ _
  have hwm : ∀ s, Measurable (windowSum X (s - M + 1) M) := fun s =>
    Finset.measurable_fun_sum _ fun i _ => hXm i
  have hfm : ∀ s, Measurable (f s) := fun s => ((hwm s).pow_const 2).min measurable_const
  have hfL : ∀ s, MemLp (f s) 2 μ := fun s => MemLp.of_bound (hfm s).aestronglyMeasurable (ε ^ 2)
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hf0 s ω)]; exact hf1 s ω)
  have hfi : ∀ s, Integrable (f s) μ := fun s => (hfL s).integrable one_le_two
  have hwi : ∀ s, Integrable (fun ω => windowSum X (s - M + 1) M ω ^ 2) μ := fun s => (hWm s).integrable_sq
  set m : ℤ → ℝ := fun s => ∫ ω, f s ω ∂μ with hm
  -- the truncated part
  have hY : ∀ s, MemLp (fun ω => f s ω - m s) 2 μ := fun s => (hfL s).sub (memLp_const _)
  have hYs : MemLp (fun ω => ∑ s ∈ J, (f s ω - m s)) 2 μ := memLp_finsetSum _ fun s _ => hY s
  have hG0 := windowCoeff_nonneg M hX.g_nonneg
  have hGs := summable_windowCoeff M hX.summable
  have hcov : ∀ s t, ∫ ω, (f s ω - m s) * (f t ω - m t) ∂μ ≤
      2 * ε ^ 2 * (M ^ 2 * (c ^ 2 * windowCoeff M g (t - s).natAbs)) := fun s t => by
    have e : ∫ ω, (f s ω - m s) * (f t ω - m t) ∂μ = ∫ ω, f s ω * f t ω ∂μ - m s * m t :=
      covariance_eq_sub (hfL s) (hfL t)
    rw [e]
    refine (le_abs_self _).trans ?_
    rcases le_total s t with h | h
    · exact hX.abs_covariance_clip_le hc M ε h
    · have := hX.abs_covariance_clip_le hc M ε h
      rw [show (s - t).natAbs = (t - s).natAbs by omega] at this
      simpa only [mul_comm] using this
  have h1 : ∫ ω, (∑ s ∈ J, (f s ω - m s)) ^ 2 ∂μ ≤
      (ε * (2 * M * (c * √N) * √(∑' k, windowCoeff M g k))) ^ 2 := by
    have e : ∀ ω, (∑ s ∈ J, (f s ω - m s)) ^ 2 = ∑ s ∈ J, ∑ t ∈ J, (f s ω - m s) * (f t ω - m t) :=
      fun ω => by rw [sq, Finset.sum_mul_sum]
    have i1 : ∀ s t, Integrable (fun ω => (f s ω - m s) * (f t ω - m t)) μ := fun s t =>
      (hY s).integrable_mul (hY t)
    simp_rw [e]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => i1 s t]
    simp_rw [fun s => integral_finsetSum J fun t _ => i1 s t]
    refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hcov s t).trans ?_
    simp only [← Finset.mul_sum]
    have h2 := sum_sum_natAbs_le hG0 hGs J
    have h3 : (J.card : ℝ) = N := by simp [J]
    rw [h3] at h2
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (sq_nonneg c)) (sq_nonneg (M : ℝ))) (by positivity)).trans (le_of_eq ?_)
    have h4 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N)
    have h5 : √(∑' k, windowCoeff M g k) ^ 2 = ∑' k, windowCoeff M g k := Real.sq_sqrt (tsum_nonneg hG0)
    calc _ = ε ^ 2 * (4 * M ^ 2 * (c ^ 2 * N) * ∑' k, windowCoeff M g k) := by ring
      _ = ε ^ 2 * (4 * M ^ 2 * (c ^ 2 * √N ^ 2) * √(∑' k, windowCoeff M g k) ^ 2) := by rw [h4, h5]
      _ = _ := by ring
  have h2 : ∫ ω, |∑ s ∈ J, (f s ω - m s)| ∂μ ≤ ε * (2 * M * (c * √N) * √(∑' k, windowCoeff M g k)) := by
    have h3 := variance_nonneg (|fun ω => ∑ s ∈ J, (f s ω - m s)|) μ
    rw [variance_eq_sub hYs.abs] at h3
    simp only [Pi.pow_apply, Pi.abs_apply, sq_abs] at h3
    exact abs_le_of_sq_le_sq' (by linarith) (by positivity) |>.2
  -- the rest
  have h3 : ∀ s, ∫ ω, (windowSum X (s - M + 1) M ω ^ 2 - f s ω) ∂μ ≤
      tailSecondMoment μ ε (windowSum X (s - M + 1) M) := fun s => by
    rw [tailSecondMoment, ← integral_indicator (measurableSet_lt measurable_const (hwm s).norm)]
    refine integral_mono ((hwi s).sub (hfi s)) (((hWm s).norm.integrable_sq).indicator
      (measurableSet_lt measurable_const (hwm s).norm)) fun ω => ?_
    by_cases h : ε < ‖windowSum X (s - M + 1) M ω‖
    · rw [Set.indicator_of_mem (by exact h), Real.norm_eq_abs, sq_abs]
      linarith [hf0 s ω]
    · rw [Set.indicator_of_notMem (by exact h)]
      have h4 : windowSum X (s - M + 1) M ω ^ 2 ≤ ε ^ 2 := by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h) 2
      simp only [hf, min_eq_left h4, sub_self, le_refl]
  have i4 : ∀ s, Integrable (fun ω => windowSum X (s - M + 1) M ω ^ 2 - f s ω) μ := fun s => (hwi s).sub (hfi s)
  have h5 : ∀ ω, |∑ s ∈ J, (windowSum X (s - M + 1) M ω ^ 2 - ∫ ω, windowSum X (s - M + 1) M ω ^ 2 ∂μ)| ≤
      |∑ s ∈ J, (f s ω - m s)| + ∑ s ∈ J, ((windowSum X (s - M + 1) M ω ^ 2 - f s ω) +
        ∫ ω, (windowSum X (s - M + 1) M ω ^ 2 - f s ω) ∂μ) := fun ω => by
    have e : ∑ s ∈ J, (windowSum X (s - M + 1) M ω ^ 2 - ∫ ω, windowSum X (s - M + 1) M ω ^ 2 ∂μ) =
        ∑ s ∈ J, (f s ω - m s) + ∑ s ∈ J, ((windowSum X (s - M + 1) M ω ^ 2 - f s ω) -
          ∫ ω, (windowSum X (s - M + 1) M ω ^ 2 - f s ω) ∂μ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_sub (hwi s) (hfi s)]
      change _ = f s ω - ∫ ω, f s ω ∂μ + _
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun s _ => ?_)))
    have h6 : 0 ≤ windowSum X (s - M + 1) M ω ^ 2 - f s ω := sub_nonneg.2 (hf2 s ω)
    have h7 : 0 ≤ ∫ ω, (windowSum X (s - M + 1) M ω ^ 2 - f s ω) ∂μ :=
      integral_nonneg fun ω => sub_nonneg.2 (hf2 s ω)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have i5 : ∀ s, Integrable (fun ω => (windowSum X (s - M + 1) M ω ^ 2 - f s ω) +
      ∫ ω, (windowSum X (s - M + 1) M ω ^ 2 - f s ω) ∂μ) μ := fun s => (i4 s).add (integrable_const _)
  have i6 : Integrable (fun ω => |∑ s ∈ J, (f s ω - m s)|) μ := (hYs.integrable one_le_two).abs
  have i7 := integrable_finsetSum J fun s _ => i5 s
  refine (integral_mono (integrable_finsetSum _ fun s _ => (hwi s).sub (integrable_const _)).abs
    (i6.add i7) h5).trans ?_
  have e8 := integral_add i6 i7
  refine e8.le.trans (add_le_add h2 ?_)
  rw [integral_finsetSum _ fun s _ => i5 s]
  calc _ = ∑ s ∈ J, 2 * ∫ ω, (windowSum X (s - M + 1) M ω ^ 2 - f s ω) ∂μ := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [integral_add (i4 s) (integrable_const _)]
        simp only [integral_const, probReal_univ, one_smul]
        ring
    _ ≤ 2 * η := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun s _ => h3 s).trans hη) zero_le_two

end IsStrongMixingRow

end Row

end StrongMixing
