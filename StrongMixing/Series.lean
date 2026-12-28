/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Array
import StrongMixing.Conditions

/-!
# Second moments of sums and convergence of series under mixing

The variables are square-integrable with mean zero, and need not be stationary. `mixingIntegral μ a (X k)`
takes the place of the variance of `X k`. The mixing condition is on the past and a single later variable.

## Main results

* `ofReal_integral_sum_sq_le_of_mixing`: the second moment of a sum (compare Rio 2017, Corollary 1.1, which has a
  smaller constant and needs only the dependence between pairs of variables; for that condition see
  `sum_sum_ofReal_abs_covariance_le` in `StrongMixing.Moments`).
* `lintegral_iSup_sum_sq_le_of_mixing`: the second moment of the maximum of the partial sums (Rio 2017,
  Theorem 3.1(b), with a larger constant).
* `exists_tendsto_sum_of_mixing`: the almost sure convergence of the series `∑ₖ X k`, if
  `∑ₖ mixingIntegral μ a (X k) < ∞` (Rio 2017, Corollary 3.1).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace StrongMixing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {a : ℕ → ℝ}

theorem ofReal_integral_mul_condExp_le (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i)) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (j i : ℕ) :
    ENNReal.ofReal (∫ ω, ‖X j ω‖ * ‖(μ[X (j + i) | 𝒢 j]) ω‖ ∂μ) ≤
      (∫⁻ u in Ioo 0 (2 * a i), normQuantile μ (X j) u ^ 2) +
        ∫⁻ u in Ioo 0 (2 * a i), normQuantile μ (X (j + i)) u ^ 2 := by
  have hi : Integrable (fun ω => ‖X j ω‖ * ‖(μ[X (j + i) | 𝒢 j]) ω‖) μ :=
    (hX j).norm.integrable_mul ((hX _).condExp one_le_two).norm
  have h1 := (hmix j i).lintegral_mul_condExp_sub_le (𝒢.le j) ((hXm _).mono (𝒢.le _)).measurable
    ((hX _).integrable one_le_two) (f := fun ω => ‖X j ω‖ₑ) (measurable_eNorm.comp (hXm j).measurable)
  simp only [hmean, sub_zero] at h1
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)]
  simp only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  refine h1.trans ?_
  rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono fun u => ?_
  rw [← mul_assoc]
  exact two_mul_mul_le_sq_add_sq _ _

theorem ofReal_integral_sq_le (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i)) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (k : ℕ) :
    ENNReal.ofReal (∫ ω, ‖X k ω‖ ^ 2 ∂μ) ≤ 2 * mixingIntegral μ a (X k) := by
  have h1 := ofReal_integral_mul_condExp_le hX hXm hmix hmean k 0
  rw [add_zero, condExp_of_stronglyMeasurable (𝒢.le k) (hXm k) ((hX k).integrable one_le_two), ← two_mul] at h1
  simp only [← sq] at h1
  exact h1.trans (mul_le_mul_right (le_tsum (fun i => ∫⁻ u in Ioo 0 (2 * a i), normQuantile μ (X k) u ^ 2) 0) 2)

/-- The sum of the dependence terms in the maximal inequality of Dedecker and Rio (2000). -/
theorem ofReal_projectiveSum_le (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i)) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (n : ℕ) :
    ENNReal.ofReal (projectiveSum μ 𝒢 X n) ≤ 2 * ∑ k ∈ Finset.range n, mixingIntegral μ a (X k) := by
  set T : ℕ → ℕ → ℝ≥0∞ := fun j i => ∫⁻ u in Ioo 0 (2 * a i), normQuantile μ (X j) u ^ 2 with hT
  have h0 : ∀ k j, 0 ≤ ∫ ω, ‖X j ω‖ * ‖(μ[X k | 𝒢 j]) ω‖ ∂μ := fun k j =>
    integral_nonneg fun _ => by positivity
  have h1 : ∀ k, ∀ j ∈ Finset.range k, ENNReal.ofReal (∫ ω, ‖X j ω‖ * ‖(μ[X k | 𝒢 j]) ω‖ ∂μ) ≤
      T j (k - j) + T k (k - j) := fun k j hj => by
    have h2 := ofReal_integral_mul_condExp_le hX hXm hmix hmean j (k - j)
    rwa [Nat.add_sub_cancel' (Finset.mem_range.1 hj).le] at h2
  rw [projectiveSum, ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun j _ => h0 k j]
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun j _ => h0 _ j]
  refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum (h1 k)).trans ?_
  simp_rw [Finset.sum_add_distrib]
  rw [two_mul]
  refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
  · -- exchange the order of the sums
    rw [Finset.sum_sigma' _ _ fun k j => T j (k - j)]
    calc _ ≤ ∑ p ∈ (Finset.range n) ×ˢ (Finset.range (n + 1)), T p.1 p.2 := by
          rw [← Finset.sum_image (f := fun p : ℕ × ℕ => T p.1 p.2)
            (g := fun p : (_ : ℕ) × ℕ => (p.2, p.1 - p.2))]
          · refine Finset.sum_le_sum_of_subset fun p hp => ?_
            simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hp ⊢
            obtain ⟨⟨k, j⟩, ⟨h2, h3⟩, rfl⟩ := hp
            simp only at h2 h3 ⊢
            omega
          · rintro ⟨k, j⟩ h2 ⟨k', j'⟩ h3 h4
            simp only [Finset.coe_sigma, mem_sigma_iff, Finset.coe_range, mem_Iio, Prod.mk.injEq] at h2 h3 h4
            obtain ⟨rfl, h5⟩ := h4
            have : k = k' := by omega
            rw [this]
      _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range (n + 1), T j i := Finset.sum_product _ _ _
      _ ≤ _ := Finset.sum_le_sum fun j _ => sum_le_tsum _
  · rw [← Finset.sum_image (f := T k) (g := fun j => k - j)]
    · exact sum_le_tsum _
    · intro i hi j hj h2
      simp only [Finset.coe_range, mem_Iio] at hi hj h2
      omega

/-- **The second moment of a sum under mixing.** -/
theorem ofReal_integral_sum_sq_le_of_mixing (hX : ∀ i, MemLp (X i) 2 μ)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (n : ℕ) :
    ENNReal.ofReal (∫ ω, (∑ i ∈ Finset.range n, X i ω) ^ 2 ∂μ) ≤
      6 * ∑ k ∈ Finset.range n, mixingIntegral μ a (X k) := by
  have h1 := integral_norm_sum_sq_le (𝒢 := 𝒢) hX hXm n
  simp only [Real.norm_eq_abs, sq_abs] at h1
  refine (ENNReal.ofReal_le_ofReal h1).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => sq_nonneg _,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have h2 : ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ ω, X i ω ^ 2 ∂μ) ≤
      2 * ∑ k ∈ Finset.range n, mixingIntegral μ a (X k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by
      simpa only [Real.norm_eq_abs, sq_abs] using ofReal_integral_sq_le hX hXm hmix hmean k
  refine (add_le_add h2 (mul_le_mul_right (ofReal_projectiveSum_le hX hXm hmix hmean n) 2)).trans
    (le_of_eq ?_)
  ring

/-- **Maximal inequality under mixing** (Rio 2017, Theorem 3.1(b), with a larger constant). -/
theorem lintegral_iSup_sum_sq_le_of_mixing (hX : ∀ i, MemLp (X i) 2 μ)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (n : ℕ) :
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ 2 ∂μ ≤
      64 * ∑ k ∈ Finset.range n, mixingIntegral μ a (X k) := by
  refine (lintegral_iSup_sum_sq_le (𝒢 := 𝒢) hX hXm n).trans (ENNReal.ofReal_add_le.trans ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun _ => by positivity]
  have h2 : ∑ i ∈ Finset.range n, ENNReal.ofReal (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ≤
      2 * ∑ k ∈ Finset.range n, mixingIntegral μ a (X k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => ofReal_integral_sq_le hX hXm hmix hmean k
  refine (add_le_add (mul_le_mul_right h2 8) (mul_le_mul_right
    (ofReal_projectiveSum_le hX hXm hmix hmean n) 24)).trans (le_of_eq ?_)
  ring

omit [IsProbabilityMeasure μ] in
/-- Almost sure convergence of a series from bounds for the second moments of the maxima of the blocks. -/
theorem exists_tendsto_sum_of_lintegral_iSup_le (hXm : ∀ i, Measurable (X i)) {b : ℕ → ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ m n, ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X (m + i) ω‖ₑ ^ 2 ∂μ ≤ b m) :
    ∀ᵐ ω ∂μ, ∃ s, Tendsto (fun n => ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 s) := by
  -- the oscillation after the time `m`
  set R : ℕ → ℕ → Ω → ℝ≥0∞ := fun m n ω => ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X (m + i) ω‖ₑ ^ 2 with hR
  have hRm : ∀ m n, Measurable (R m n) := fun m n => Measurable.iSup fun k => Measurable.iSup fun _ =>
    ((Finset.measurable_fun_sum _ fun i _ => hXm (m + i)).eNorm).pow_const 2
  have hle : ∀ m k n ω, k ≤ n → ‖∑ i ∈ Finset.range k, X (m + i) ω‖ₑ ^ 2 ≤ R m n ω := fun m k n ω hk =>
    le_iSup₂ (f := fun k (_ : k ≤ n) => ‖∑ i ∈ Finset.range k, X (m + i) ω‖ₑ ^ 2) k hk
  have hmono : ∀ m, Monotone (R m) := fun m n n' h ω => iSup₂_le fun k hk => hle m k n' ω (hk.trans h)
  have hR2 : ∀ m, ∫⁻ ω, ⨅ m, ⨆ n, R m n ω ∂μ ≤ b m := fun m => by
    refine (lintegral_mono fun ω => iInf_le (fun m => ⨆ n, R m n ω) m).trans ?_
    rw [lintegral_iSup (hRm m) (hmono m)]
    exact iSup_le (h m)
  have h0 : ∫⁻ ω, ⨅ m, ⨆ n, R m n ω ∂μ = 0 := le_antisymm (ge_of_tendsto' hb hR2) zero_le
  rw [lintegral_eq_zero_iff (Measurable.iInf fun m => Measurable.iSup fun n => hRm m n)] at h0
  filter_upwards [h0] with ω hω
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  have h1 : ⨅ m, ⨆ n, R m n ω < ENNReal.ofReal (ε ^ 2) := by
    rw [show ⨅ m, ⨆ n, R m n ω = 0 from hω]; exact ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨m, hm⟩ := iInf_lt_iff.1 h1
  refine ⟨m, fun n hn => ?_⟩
  have h2 : ‖∑ i ∈ Finset.range (n - m), X (m + i) ω‖ₑ ^ 2 < ENNReal.ofReal (ε ^ 2) :=
    lt_of_le_of_lt ((hle m (n - m) (n - m) ω le_rfl).trans (le_iSup (fun n => R m n ω) (n - m))) hm
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h2
  have h3 : ∑ i ∈ Finset.range n, X i ω - ∑ i ∈ Finset.range m, X i ω =
      ∑ i ∈ Finset.range (n - m), X (m + i) ω := by
    conv_lhs => rw [← Nat.add_sub_cancel' hn, Finset.sum_range_add]
    ring
  rw [dist_eq_norm, h3]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h2

/-- **Convergence of series under mixing** (Rio 2017, Corollary 3.1), after Kolmogorov. -/
theorem exists_tendsto_sum_of_mixing (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i)) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hs : ∑' k, mixingIntegral μ a (X k) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∃ s, Tendsto (fun n => ∑ i ∈ Finset.range n, X i ω) atTop (𝓝 s) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℝ≥0∞, ∀ k, mixingIntegral μ a (X k) = M k := ⟨_, fun _ => rfl⟩
  simp only [hM] at hs
  have hb : Tendsto (fun m => 64 * ∑' k, M (k + m)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := 64) (ENNReal.tendsto_sum_nat_add M hs) (.inr (by simp))
  refine exists_tendsto_sum_of_lintegral_iSup_le (fun i => ((hXm i).mono (𝒢.le i)).measurable) hb
    fun m n => ?_
  let 𝒢' : Filtration ℕ mΩ := ⟨fun i => 𝒢 (m + i), fun i j h => 𝒢.mono (by omega), fun i => 𝒢.le _⟩
  refine (lintegral_iSup_sum_sq_le_of_mixing (𝒢 := 𝒢') (X := fun i => X (m + i)) (a := a) (fun i => hX _)
    (fun i => hXm _) (fun j i => ?_) (fun i => hmean _) n).trans (mul_le_mul_right ?_ 64)
  · change LevelMixingLE μ (𝒢 (m + j)) (X (m + (j + i))) (a i)
    rw [← add_assoc]; exact hmix _ _
  · simp only [hM, add_comm m]
    exact sum_le_tsum (f := fun k => M (k + m)) _

end StrongMixing
