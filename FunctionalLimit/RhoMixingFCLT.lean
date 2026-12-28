/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.RhoMixing

/-!
# Functional central limit theorem for ρ-mixing arrays

Let `X n t`, `0 ≤ t < K n`, be centered random vectors that satisfy the Lindeberg condition, and suppose
that the maximal correlation coefficients at the distances `2 ^ j` are at most `r j`, where `∑ⱼ r j < ∞`.
If the variances of the partial sums up to the clock converge to a continuous function, the partial sum
process converges to a Gaussian process with independent increments; for real arrays the limit is a
Brownian motion with a changed clock. No rate and no moment beyond the second are assumed, and the
arrays need not be stationary.

According to Merlevède, Peligrad, and Utev (2019), the central limit theorem for such arrays is due to Utev (1990), and
the functional form is their Theorem 4.1. They derive it from a martingale approximation, as this file does. The hypothesis here on the second moments is that they
are at most `c n ^ 2`, where `K n * c n ^ 2` is bounded.

## Main definitions

* `IsRhoMixingArray`: the conditions on the array.

## Main results

* `IsRhoMixingArray.isMaxwellWoodroofe`: the nonstationary Maxwell–Woodroofe condition.
* `IsRhoMixingArray.tendsto_integral_bartlett_sub`: the law of large numbers for the Bartlett form with a
  fixed number of lags. It needs only the Lindeberg condition.
* `IsMartingaleApproxArray.hasLongRunLimit_of_integral_sq`: the condition on the variance through the variances of
  the partial sums.
* `IsRhoMixingArray.tendstoInDistribution_timeChange`,
  `IsRhoMixingArray.tendstoInDistribution_interpolatedProcess`,
  `IsRhoMixingArray.tendstoInDistribution_interpolatedProcess_timeChange`: the functional central limit
  theorem.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

/-! ### Squares of sums over windows of a fixed length -/

section Row

/-- The mixing coefficients when the future starts `M - 1` times earlier. -/
noncomputable def shiftedCoeff (M : ℕ) (r : ℕ → ℝ) (j : ℕ) : ℝ :=
  if 1 ≤ j ∧ M ≤ 2 ^ (j - 1) then r (j - 1) else 1

theorem summable_shiftedCoeff (M : ℕ) {r : ℕ → ℝ} (hs : Summable r) : Summable (shiftedCoeff M r) := by
  refine (summable_nat_add_iff (M + 1)).1 (((summable_nat_add_iff M).2 hs).congr fun j => ?_)
  have h : 1 ≤ j + (M + 1) ∧ M ≤ 2 ^ (j + (M + 1) - 1) := by
    refine ⟨by omega, (Nat.lt_two_pow_self (n := M)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
  rw [shiftedCoeff, ite_eq_left h]
  congr 1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {𝒢 : ℤ → MeasurableSpace Ω} {r : ℕ → ℝ} {c : ℝ} {X : ℤ → Ω → ℝ}

/-- The square below a level, centered. -/
noncomputable def centeredTruncatedSq (μ : Measure Ω) (ε : ℝ) (f : Ω → ℝ) (ω : Ω) : ℝ :=
  (if ε < ‖f ω‖ then 0 else f ω ^ 2) - ∫ ω, (if ε < ‖f ω‖ then 0 else f ω ^ 2) ∂μ

namespace IsRhoMixingRow

theorem l2Norm_windowSum_le_mul (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (t : ℤ) (M : ℕ) :
    l2Norm μ (windowSum X t M) ≤ M * c := by
  refine (l2Norm_sum_le _ fun s _ => h.memLp s).trans
    ((Finset.sum_le_card_nsmul _ _ c fun s _ => h.l2Norm_le s).trans_eq ?_)
  simp

/-- The truncated squares of the sums over the windows of length `M` are again ρ-mixing. -/
theorem centeredTruncatedSq (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (M : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) : IsRhoMixingRow μ ℱ (fun t => 𝒢 (t - M + 1)) (shiftedCoeff M r) (ε * (M * c))
      fun a => centeredTruncatedSq μ ε (windowSum X (a - M + 1) M) := by
  have hφ : Measurable fun x : ℝ => if ε < ‖x‖ then 0 else x ^ 2 :=
    Measurable.ite (measurableSet_lt measurable_const measurable_norm) measurable_const
      (measurable_id.pow_const 2)
  have hw := memLp_windowSum h.memLp
  have hb : ∀ a, MemLp (fun ω => if ε < ‖windowSum X (a - M + 1) M ω‖ then 0 else
      windowSum X (a - M + 1) M ω ^ 2) 2 μ := fun a => by
    refine .of_bound (hφ.comp_aemeasurable (hw _ _).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      (ε ^ 2) (.of_forall fun ω => ?_)
    split_ifs with h1
    · simpa using sq_nonneg ε
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 h1) 2
  have hsm : ∀ {m : MeasurableSpace Ω} (a : ℤ), StronglyMeasurable[m] (windowSum X (a - M + 1) M) →
      StronglyMeasurable[m] (FunctionalLimit.centeredTruncatedSq μ ε (windowSum X (a - M + 1) M)) := fun a hm =>
    ((hφ.comp hm.measurable).stronglyMeasurable).sub stronglyMeasurable_const
  refine ⟨fun a b hab => h.antitone (by omega), fun j t => ?_, summable_shiftedCoeff M h.summable,
    fun a => (hb a).sub (memLp_const _), fun a => hsm a ?_, fun a => hsm a (h.windowSum_future _ _),
    fun a => ?_, fun a => ?_⟩
  · rw [shiftedCoeff]
    split_ifs with h1
    · obtain ⟨h1, h2⟩ := h1
      refine (h.mixing (j - 1) t).mono le_rfl (h.antitone ?_)
      have h3 : (2 : ℤ) ^ j = 2 ^ (j - 1) + 2 ^ (j - 1) := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, mul_two]
      have h4 : (M : ℤ) ≤ 2 ^ (j - 1) := by exact_mod_cast h2
      omega
    · exact RhoMixingLE.one _ _
  · exact (h.windowSum_past _ _).mono (ℱ.mono (by omega))
  · simp only [FunctionalLimit.centeredTruncatedSq]
    rw [integral_sub ((hb a).integrable one_le_two) (integrable_const _)]
    simp
  · have h1 : l2Norm μ (FunctionalLimit.centeredTruncatedSq μ ε (windowSum X (a - M + 1) M)) ≤
        l2Norm μ (fun ω => if ε < ‖windowSum X (a - M + 1) M ω‖ then 0 else windowSum X (a - M + 1) M ω ^ 2) := by
      have h3 := l2Norm_sub_condExp_le (bot_le : ⊥ ≤ mΩ) (hb a)
      simp only [condExp_bot] at h3
      exact h3
    refine h1.trans ((l2Norm_mono (hb a) ((hw (a - M + 1) M).const_smul ε) fun ω => ?_).trans
      ((l2Norm_const_smul (hw (a - M + 1) M) ε).trans_le ?_))
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hε]
      split_ifs with h2
      · rw [norm_zero]; positivity
      · rw [norm_pow, sq]; exact mul_le_mul_of_nonneg_right (not_lt.1 h2) (norm_nonneg _)
    · rw [abs_of_nonneg hε]; exact mul_le_mul_of_nonneg_left (h.l2Norm_windowSum_le_mul _ _) hε

/-- **The squares of the sums over windows of a fixed length** are close to their means in the
aggregate. -/
theorem integral_abs_sum_sq_windowSum_sub_le (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (M : ℕ)
    {ε η : ℝ} (hε : 0 ≤ ε) (N : ℕ)
    (hη : ∑ a ∈ Finset.Ico 0 (N : ℤ), tailSecondMoment μ ε (windowSum X (a - M + 1) M) ≤ η) :
    ∫ ω, |∑ a ∈ Finset.Ico 0 (N : ℤ), (windowSum X (a - M + 1) M ω ^ 2 -
      ∫ ω, windowSum X (a - M + 1) M ω ^ 2 ∂μ)| ∂μ ≤
        rhoMixingBlockConst (shiftedCoeff M r) * (ε * (M * c) * √N) + 2 * η := by
  have hw := memLp_windowSum h.memLp
  have hZ := h.centeredTruncatedSq M hε
  set u : ℤ → Ω → ℝ := fun a => windowSum X (a - M + 1) M with hu
  let R : ℤ → Ω → ℝ := fun a ω => if ε < ‖u a ω‖ then ‖u a ω‖ ^ 2 else 0
  have hR : ∀ a, Integrable (R a) μ ∧ tailSecondMoment μ ε (u a) = ∫ ω, R a ω ∂μ := fun a =>
    setIntegral_eq_integral_ite (hw _ _) ε
  have hR0 : ∀ a ω, 0 ≤ R a ω := fun a ω => by simp only [R]; split_ifs <;> positivity
  have hu2 : ∀ a, Integrable (fun ω => u a ω ^ 2) μ := fun a => (hw _ _).integrable_sq
  have e1 : ∀ a ω, (if ε < ‖u a ω‖ then 0 else u a ω ^ 2) = u a ω ^ 2 - R a ω := fun a ω => by
    simp only [R]; split_ifs <;> simp
  have e2 : ∀ ω, ∑ a ∈ Finset.Ico 0 (N : ℤ), (u a ω ^ 2 - ∫ ω, u a ω ^ 2 ∂μ) =
      windowSum (fun a => FunctionalLimit.centeredTruncatedSq μ ε (u a)) 0 N ω +
        ∑ a ∈ Finset.Ico 0 (N : ℤ), (R a ω - ∫ ω, R a ω ∂μ) := fun ω => by
    rw [windowSum, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [FunctionalLimit.centeredTruncatedSq, e1]
    rw [integral_sub (hu2 a) (hR a).1]; ring
  have m1 := memLp_windowSum hZ.memLp 0 N
  have i1 := m1.integrable one_le_two
  have i2 : ∀ a ∈ Finset.Ico 0 (N : ℤ), Integrable (fun ω => R a ω - ∫ ω, R a ω ∂μ) μ := fun a _ =>
    (hR a).1.sub (integrable_const _)
  have b1 := (integral_norm_le_sqrt m1).trans_eq (by rw [← l2Norm_sq m1, Real.sqrt_sq (l2Norm_nonneg _)])
  have b2 := (integral_norm_sum_le _ i2)
  have b3 : ∑ a ∈ Finset.Ico 0 (N : ℤ), ∫ ω, ‖R a ω - ∫ ω, R a ω ∂μ‖ ∂μ ≤ 2 * η := by
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left hη (by norm_num)))
    have h0 : 0 ≤ ∫ ω, R a ω ∂μ := integral_nonneg (hR0 a)
    calc _ ≤ ∫ ω, (R a ω + ∫ ω, R a ω ∂μ) ∂μ :=
          integral_mono (((hR a).1.sub (integrable_const _)).norm) ((hR a).1.add (integrable_const _))
            fun ω => (norm_sub_le _ _).trans_eq (by
              change ‖R a ω‖ + _ = _
              rw [Real.norm_of_nonneg (hR0 a ω), Real.norm_of_nonneg h0])
      _ = _ := by
          rw [integral_add (hR a).1 (integrable_const _), (hR a).2]; simp; ring
  change ∫ ω, |∑ a ∈ Finset.Ico 0 (N : ℤ), (u a ω ^ 2 - ∫ ω, u a ω ^ 2 ∂μ)| ∂μ ≤ _
  simp_rw [e2, ← Real.norm_eq_abs]
  refine (integral_norm_add_le i1 (integrable_finsetSum _ i2)).trans (add_le_add ?_ (b2.trans b3))
  exact b1.trans (hZ.l2Norm_windowSum_le 0 N)

end IsRhoMixingRow

end Row

private theorem mul_sqrt_eq {a b : ℝ} (ha : 0 ≤ a) : a * √b = √(a ^ 2 * b) := by
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]

section Component

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem l2Norm_inner_le (v : E) {f : Ω → E} (hf : MemLp f 2 μ) :
    l2Norm μ (fun ω => ⟪v, f ω⟫_ℝ) ≤ ‖v‖ * l2Norm μ f := by
  have hm : MemLp (fun ω => ‖v‖ • f ω) 2 μ := hf.const_smul ‖v‖
  have h := l2Norm_const_smul hf ‖v‖
  rw [abs_norm] at h
  rw [← h]
  refine l2Norm_mono (hf.const_inner v) hm fun ω => ?_
  rw [norm_smul, norm_norm]
  exact norm_inner_le_norm _ _

theorem tailSecondMoment_inner_le (v : E) {f : Ω → E} (hf : MemLp f 2 μ) (ε : ℝ) :
    tailSecondMoment μ ε (fun ω => ⟪v, f ω⟫_ℝ) ≤ ‖v‖ ^ 2 * tailSecondMoment μ (ε / (‖v‖ + 1)) f := by
  obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite hf (ε / (‖v‖ + 1))
  have hs : MemLp (fun ω => ⟪v, f ω⟫_ℝ) 2 μ := hf.const_inner v
  obtain ⟨i3, e3⟩ := setIntegral_eq_integral_ite hs ε
  rw [tailSecondMoment, tailSecondMoment, e1, e3, ← integral_const_mul]
  refine integral_mono i3 (i1.const_mul _) fun ω => ?_
  beta_reduce
  have h0 := norm_nonneg (f ω)
  have h1 : ‖⟪v, f ω⟫_ℝ‖ ≤ ‖v‖ * ‖f ω‖ := norm_inner_le_norm _ _
  split_ifs with h2 h3 h3
  · rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · exfalso
    rw [not_lt, le_div_iff₀ (by positivity)] at h3
    nlinarith [norm_nonneg v]
  · positivity
  · simp

end Component

/-! ### Arrays -/

section Array

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n)}
  {r : ℕ → ℝ} {K : ι → ℕ} {c : ι → ℝ} {S : ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : ∀ n, ℤ → Ω n → E}

/-- **Centered ρ-mixing arrays.** `X n t`, `0 ≤ t < K n`, is a function of the base variables `𝒜 n t`. The
maximal correlation of the base variables up to time `t` and from time `t + 2 ^ j` is at most `r j`, where
`∑ⱼ r j < ∞`. The `L²` norms are at most `c n`, where `K n * c n ^ 2 ≤ S` and `c n → 0`, and the variables
satisfy the Lindeberg condition. -/
structure IsRhoMixingArray (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n))
    (r : ℕ → ℝ) (K : ι → ℕ) (c : ι → ℝ) (S : ℝ) (X : ∀ n, ℤ → Ω n → E) : Prop where
  le : ∀ n s, 𝒜 n s ≤ mΩ n
  mixing : ∀ n (j : ℕ) t, RhoMixingLE (μ n) (pastSigmaAlgebra (𝒜 n) t) (futureSigmaAlgebra (𝒜 n) (t + 2 ^ j)) (r j)
  r_nonneg : ∀ j, 0 ≤ r j
  summable : Summable r
  c_nonneg : ∀ n, 0 ≤ c n
  tendsto_c : Tendsto c l (𝓝 0)
  mul_sq_le : ∀ n, K n * c n ^ 2 ≤ S
  memLp : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), MemLp (X n t) 2 (μ n)
  stronglyMeasurable : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), StronglyMeasurable[𝒜 n t] (X n t)
  mean : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), ∫ ω, X n t ω ∂μ n = 0
  l2Norm_le : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), l2Norm (μ n) (X n t) ≤ c n
  lindeberg : ∀ ε > 0, ∀ η > 0, ∀ᶠ n in l,
    ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (X n t) ≤ η

namespace IsRhoMixingArray

theorem isRhoMixingRow (hX : IsRhoMixingArray l μ 𝒜 r K c S X) (n : ι) {k : ℕ} (hk : k ≤ K n) :
    IsRhoMixingRow (μ n) (pastFiltration (𝒜 n) (hX.le n)) (futureSigmaAlgebra (𝒜 n)) r (c n)
      (zeroPaddedIntRow k (X n)) := by
  have hsub : ∀ {t : ℤ}, t ∈ Finset.Ico 0 (k : ℤ) → t ∈ Finset.Ico 0 (K n : ℤ) := fun ht => by
    simp only [Finset.mem_Ico] at ht ⊢; omega
  refine ⟨fun a b hab => biSup_mono fun s hs => le_trans hab hs, hX.mixing n, hX.summable, fun t => ?_,
    fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩ <;>
    by_cases h : t ∈ Finset.Ico 0 (k : ℤ)
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.memLp n t (hsub h)
  · rw [zeroPaddedIntRow_of_notMem h]; exact MemLp.zero'
  · rw [zeroPaddedIntRow_of_mem h]
    exact (hX.stronglyMeasurable n t (hsub h)).mono (le_biSup (𝒜 n) (Set.mem_Iic.2 le_rfl))
  · rw [zeroPaddedIntRow_of_notMem h]; exact stronglyMeasurable_const
  · rw [zeroPaddedIntRow_of_mem h]
    exact (hX.stronglyMeasurable n t (hsub h)).mono (le_biSup (𝒜 n) (Set.mem_Ici.2 le_rfl))
  · rw [zeroPaddedIntRow_of_notMem h]; exact stronglyMeasurable_const
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.mean n t (hsub h)
  · rw [zeroPaddedIntRow_of_notMem h]; simp
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.l2Norm_le n t (hsub h)
  · rw [zeroPaddedIntRow_of_notMem h, l2Norm_zero]; exact hX.c_nonneg n

theorem isLindeberg (hX : IsRhoMixingArray l μ 𝒜 r K c S X) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) :
    IsLindeberg l μ fun n => zeroPaddedIntRow (k n) (X n) where
  memLp n := (hX.isRhoMixingRow n (hk n)).memLp
  sum_le ε hε η hη := by
    classical
    filter_upwards [hX.lindeberg ε hε η hη] with n hn J
    refine le_trans ?_ hn
    have h0 : ∀ t ∉ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (k n) (X n) t) = 0 :=
      fun t ht => by rw [zeroPaddedIntRow_of_notMem ht]; simp [tailSecondMoment]
    calc _ ≤ ∑ t ∈ J ∪ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (k n) (X n) t) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
            tailSecondMoment_nonneg _ _ _
      _ = ∑ t ∈ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (k n) (X n) t) :=
          (Finset.sum_subset Finset.subset_union_right fun t _ ht => h0 t ht).symm
      _ = ∑ t ∈ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (X n t) :=
          Finset.sum_congr rfl fun t ht => by rw [zeroPaddedIntRow_of_mem ht]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => by
          have := hk n; simp only [Finset.mem_Ico] at ht ⊢; omega) fun _ _ _ => tailSecondMoment_nonneg _ _ _

/-- **ρ-mixing arrays satisfy the nonstationary Maxwell–Woodroofe condition.** -/
theorem isMaxwellWoodroofe (hX : IsRhoMixingArray l μ 𝒜 r K c S X) :
    IsMaxwellWoodroofe l μ (fun n => pastFiltration (𝒜 n) (hX.le n)) K c S
      (fun i => rhoMixingConst r * rhoMixingWeight r i) X := by
  have hr := hX.r_nonneg
  refine ⟨hX.c_nonneg, hX.tendsto_c, hX.mul_sq_le, fun i => mul_nonneg (Real.exp_pos _).le
    (zero_le_one.trans (one_le_rhoMixingWeight hr i)), ?_, hX.memLp, fun n t ht =>
    (hX.stronglyMeasurable n t ht).mono (le_biSup (𝒜 n) (Set.mem_Iic.2 le_rfl)), hX.l2Norm_le,
    fun n i t h0 ht => ?_, hX.lindeberg⟩
  · simpa only [mul_div_assoc] using (summable_rhoMixingWeight hr hX.summable).mul_left (rhoMixingConst r)
  · have h1 := (hX.isRhoMixingRow n le_rfl).l2Norm_condExp_windowSum_two_pow_le i t
    have e : windowSum (zeroPaddedIntRow (K n) (X n)) t (2 ^ i) =
        fun ω => ∑ s ∈ Finset.Ico t (t + 2 ^ i), X n s ω := by
      ext ω
      rw [windowSum]
      push_cast
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [zeroPaddedIntRow_of_mem]
      simp only [Finset.mem_Ico] at hs ⊢; omega
    rwa [e] at h1

/-! #### The law of large numbers for the Bartlett form -/

/-- The Lindeberg property of sums over windows of `M` times. -/
theorem _root_.FunctionalLimit.IsLindeberg.sum_windowSum {Y : ∀ n, ℤ → Ω n → E} (h : IsLindeberg l μ Y) (M : ℕ) :
    IsLindeberg l μ fun n a => windowSum (Y n) (a - M + 1) M := by
  have h1 := IsLindeberg.finsetSum (Finset.range M) (Z := fun i n t => Y n (t + (-M + 1 + i)))
    fun i _ => h.shift (-M + 1 + i)
  have e : (fun (n : ι) (a : ℤ) => windowSum (Y n) (a - M + 1) M) =
      fun n t ω => ∑ i ∈ Finset.range M, Y n (t + (-M + 1 + i)) ω := by
    funext n a ω
    rw [windowSum_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [show a - M + 1 + i = a + (-M + 1 + i) by ring]
  rwa [e]

/-- The Bartlett form is an average of the squares of the sums over windows. -/
theorem _root_.FunctionalLimit.weightedForm_bartlett_eq_sum_windowSum {Ω : Type*} {M : ℕ} (hM : 0 < M)
    (k : ℕ) (X : ℤ → Ω → ℝ) (ω : Ω) :
    weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t))
      (ContinuousLinearMap.mul ℝ ℝ) (fun t => X t ω) (fun t => X t ω) =
        (M : ℝ)⁻¹ * ∑ a ∈ Finset.Ico (0 : ℤ) ((k + M : ℕ) : ℤ),
          windowSum (zeroPaddedIntRow k X) (a - M + 1) M ω ^ 2 := by
  rw [weightedForm_bartlett_eq hM, smul_eq_mul]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ContinuousLinearMap.mul_apply', ← sq]
  congr 1
  change _ = ∑ s ∈ Finset.Ico (a - M + 1) (a - M + 1 + M), zeroPaddedIntRow k X s ω
  have h1 : (Finset.Ico 0 (k : ℤ)).filter (fun t => a ∈ Finset.Ico t (t + (M : ℤ))) =
      (Finset.Ico (a - M + 1) (a - M + 1 + M)).filter (· ∈ Finset.Ico 0 (k : ℤ)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h2
  · rw [zeroPaddedIntRow_of_mem h2]
  · rw [zeroPaddedIntRow_of_notMem h2]

/-- **The law of large numbers for the Bartlett form with a fixed number of lags** under ρ-mixing and the
Lindeberg condition. -/
theorem tendsto_integral_bartlett_sub {X : ∀ n, ℤ → Ω n → ℝ} (hX : IsRhoMixingArray l μ 𝒜 r K c S X)
    {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun n => ∫ ω, |weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) -
      ∫ ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) ∂μ n| ∂μ n) l (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact tendsto_of_isEmpty
  have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ K n₀ * c n₀ ^ 2).trans (hX.mul_sq_le n₀)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let u : ∀ n, ℤ → Ω n → ℝ := fun n a => windowSum (zeroPaddedIntRow (k n) (X n)) (a - M + 1) M
  have hL : IsLindeberg l μ u := (hX.isLindeberg hk).sum_windowSum M
  have hu2 : ∀ n a, Integrable (fun ω => u n a ω ^ 2) (μ n) := fun n a => (hL.memLp n a).integrable_sq
  -- the Bartlett form as an average over windows
  have e : ∀ n ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
      (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) =
        (M : ℝ)⁻¹ * ∑ a ∈ Finset.Ico (0 : ℤ) ((k n + M : ℕ) : ℤ), u n a ω ^ 2 := fun n ω =>
    weightedForm_bartlett_eq_sum_windowSum hM (k n) (X n) ω
  have e' : ∀ n ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) -
      ∫ ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) ∂μ n =
      (M : ℝ)⁻¹ * ∑ a ∈ Finset.Ico (0 : ℤ) ((k n + M : ℕ) : ℤ), (u n a ω ^ 2 - ∫ ω, u n a ω ^ 2 ∂μ n) := by
    intro n ω
    simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => hu2 n a, ← mul_sub, Finset.sum_sub_distrib]
  simp_rw [e', abs_mul, integral_const_mul]
  have hB : 0 ≤ rhoMixingBlockConst (shiftedCoeff M r) := rhoMixingBlockConst_nonneg fun j => by
    rw [shiftedCoeff]; split_ifs
    · exact hX.r_nonneg _
    · exact zero_le_one
  set A := rhoMixingBlockConst (shiftedCoeff M r) * (M * √(S + M)) with hA
  have hA0 : 0 ≤ A := by positivity
  rw [Metric.tendsto_nhds]
  intro θ hθ
  have hε : 0 < θ / (4 * (A + 1)) := by positivity
  filter_upwards [hL.sum_le _ hε (θ / 8) (by positivity), hX.tendsto_c.eventually (ge_mem_nhds zero_lt_one)]
    with n h1 h2
  have h3 := (hX.isRhoMixingRow n (hk n)).integral_abs_sum_sq_windowSum_sub_le M hε.le (k n + M) (h1 _)
  have h0 : 0 ≤ ∫ ω, |∑ a ∈ Finset.Ico (0 : ℤ) ((k n + M : ℕ) : ℤ),
      (u n a ω ^ 2 - ∫ ω, u n a ω ^ 2 ∂μ n)| ∂μ n := integral_nonneg fun _ => abs_nonneg _
  have hc := hX.c_nonneg n
  have h4 : c n * √((k n + M : ℕ) : ℝ) ≤ √(S + M) := by
    rw [mul_sqrt_eq hc]
    refine Real.sqrt_le_sqrt ?_
    have h5 : (k n : ℝ) ≤ K n := by exact_mod_cast hk n
    have h6 : c n ^ 2 ≤ 1 := pow_le_one₀ hc h2
    push_cast
    nlinarith [hX.mul_sq_le n, sq_nonneg (c n)]
  have h7 : rhoMixingBlockConst (shiftedCoeff M r) * (θ / (4 * (A + 1)) * (M * c n) * √((k n + M : ℕ) : ℝ)) ≤ θ / 4 := by
    calc _ = θ / (4 * (A + 1)) * (rhoMixingBlockConst (shiftedCoeff M r) * (M * (c n * √((k n + M : ℕ) : ℝ)))) := by
          ring
      _ ≤ θ / (4 * (A + 1)) * A := by rw [hA]; gcongr
      _ ≤ θ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have h8 : |(M : ℝ)⁻¹| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hM1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) h0)]
  refine (mul_le_of_le_one_left h0 h8).trans_lt (h3.trans_lt ?_)
  linarith

end IsRhoMixingArray

/-! ### The condition on the variance through the variances of the partial sums -/

/-- **The condition on the variance through the variances of the partial sums.** For a real array with
martingale approximations, a law of large numbers for the Bartlett forms with a fixed number of lags and
the convergence of the variances of the sums give the condition on the variance. -/
theorem IsMartingaleApproxArray.hasLongRunLimit_of_integral_sq {ℱ : ∀ n, Filtration ℤ (mΩ n)} {τ : ℝ}
    {C ρ : ℕ → ℝ} {X : ∀ n, ℤ → Ω n → ℝ} {D : ℕ → ∀ n, ℤ → Ω n → ℝ}
    (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n)
    (hlln : ∀ M : ℕ, 0 < M → Tendsto (fun n => ∫ ω, |weightedForm (Finset.Ico 0 (k n : ℤ))
        (fun t s => bartlett M (s - t)) (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω)
        (fun t => X n t ω) - ∫ ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) ∂μ n| ∂μ n) l (𝓝 0)) {v : ℝ}
    (hv : Tendsto (fun n => ∫ ω, (∑ t ∈ Finset.Ico 0 (k n : ℤ), X n t ω) ^ 2 ∂μ n) l (𝓝 v)) :
    HasLongRunLimit l μ (fun n => Finset.Ico 0 (k n : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ) fun _ _ => v := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact fun _ _ _ _ => .of_forall fun _ => .of_forall fun n => (hι.false n).elim
  have hS0 := hX.S_nonneg n₀
  have hτ := hX.τ_nonneg
  intro ε hε δ hδ
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, 0 < p ∧ ENNReal.ofReal p ≤ δ := by
    obtain ⟨p, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    exact ⟨p, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  obtain ⟨θ, hθ0, hθ⟩ : ∃ θ > 0, 4 * θ = p * ε := ⟨p * ε / 4, by positivity, by ring⟩
  obtain ⟨x₀, hx0, hx₀⟩ : ∃ x > 0, √x * (2 * (τ * √S) + √x) ≤ θ := by
    have hc : Continuous fun x : ℝ => √x * (2 * (τ * √S) + √x) := by fun_prop
    have h1 := (hc.tendsto 0).eventually (ge_mem_nhds (show _ < θ by simpa using hθ0))
    obtain ⟨x, hx1, hx2⟩ := (h1.filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨x, hx2, hx1⟩
  have hρ : ∀ᶠ q in atTop, ρ q * S ≤ x₀ / 2 := by
    have := hX.tendsto_ρ.mul_const S
    rw [zero_mul] at this
    exact this.eventually (ge_mem_nhds (half_pos hx0))
  obtain ⟨q, hq1, hq2⟩ := ((hX.eventually_integral_quadraticVariation_sub_le
    (ContinuousLinearMap.mul ℝ ℝ) hθ0).and hρ).exists
  have hC : ∀ᶠ n in l, C q * c n ^ 2 ≤ x₀ / 2 := by
    have := (hX.tendsto_c.pow 2).const_mul (C q)
    rw [zero_pow two_ne_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds (half_pos hx0))
  filter_upwards [hq1, eventually_gt_atTop 0] with M hM hMpos
  filter_upwards [hM, hC, (hlln M hMpos).eventually (ge_mem_nhds hθ0),
    hv.eventually (Metric.closedBall_mem_nhds v hθ0)] with n h1 h2 h3 h4
  have h1 := h1 (k n) (hk n)
  have hmX : ∀ t ∈ Finset.Ico 0 (k n : ℤ), MemLp (X n t) 2 (μ n) := fun t ht =>
    hX.memLp n t (by have := hk n; simp only [Finset.mem_Ico] at ht ⊢; omega)
  have hD : IsMartingaleDifference (μ n) (ℱ n) (Finset.Ico 0 (k n : ℤ)) 0 (D q n) :=
    (hX.isMartingaleDifference q n).subset fun t ht => by have := hk n; simp only [Finset.mem_Ico] at ht ⊢; omega
  set F : Ω n → ℝ := fun ω => weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
    (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) with hF
  set V : Ω n → ℝ := fun ω => ∑ t ∈ Finset.Ico 0 (k n : ℤ),
    ContinuousLinearMap.mul ℝ ℝ (D q n t ω) (D q n t ω) with hV
  have iF : Integrable F (μ n) := integrable_weightedForm _ _ hmX hmX
  have iV : Integrable V (μ n) := integrable_finsetSum _ fun t ht =>
    integrable_bilin _ (hD.memLp t ht) (hD.memLp t ht)
  have hkK : (0 : ℤ) + k n ≤ K n := by have := hk n; omega
  set s := windowSum (X n) 0 (k n)
  set d := windowSum (D q n) 0 (k n)
  have ms : MemLp s 2 (μ n) := hX.memLp_windowSum le_rfl hkK
  have md : MemLp d 2 (μ n) := memLp_finsetSum _ fun t ht => hD.memLp t (by simpa using ht)
  have mg := hX.memLp_windowSum_sub q le_rfl hkK
  set g := windowSum (fun t ω => X n t ω - D q n t ω) 0 (k n)
  have eg : ∀ ω, g ω = s ω - d ω := fun ω => Finset.sum_sub_distrib _ _
  have hkS : (k n : ℝ) * c n ^ 2 ≤ S := (mul_le_mul_of_nonneg_right (by exact_mod_cast hk n)
    (sq_nonneg _)).trans (hX.mul_sq_le n)
  have hc := hX.c_nonneg n
  have b1 : l2Norm (μ n) g ≤ √x₀ := by
    refine (hX.windowSum_sub_le q n 0 (k n) le_rfl hkK).trans ?_
    rw [mul_sqrt_eq hc]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [mul_le_mul_of_nonneg_left hkS (hX.ρ_nonneg q)]
  have b2 : l2Norm (μ n) s ≤ τ * √S := by
    refine (hX.windowSum_le n 0 (k n) le_rfl hkK).trans ?_
    have h5 : c n * √(k n) ≤ √S := by
      rw [mul_sqrt_eq hc]
      exact Real.sqrt_le_sqrt (by linarith)
    calc _ = τ * (c n * √(k n)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hτ
  have b3 : l2Norm (μ n) d ≤ l2Norm (μ n) s + l2Norm (μ n) g := by
    have e1 : d = fun ω => s ω + (-1 : ℝ) • g ω := by ext ω; rw [eg]; simp
    rw [e1]
    refine (l2Norm_add_le ms (mg.const_smul (-1 : ℝ))).trans (add_le_add le_rfl ?_)
    exact (l2Norm_const_smul mg (-1 : ℝ)).trans_le (by simp)
  have b4 : l2Norm (μ n) s ≤ l2Norm (μ n) d + l2Norm (μ n) g := by
    have e1 : s = fun ω => d ω + g ω := by ext ω; rw [eg]; ring
    conv_lhs => rw [e1]
    exact l2Norm_add_le md mg
  have b5 : |l2Norm (μ n) d ^ 2 - l2Norm (μ n) s ^ 2| ≤ θ := by
    have n1 := l2Norm_nonneg (μ := μ n) s
    have n2 := l2Norm_nonneg (μ := μ n) d
    have n3 := l2Norm_nonneg (μ := μ n) g
    have h5 : |l2Norm (μ n) d - l2Norm (μ n) s| ≤ √x₀ := abs_le.2 ⟨by linarith, by linarith⟩
    have h6 : |l2Norm (μ n) d + l2Norm (μ n) s| ≤ 2 * (τ * √S) + √x₀ := by
      rw [abs_of_nonneg (by positivity)]; linarith
    rw [show l2Norm (μ n) d ^ 2 - l2Norm (μ n) s ^ 2 = (l2Norm (μ n) d - l2Norm (μ n) s) *
      (l2Norm (μ n) d + l2Norm (μ n) s) by ring, abs_mul]
    exact (mul_le_mul h5 h6 (abs_nonneg _) (Real.sqrt_nonneg _)).trans hx₀
  have eV : ∫ ω, V ω ∂μ n = l2Norm (μ n) d ^ 2 := by
    have h5 := hD.integral_norm_sum_sq fun _ => 1
    simp only [one_smul, one_pow, one_mul] at h5
    rw [l2Norm_sq md]
    have e1 : ∀ ω, d ω = ∑ t ∈ Finset.Ico 0 (k n : ℤ), D q n t ω := fun ω => by simp [d, windowSum]
    simp_rw [e1]
    rw [h5, hV, integral_finsetSum _ fun t ht => integrable_bilin _ (hD.memLp t ht) (hD.memLp t ht)]
    refine Finset.sum_congr rfl fun t _ => integral_congr_ae (.of_forall fun ω => ?_)
    simp [sq]
  have es : ∫ ω, (∑ t ∈ Finset.Ico 0 (k n : ℤ), X n t ω) ^ 2 ∂μ n = l2Norm (μ n) s ^ 2 := by
    rw [l2Norm_sq ms]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp [s, windowSum]
  rw [es, Real.dist_eq] at h4
  have b6 : |∫ ω, F ω ∂μ n - ∫ ω, V ω ∂μ n| ≤ θ := by
    rw [abs_sub_comm, ← integral_sub iV iF]
    exact (abs_integral_le_integral_abs).trans h1
  have b7 : |∫ ω, F ω ∂μ n - v| ≤ 3 * θ := by
    rw [eV] at b6
    have := abs_le.1 b5; have := abs_le.1 b6; have := abs_le.1 h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have iFv : Integrable (fun ω => F ω - v) (μ n) := iF.sub (integrable_const _)
  have b8 : ∫ ω, ‖F ω - v‖ ∂μ n ≤ 4 * θ := by
    have i1 : Integrable (fun ω => |F ω - ∫ ω, F ω ∂μ n|) (μ n) := (iF.sub (integrable_const _)).abs
    calc _ ≤ ∫ ω, (|F ω - ∫ ω, F ω ∂μ n| + 3 * θ) ∂μ n :=
          integral_mono iFv.norm (i1.add (integrable_const _)) fun ω =>
            (abs_sub_le _ (∫ ω, F ω ∂μ n) _).trans (add_le_add le_rfl b7)
      _ ≤ _ := by
          rw [integral_add i1 (integrable_const _)]
          simp only [integral_const, probReal_univ, one_smul]
          linarith
  refine (meas_ge_le_ofReal_integral_div iFv hε).trans ((ENNReal.ofReal_le_ofReal ?_).trans hp)
  rw [div_le_iff₀ hε, ← hθ]
  exact b8

/-! ### The functional central limit theorem -/

namespace IsRhoMixingArray

/-- For real ρ-mixing arrays, the convergence of the variances of the partial sums gives the condition on
the variance. -/
theorem hasLongRunLimit {X : ∀ n, ℤ → Ω n → ℝ} (hX : IsRhoMixingArray l μ 𝒜 r K c S X) {k : ι → ℕ}
    (hk : ∀ n, k n ≤ K n) {v : ℝ}
    (hv : Tendsto (fun n => ∫ ω, (∑ t ∈ Finset.Ico 0 (k n : ℤ), X n t ω) ^ 2 ∂μ n) l (𝓝 v)) :
    HasLongRunLimit l μ (fun n => Finset.Ico 0 (k n : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ) fun _ _ => v :=
  hX.isMaxwellWoodroofe.isMartingaleApproxArray.hasLongRunLimit_of_integral_sq hk
    (fun _ hM => hX.tendsto_integral_bartlett_sub hk hM) hv

/-- The components of a ρ-mixing array of random vectors. -/
theorem innerLeft (hX : IsRhoMixingArray l μ 𝒜 r K c S X) (v : E) :
    IsRhoMixingArray l μ 𝒜 r K (fun n => ‖v‖ * c n) (‖v‖ ^ 2 * S) fun n t ω => ⟪v, X n t ω⟫_ℝ := by
  refine ⟨hX.le, hX.mixing, hX.r_nonneg, hX.summable, fun n => mul_nonneg (norm_nonneg v) (hX.c_nonneg n),
    ?_, fun n => ?_, fun n t ht => (hX.memLp n t ht).const_inner v,
    fun n t ht => stronglyMeasurable_const.inner (hX.stronglyMeasurable n t ht), fun n t ht => ?_,
    fun n t ht => ?_, fun ε hε η hη => ?_⟩
  · simpa using hX.tendsto_c.const_mul ‖v‖
  · rw [mul_pow]
    calc _ = ‖v‖ ^ 2 * (K n * c n ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hX.mul_sq_le n) (sq_nonneg _)
  · rw [integral_inner ((hX.memLp n t ht).integrable one_le_two), hX.mean n t ht, inner_zero_right]
  · exact (l2Norm_inner_le v (hX.memLp n t ht)).trans
      (mul_le_mul_of_nonneg_left (hX.l2Norm_le n t ht) (norm_nonneg v))
  · filter_upwards [hX.lindeberg (ε / (‖v‖ + 1)) (by positivity) (η / (‖v‖ ^ 2 + 1)) (by positivity)]
      with n hn
    refine (Finset.sum_le_sum fun t ht => tailSecondMoment_inner_le v (hX.memLp n t ht) ε).trans ?_
    rw [← Finset.mul_sum]
    rw [le_div_iff₀ (by positivity)] at hn
    have h3 : 0 ≤ ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) (ε / (‖v‖ + 1)) (X n t) :=
      Finset.sum_nonneg fun _ _ => tailSecondMoment_nonneg _ _ _
    nlinarith

/-- For random vectors, the convergence of the variances of the partial sums in the direction `v` gives
the condition on the variance in that direction. -/
theorem hasLongRunLimit_directionForm (hX : IsRhoMixingArray l μ 𝒜 r K c S X) {k : ι → ℕ}
    (hk : ∀ n, k n ≤ K n) {v : E} {q : ℝ}
    (hv : Tendsto (fun n => ∫ ω, ⟪v, ∑ t ∈ Finset.Ico 0 (k n : ℤ), X n t ω⟫_ℝ ^ 2 ∂μ n) l (𝓝 q)) :
    HasLongRunLimit l μ (fun n => Finset.Ico 0 (k n : ℤ)) X (directionForm v) fun _ _ => q :=
  (hX.innerLeft v).hasLongRunLimit hk (by simpa only [inner_sum] using hv)

variable [MeasurableSpace E] [BorelSpace E] [l.IsCountablyGenerated] {u : ι → C(unitInterval, ℝ)}

/-- **Functional central limit theorem for ρ-mixing arrays of random vectors**: if the variances of the
interpolated partial sums' endpoints `⟪v, ∑_{s < ⌊u n t⌋₊} X n s⟫` converge to `Q t v`, a continuous
function of `t`, the interpolated partial sum process converges in `C([0, 1], E)` to the Gaussian process
with independent increments and variance function `Q`. -/
theorem tendstoInDistribution_interpolatedProcess (hX : IsRhoMixingArray l μ 𝒜 r K c S X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {Q : unitInterval → E → ℝ} (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, Tendsto (fun n => ∫ ω, ⟪v, ∑ s ∈ Finset.Ico 0 (⌊u n t⌋₊ : ℤ), X n s ω⟫_ℝ ^ 2 ∂μ n) l
      (𝓝 (Q t v)))
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q) :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l id μ ν :=
  hX.isMaxwellWoodroofe.tendstoInDistribution_interpolatedProcess hu hu0 huK hQc (fun t v =>
    hX.hasLongRunLimit_directionForm (fun n => floor_clock_le (hu n) (huK n) t) (hQ t v)) hν

variable {X : ∀ n, ℤ → Ω n → ℝ} {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
  [IsProbabilityMeasure P] {η : unitInterval → ℝ≥0} {W : ℝ≥0 → Ω' → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **Functional central limit theorem for real ρ-mixing arrays.** Let `T n` be clocks that increase with
`t ∈ [0, 1]`. If the variances of `∑_{s < T n t} X n s` converge to `η t`, where `η` is continuous, then
every continuous process that is uniformly close in probability to these partial sums converges in
`C([0, 1])` to `W ∘ η`, where `W` is a Brownian motion. -/
theorem tendstoInDistribution_timeChange (hX : IsRhoMixingArray l μ 𝒜 r K c S X)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) (hTK : ∀ n t, T n t ≤ K n)
    (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, Tendsto (fun n => ∫ ω, (∑ s ∈ Finset.Ico 0 (T n t : ℤ), X n s ω) ^ 2 ∂μ n) l
      (𝓝 (η t : ℝ)))
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    {Z : ∀ n, Ω n → C(unitInterval, ℝ)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P :=
  hX.isMaxwellWoodroofe.isMartingaleApproxArray.tendstoInDistribution_timeChange hT hηc hηm (fun t => by
    simp only [filter_Ico_lt (hTK _ t)]
    exact hX.hasLongRunLimit (fun n => hTK n t) (hQ t)) hW hWm hWc hZm hZ

omit [FiniteDimensional ℝ E] in
/-- **Functional central limit theorem for interpolated partial sums of real ρ-mixing arrays.** -/
theorem tendstoInDistribution_interpolatedProcess_timeChange (hX : IsRhoMixingArray l μ 𝒜 r K c S X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, Tendsto (fun n => ∫ ω, (∑ s ∈ Finset.Ico 0 (⌊u n t⌋₊ : ℤ), X n s ω) ^ 2 ∂μ n) l
      (𝓝 (η t : ℝ)))
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P :=
  hX.isMaxwellWoodroofe.tendstoInDistribution_interpolatedProcess_timeChange hu hu0 huK hηc hηm
    (fun t => hX.hasLongRunLimit (fun n => floor_clock_le (hu n) (huK n) t) (hQ t)) hW hWm hWc

end IsRhoMixingArray

end Array

end FunctionalLimit
