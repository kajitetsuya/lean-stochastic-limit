/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.ConditionalMaximal

/-!
# A maximal inequality in terms of conditional means

Let `Y 0, Y 1, …` be square-integrable and adapted to a filtration `𝒢`, with no other condition on the
dependence. The second moment of the maximum of the partial sums is bounded by the sum of
`E[|Y j| |E[Y k | 𝒢 j]|]` over `j ≤ k`, up to a constant. This is the inequality of Dedecker and Rio
(2000). Its proof is the one of Theorem 3.1 of Rio (2017), which is the case of strongly mixing sequences.

## Main results

* `runningMaxSum_sq_le`: the inequality for one path, behind the maximal inequality.
* `integral_norm_sum_sq_le`: the bound for the second moment of a sum of random vectors.
* `lintegral_iSup_sum_sq_le`: the maximal inequality. `exists_forall_norm_sum_sq_le` is a version for
  random vectors.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped ENNReal InnerProductSpace

namespace StrongMixing

/-- The largest of `0` and the first `n` partial sums of `x`. -/
noncomputable def runningMaxSum (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (runningMaxSum x n) (∑ i ∈ Finset.range (n + 1), x i)

theorem runningMaxSum_nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ runningMaxSum x n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem sum_le_runningMaxSum (x : ℕ → ℝ) {k n : ℕ} (h : k ≤ n) : ∑ i ∈ Finset.range k, x i ≤ runningMaxSum x n := by
  induction n with
  | zero => obtain rfl : k = 0 := by omega
            simp [runningMaxSum]
  | succ n ih =>
    rcases Nat.lt_or_ge n k with h1 | h1
    · obtain rfl : k = n + 1 := by omega
      exact le_max_right _ _
    · exact (ih h1).trans (le_max_left _ _)

/-- Consecutive maxima differ by at most the last term. -/
theorem abs_runningMaxSum_succ_sub_le (x : ℕ → ℝ) (n : ℕ) : |runningMaxSum x (n + 1) - runningMaxSum x n| ≤ |x n| := by
  have h1 := sum_le_runningMaxSum x (le_refl n)
  have h2 := le_abs_self (x n)
  rw [runningMaxSum, Finset.sum_range_succ, abs_of_nonneg (sub_nonneg.2 (le_max_left _ _)), sub_le_iff_le_add]
  exact max_le (by linarith [abs_nonneg (x n)]) (by linarith)

/-- **The maximal inequality for one path.** -/
theorem runningMaxSum_sq_le (x : ℕ → ℝ) (n : ℕ) : runningMaxSum x n ^ 2 ≤
    4 * (∑ i ∈ Finset.range n, x i) ^ 2 - 4 * ∑ i ∈ Finset.range n, runningMaxSum x i * x i := by
  have key : runningMaxSum x n ^ 2 ≤ 2 * (∑ i ∈ Finset.range n, x i) * runningMaxSum x n -
      2 * ∑ i ∈ Finset.range n, runningMaxSum x i * x i := by
    induction n with
    | zero => simp [runningMaxSum]
    | succ n ih =>
      rw [Finset.sum_range_succ (fun i => runningMaxSum x i * x i), runningMaxSum]
      have e := Finset.sum_range_succ x n
      set S' := ∑ i ∈ Finset.range (n + 1), x i
      rcases max_cases (runningMaxSum x n) S' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> rw [e] at * <;>
        nlinarith [sq_nonneg (runningMaxSum x n - S')]
  nlinarith [sq_nonneg (runningMaxSum x n - 2 * ∑ i ∈ Finset.range n, x i)]

theorem stronglyMeasurable_runningMaxSum_of_lt {Ω : Type*} {m : MeasurableSpace Ω} {Y : ℕ → Ω → ℝ} {n : ℕ}
    (h : ∀ i < n, StronglyMeasurable (Y i)) : StronglyMeasurable fun ω => runningMaxSum (fun i => Y i ω) n := by
  induction n with
  | zero => exact stronglyMeasurable_const
  | succ n ih =>
    exact (ih fun i hi => h i (by omega)).sup
      (Finset.stronglyMeasurable_fun_sum _ fun i hi => h i (Finset.mem_range.1 hi))

section Moment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ}

/-- The sum of `E[‖Y j‖ ‖E[Y k | 𝒢 j]‖]` over `j < k < n`. -/
noncomputable def projectiveSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) (𝒢 : Filtration ℕ mΩ) (Y : ℕ → Ω → E) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, ∫ ω, ‖Y j ω‖ * ‖(μ[Y k | 𝒢 j]) ω‖ ∂μ

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem projectiveSum_nonneg (Y : ℕ → Ω → E) (n : ℕ) : 0 ≤ projectiveSum μ 𝒢 Y n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

theorem abs_integral_inner_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g : Ω → E} (hf : MemLp f 2 μ)
    (hfm : StronglyMeasurable[m] f) (hg : MemLp g 2 μ) :
    |∫ ω, ⟪f ω, g ω⟫_ℝ ∂μ| ≤ ∫ ω, ‖f ω‖ * ‖(μ[g | m]) ω‖ ∂μ := by
  have e : ∫ ω, ⟪f ω, g ω⟫_ℝ ∂μ = ∫ ω, ⟪f ω, (μ[g | m]) ω⟫_ℝ ∂μ := by
    have h1 := integral_inner_condExp hm hg hf hfm
    simp only [fun ω => real_inner_comm (f ω)] at h1
    exact h1
  rw [e]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hf.norm.integrable_mul (hg.condExp one_le_two).norm) (.of_forall fun ω => ?_))
  exact abs_real_inner_le_norm _ _

/-- **The second moment of a sum** in terms of conditional means. -/
theorem integral_norm_sum_sq_le {Y : ℕ → Ω → E} (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) (n : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range n, Y i ω‖ ^ 2 ∂μ ≤
      ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ + 2 * projectiveSum μ 𝒢 Y n := by
  induction n with
  | zero => simp [projectiveSum]
  | succ n ih =>
    have hS : MemLp (fun ω => ∑ i ∈ Finset.range n, Y i ω) 2 μ := memLp_finsetSum _ fun i _ => hY i
    have hi : ∀ i, Integrable (fun ω => ⟪Y i ω, Y n ω⟫_ℝ) μ := fun i => integrable_inner_of_memLp (hY i) (hY n)
    have e : ∀ ω, ‖∑ i ∈ Finset.range (n + 1), Y i ω‖ ^ 2 = ‖∑ i ∈ Finset.range n, Y i ω‖ ^ 2 +
        2 * ∑ i ∈ Finset.range n, ⟪Y i ω, Y n ω⟫_ℝ + ‖Y n ω‖ ^ 2 := fun ω => by
      rw [Finset.sum_range_succ, norm_add_sq_real, sum_inner]
    have h1 : ∑ i ∈ Finset.range n, ∫ ω, ⟪Y i ω, Y n ω⟫_ℝ ∂μ ≤
        ∑ j ∈ Finset.range n, ∫ ω, ‖Y j ω‖ * ‖(μ[Y n | 𝒢 j]) ω‖ ∂μ :=
      Finset.sum_le_sum fun i _ => (le_abs_self _).trans
        (abs_integral_inner_le (𝒢.le i) (hY i) (hYm i) (hY n))
    have hc : Integrable (fun ω => 2 * ∑ i ∈ Finset.range n, ⟪Y i ω, Y n ω⟫_ℝ) μ :=
      (integrable_finsetSum _ fun i _ => hi i).const_mul 2
    have h2 := integral_add (hS.norm.integrable_sq.add hc) (hY n).norm.integrable_sq
    have h3 := integral_add hS.norm.integrable_sq hc
    simp only [Pi.add_apply] at h2
    simp_rw [e]
    rw [h2, h3, integral_const_mul, integral_finsetSum _ fun i _ => hi i, Finset.sum_range_succ,
      projectiveSum, Finset.sum_range_succ, ← projectiveSum]
    linarith

end Vector

variable {Y : ℕ → Ω → ℝ}

theorem stronglyMeasurable_runningMaxSum (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) (n : ℕ) :
    StronglyMeasurable[𝒢 (n - 1)] fun ω => runningMaxSum (fun i => Y i ω) n :=
  stronglyMeasurable_runningMaxSum_of_lt fun i hi => (hYm i).mono (𝒢.mono (by omega))

theorem memLp_runningMaxSum (hY : ∀ i, MemLp (Y i) 2 μ) (n : ℕ) :
    MemLp (fun ω => runningMaxSum (fun i => Y i ω) n) 2 μ := by
  induction n with
  | zero => exact MemLp.zero'
  | succ n ih => exact ih.sup (memLp_finsetSum _ fun i _ => hY i)

/-- The correlation of the maximum with the next term, by telescoping. -/
theorem abs_integral_runningMaxSum_mul_le (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) (n : ℕ) :
    |∫ ω, runningMaxSum (fun i => Y i ω) n * Y n ω ∂μ| ≤
      ∑ j ∈ Finset.range n, ∫ ω, ‖Y j ω‖ * ‖(μ[Y n | 𝒢 j]) ω‖ ∂μ := by
  set D : ℕ → Ω → ℝ := fun j ω => runningMaxSum (fun i => Y i ω) (j + 1) - runningMaxSum (fun i => Y i ω) j with hD
  have hDL : ∀ j, MemLp (D j) 2 μ := fun j => (memLp_runningMaxSum hY (j + 1)).sub (memLp_runningMaxSum hY j)
  have hDm : ∀ j, StronglyMeasurable[𝒢 j] (D j) := fun j =>
    (stronglyMeasurable_runningMaxSum hYm (j + 1)).sub
      ((stronglyMeasurable_runningMaxSum hYm j).mono (𝒢.mono (by omega)))
  have e : ∀ ω, runningMaxSum (fun i => Y i ω) n * Y n ω = ∑ j ∈ Finset.range n, D j ω * Y n ω := fun ω => by
    rw [← Finset.sum_mul, hD, Finset.sum_range_sub (fun j => runningMaxSum (fun i => Y i ω) j)]
    simp [runningMaxSum]
  have hi : ∀ j, Integrable (fun ω => D j ω * Y n ω) μ := fun j => (hDL j).integrable_mul (hY n)
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => hi j]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h1 := abs_integral_inner_le (𝒢.le j) (hDL j) (hDm j) (hY n)
  simp only [RCLike.inner_apply, conj_trivial] at h1
  simp only [mul_comm (Y n _)] at h1
  refine h1.trans (integral_mono ((hDL j).norm.integrable_mul ((hY n).condExp one_le_two).norm)
    ((hY j).norm.integrable_mul ((hY n).condExp one_le_two).norm) fun ω => ?_)
  exact mul_le_mul_of_nonneg_right (abs_runningMaxSum_succ_sub_le _ _) (norm_nonneg _)

theorem integral_runningMaxSum_sq_le (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) (n : ℕ) :
    ∫ ω, runningMaxSum (fun i => Y i ω) n ^ 2 ∂μ ≤
      4 * ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ + 12 * projectiveSum μ 𝒢 Y n := by
  have hS : MemLp (fun ω => ∑ i ∈ Finset.range n, Y i ω) 2 μ := memLp_finsetSum _ fun i _ => hY i
  have hi : ∀ i, Integrable (fun ω => runningMaxSum (fun i => Y i ω) i * Y i ω) μ := fun i =>
    (memLp_runningMaxSum hY i).integrable_mul (hY i)
  have h1 := integral_norm_sum_sq_le hY hYm n
  have h2 : -∑ i ∈ Finset.range n, ∫ ω, runningMaxSum (fun i => Y i ω) i * Y i ω ∂μ ≤ projectiveSum μ 𝒢 Y n := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => (neg_le_abs _).trans (abs_integral_runningMaxSum_mul_le hY hYm i)
  have h3 : ∫ ω, runningMaxSum (fun i => Y i ω) n ^ 2 ∂μ ≤ ∫ ω, (4 * (∑ i ∈ Finset.range n, Y i ω) ^ 2 -
      4 * ∑ i ∈ Finset.range n, runningMaxSum (fun i => Y i ω) i * Y i ω) ∂μ :=
    integral_mono (memLp_runningMaxSum hY n).integrable_sq ((hS.integrable_sq.const_mul 4).sub
      ((integrable_finsetSum _ fun i _ => hi i).const_mul 4)) fun ω => runningMaxSum_sq_le _ n
  rw [integral_sub (hS.integrable_sq.const_mul 4) ((integrable_finsetSum _ fun i _ => hi i).const_mul 4),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hi i] at h3
  simp only [Real.norm_eq_abs, sq_abs] at h1 ⊢
  linarith

/-- **Maximal inequality** (Dedecker and Rio 2000) for square-integrable adapted sequences: the maximum
of the squares of the partial sums is dominated by an integrable function. -/
theorem exists_forall_sum_sq_le (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) (n : ℕ) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ ω, ∀ k ≤ n, (∑ i ∈ Finset.range k, Y i ω) ^ 2 ≤ g ω) ∧
      ∫ ω, g ω ∂μ ≤ 8 * ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ + 24 * projectiveSum μ 𝒢 Y n := by
  have h1 := integral_runningMaxSum_sq_le hY hYm n
  have hY' : ∀ i, MemLp (-Y i) 2 μ := fun i => (hY i).neg
  have h2 := integral_runningMaxSum_sq_le hY' (fun i => (hYm i).neg) n
  have e : projectiveSum μ 𝒢 (fun i => -Y i) n = projectiveSum μ 𝒢 Y n := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => integral_congr_ae ?_
    filter_upwards [condExp_neg (Y k) (𝒢 j) (μ := μ)] with ω h
    rw [h]; simp
  rw [e] at h2
  simp only [Pi.neg_apply, norm_neg] at h2
  refine ⟨_, (memLp_runningMaxSum hY n).integrable_sq.add (memLp_runningMaxSum hY' n).integrable_sq, fun ω k hk => ?_, ?_⟩
  · have h3 := sum_le_runningMaxSum (fun i => Y i ω) hk
    have h4 := sum_le_runningMaxSum (fun i => (-Y i) ω) hk
    have h5 := runningMaxSum_nonneg (fun i => Y i ω) n
    have h6 := runningMaxSum_nonneg (fun i => (-Y i) ω) n
    simp only [Pi.neg_apply, Finset.sum_neg_distrib] at h4 h6
    change _ ≤ runningMaxSum (fun i => Y i ω) n ^ 2 + runningMaxSum (fun i => -Y i ω) n ^ 2
    rcases le_total 0 (∑ i ∈ Finset.range k, Y i ω) with h | h <;> nlinarith
  · simp only [Pi.add_apply]
    rw [integral_add (memLp_runningMaxSum hY n).integrable_sq (memLp_runningMaxSum hY' n).integrable_sq]
    simp only [Pi.neg_apply]
    linarith

/-- **Maximal inequality** (Dedecker and Rio 2000), as a bound for the integral of the maximum. -/
theorem lintegral_iSup_sum_sq_le (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) (n : ℕ) :
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, Y i ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal
      (8 * ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ + 24 * projectiveSum μ 𝒢 Y n) := by
  obtain ⟨g, hg, h1, h2⟩ := exists_forall_sum_sq_le hY hYm n
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => (sq_nonneg _).trans (h1 ω 0 (Nat.zero_le n))
  refine le_trans (lintegral_mono fun ω => iSup₂_le fun k hk => ?_)
    ((ofReal_integral_eq_lintegral_ofReal hg (.of_forall hg0)).symm.trans_le (ENNReal.ofReal_le_ofReal h2))
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  exact ENNReal.ofReal_le_ofReal (h1 ω k hk)

/-- **Maximal inequality** (Dedecker and Rio 2000) for random vectors. -/
theorem exists_forall_norm_sum_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Y : ℕ → Ω → E} (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) (n : ℕ) :
    ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ ω, ∀ k ≤ n, ‖∑ i ∈ Finset.range k, Y i ω‖ ^ 2 ≤ g ω) ∧
      ∫ ω, g ω ∂μ ≤ Module.finrank ℝ E *
        (8 * ∑ i ∈ Finset.range n, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ + 24 * projectiveSum μ 𝒢 Y n) := by
  let b := stdOrthonormalBasis ℝ E
  have hZ : ∀ j i, MemLp (fun ω => ⟪b j, Y i ω⟫_ℝ) 2 μ := fun j i => (hY i).const_inner _
  have hb : ∀ j x, ‖⟪b j, x⟫_ℝ‖ ≤ ‖x‖ := fun j x => by
    simpa [b.orthonormal.1 j] using norm_inner_le_norm (𝕜 := ℝ) (b j) x
  choose g hg h1 h2 using fun j => exists_forall_sum_sq_le (hZ j)
    (fun i => stronglyMeasurable_const.inner (hYm i)) n
  refine ⟨fun ω => ∑ j, g j ω, integrable_finsetSum _ fun j _ => hg j, fun ω k hk => ?_, ?_⟩
  · rw [← b.sum_sq_norm_inner_right]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs, inner_sum]
    exact h1 j ω k hk
  · rw [integral_finsetSum _ fun j _ => hg j]
    refine (Finset.sum_le_sum fun j _ => (h2 j).trans (?_ : _ ≤ 8 * ∑ i ∈ Finset.range n,
      ∫ ω, ‖Y i ω‖ ^ 2 ∂μ + 24 * projectiveSum μ 𝒢 Y n)).trans
      (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
    refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num))
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => ?_)
        (by norm_num))
    · exact integral_mono (hZ j i).norm.integrable_sq (hY i).norm.integrable_sq fun ω =>
        pow_le_pow_left₀ (norm_nonneg _) (hb j _) 2
    · refine integral_mono_ae ((hZ j i).norm.integrable_mul ((hZ j k).condExp one_le_two).norm)
        ((hY i).norm.integrable_mul ((hY k).condExp one_le_two).norm) ?_
      filter_upwards [(innerSL ℝ (b j)).comp_condExp_comm (m := 𝒢 i) ((hY k).integrable one_le_two)]
        with ω hω
      have h3 : (μ[fun ω => ⟪b j, Y k ω⟫_ℝ | 𝒢 i]) ω = ⟪b j, (μ[Y k | 𝒢 i]) ω⟫_ℝ := hω.symm
      simp only [h3]
      exact mul_le_mul (hb j _) (hb j _) (norm_nonneg _) (norm_nonneg _)

end Moment

end StrongMixing
