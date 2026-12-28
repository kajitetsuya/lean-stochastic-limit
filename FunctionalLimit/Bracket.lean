/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.ShortRange
import LongRunVariance.LagLaws

/-!
# The quadratic variation of the regrouped array

The quadratic variation `∑_{s < k} B (M s) (M s)` of the regrouped martingale difference array is close
in `L¹` to the Bartlett estimator of the long-run variance with a fixed number `M` of lags, computed
from the part `t < k` of the row. The error is small uniformly in `k`, when first the number of lags in
the regrouped array and `n`, and then `M`, are large. So the condition on the quadratic variation in the
martingale functional central limit theorem is a condition on sample autocovariances at fixed lags.

## Main results

* `integral_norm_sum_antidiagonalSum_sub_le`: the quadratic variation is the sum of the diagonal parts of the
  forms in `D · i` and `D · j`, up to terms near the ends.
* `IsShortRangeDecomp.exists_bartlett_bracket`: the comparison with the Bartlett estimator.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped InnerProductSpace ENNReal

namespace FunctionalLimit

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {I : Finset ℤ} {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {b c : ℤ → ℝ} {X : ℤ → Ω → E} {D : ℤ → ℤ → Ω → E}

/-- A form with weights supported on one diagonal, indexed by the common time. -/
theorem weightedForm_diagonal_eq (P : Finset ℤ) (i j : ℤ) (B : E →L[ℝ] E →L[ℝ] G) (x y : ℤ → E) :
    weightedForm P (fun t s => if t + i = s + j then 1 else 0) B x y =
      ∑ s ∈ (P.image (· + i)).filter (fun s => s - j ∈ P), B (x (s - i)) (y (s - j)) := by
  classical
  rw [Finset.sum_filter, Finset.sum_image fun _ _ _ _ h => by simpa using h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [add_sub_cancel_right]
  by_cases h : t + i - j ∈ P
  · rw [Finset.sum_eq_single_of_mem _ h fun s _ hs => by
      beta_reduce
      rw [ite_eq_right (by omega), zero_smul]]
    simp [h]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun s hs => ?_
    beta_reduce
    rw [ite_eq_right, zero_smul]
    intro e
    exact h (by rwa [e, add_sub_cancel_right])

/-- **The quadratic variation is the diagonal part**, up to the terms within `N` of the two ends. -/
theorem integral_norm_sum_antidiagonalSum_sub_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb1 : ∀ j, 1 ≤ b j)
    (hc : ∀ t, 0 ≤ c t) (hI : ∀ t ∈ I, 0 ≤ t) {m : ℝ} (hm : ∀ t ∈ I, c t ≤ m)
    (B : E →L[ℝ] E →L[ℝ] G) (N : ℕ) {k : ℤ} (hk : 0 ≤ k) :
    ∫ ω, ‖∑ s ∈ Finset.Ico 0 k, B (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s)
          (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s) -
        ∑ i ∈ lagRange N, ∑ j ∈ lagRange N, weightedForm (I.filter (· < k))
          (fun t s => if t + i = s + j then 1 else 0) B (fun t => D t i ω) (fun t => D t j ω)‖ ∂μ ≤
      ((lagRange N).card : ℝ) ^ 2 * (4 * N * (‖B‖ * m ^ 2)) := by
  classical
  set P := I.filter (· < k)
  let T : ℤ → ℤ → ℤ → Ω → G := fun i j s ω =>
    if s - i ∈ I ∧ s - j ∈ I then B (D (s - i) i ω) (D (s - j) j ω) else 0
  have hTi : ∀ i j s, Integrable (T i j s) μ := fun i j s => by
    by_cases h : s - i ∈ I ∧ s - j ∈ I
    · simpa only [T, h, and_self, ite_true] using
        integrable_bilin B ((hX.isMartingaleDifference i).memLp _ h.1) ((hX.isMartingaleDifference j).memLp _ h.2)
    · simp only [T, h, ite_false]; exact integrable_zero _ _ _
  have hTb : ∀ i j s, ∫ ω, ‖T i j s ω‖ ∂μ ≤ ‖B‖ * m ^ 2 := fun i j s => by
    by_cases h : s - i ∈ I ∧ s - j ∈ I
    · have d1 := (hX.isMartingaleDifference i).memLp _ h.1
      have d2 := (hX.isMartingaleDifference j).memLp _ h.2
      simp only [T, h, and_self, ite_true]
      have h1 := sum_integral_norm_mul_le (μ := μ) (J := {0}) (f := fun _ => D (s - i) i)
        (g := fun _ => D (s - j) j) (fun _ _ => d1) fun _ _ => d2
      simp only [Finset.sum_singleton] at h1
      have h2 := Real.sqrt_le_sqrt (hX.integral_norm_sq_le hb1 h.1 i)
      have h3 := Real.sqrt_le_sqrt (hX.integral_norm_sq_le hb1 h.2 j)
      rw [Real.sqrt_sq (hc _)] at h2 h3
      calc _ ≤ ∫ ω, ‖B‖ * (‖D (s - i) i ω‖ * ‖D (s - j) j ω‖) ∂μ := by
            refine integral_mono (integrable_bilin B d1 d2).norm
              ((d1.norm.integrable_mul d2.norm).const_mul _) fun ω => ?_
            exact (B.le_opNorm₂ _ _).trans (le_of_eq (mul_assoc _ _ _))
        _ = ‖B‖ * ∫ ω, ‖D (s - i) i ω‖ * ‖D (s - j) j ω‖ ∂μ := integral_const_mul _ _
        _ ≤ ‖B‖ * (m * m) := by
            refine mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul (h2.trans (hm _ h.1))
              (h3.trans (hm _ h.2)) (Real.sqrt_nonneg _) ((hc _).trans (hm _ h.1)))) B.opNorm_nonneg
        _ = _ := by rw [sq]
    · simp only [T, h, ite_false, norm_zero, integral_zero]
      exact mul_nonneg B.opNorm_nonneg (sq_nonneg _)
  let W : Finset ℤ := Finset.Ico (-N : ℤ) N ∪ Finset.Ico (k - N) (k + N)
  have hW : (W.card : ℝ) ≤ 4 * N := by
    have h1 := Finset.card_union_le (Finset.Ico (-N : ℤ) N) (Finset.Ico (k - N) (k + N))
    rw [Int.card_Ico, Int.card_Ico] at h1
    exact_mod_cast h1.trans (by omega : _ ≤ 4 * N)
  have e1 : ∀ ω, ∑ s ∈ Finset.Ico 0 k, B (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s)
          (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s) =
        ∑ i ∈ lagRange N, ∑ j ∈ lagRange N, ∑ s ∈ Finset.Ico 0 k, T i j s ω := by
    intro ω
    have h1 : ∀ s, B (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s)
          (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s) =
        ∑ i ∈ lagRange N, ∑ j ∈ lagRange N, T i j s ω := by
      intro s
      simp only [antidiagonalSum, map_sum, _root_.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : s - i ∈ I <;> by_cases h2 : s - j ∈ I <;> simp [T, h1, h2]
    simp_rw [h1]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have key : ∀ i ∈ lagRange N, ∀ j ∈ lagRange N, ∀ ω,
      ‖∑ s ∈ Finset.Ico 0 k, T i j s ω - weightedForm P (fun t s => if t + i = s + j then 1 else 0) B
        (fun t => D t i ω) (fun t => D t j ω)‖ ≤ ∑ s ∈ W, ‖T i j s ω‖ := by
    intro i hi j hj ω
    have hi' := abs_le.1 (abs_le_of_mem_lagRange hi)
    have hj' := abs_le.1 (abs_le_of_mem_lagRange hj)
    rw [weightedForm_diagonal_eq]
    set Q := (P.image (· + i)).filter (fun s => s - j ∈ P)
    have hQ : ∀ s, s ∈ Q ↔ (s - i ∈ I ∧ s - i < k) ∧ (s - j ∈ I ∧ s - j < k) := by
      intro s
      simp only [Q, P, Finset.mem_filter, Finset.mem_image]
      refine and_congr_left fun _ => ⟨?_, fun h => ⟨s - i, h, by ring⟩⟩
      rintro ⟨t, ht, rfl⟩
      simpa using ht
    have e2 : ∑ s ∈ Q, B (D (s - i) i ω) (D (s - j) j ω) = ∑ s ∈ Q, T i j s ω := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have := (hQ s).1 hs
      simp only [T, this.1.1, this.2.1, and_self, ite_true]
    rw [e2]
    set U := Finset.Ico 0 k ∪ Q ∪ W
    have f1 : ∀ A ⊆ U, ∑ s ∈ A, T i j s ω = ∑ s ∈ U, if s ∈ A then T i j s ω else 0 := fun A hA => by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 hA]
    rw [f1 (Finset.Ico 0 k) (fun s hs => by simp only [U, Finset.mem_union]; tauto),
      f1 Q (fun s hs => by simp only [U, Finset.mem_union]; tauto), ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (s₁ := W) (fun s hs => by simp only [U, Finset.mem_union]; tauto)]
    · refine norm_sum_le_of_le _ fun s _ => ?_
      split_ifs <;> simp
    · intro s _ hsW
      by_cases hT : s - i ∈ I ∧ s - j ∈ I
      · have a1 := hI _ hT.1
        have a2 := hI _ hT.2
        have : s ∈ Finset.Ico 0 k ↔ s ∈ Q := by
          rw [hQ, Finset.mem_Ico]
          simp only [W, Finset.mem_union, Finset.mem_Ico] at hsW
          constructor
          · intro h; exact ⟨⟨hT.1, by omega⟩, hT.2, by omega⟩
          · intro h; omega
        simp [this]
      · have : T i j s ω = 0 := by simp only [T, hT, ite_false]
        simp [this]
  have iS : ∀ i j, Integrable (fun ω => ∑ s ∈ W, ‖T i j s ω‖) μ := fun i j =>
    integrable_finsetSum _ fun s _ => (hTi i j s).norm
  calc _ ≤ ∫ ω, ∑ i ∈ lagRange N, ∑ j ∈ lagRange N, ∑ s ∈ W, ‖T i j s ω‖ ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iS i j)
          (.of_forall fun ω => ?_)
        beta_reduce
        rw [e1, ← Finset.sum_sub_distrib]
        refine norm_sum_le_of_le _ fun i hi => ?_
        rw [← Finset.sum_sub_distrib]
        exact norm_sum_le_of_le _ fun j hj => key i hi j hj ω
    _ = ∑ i ∈ lagRange N, ∑ j ∈ lagRange N, ∑ s ∈ W, ∫ ω, ‖T i j s ω‖ ∂μ := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iS i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finsetSum _ fun j _ => iS i j]
        exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun s _ => (hTi i j s).norm
    _ ≤ ∑ i ∈ lagRange N, ∑ j ∈ lagRange N, 4 * N * (‖B‖ * m ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (Finset.sum_le_sum fun s _ => hTb i j s).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hW (mul_nonneg B.opNorm_nonneg (sq_nonneg _))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

/-- The form in `D · i` and `D · j` with weights `w` is close to its diagonal part when the weights are
close to one on the diagonal and small in the Hilbert-Schmidt norm. -/
theorem integral_norm_diagonal_sub_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb1 : ∀ j, 1 ≤ b j)
    {w : ℤ → ℤ → ℝ} {S K η δ ρ : ℝ} (hw : SchurBound I w 1) (hS : ∑ t ∈ I, c t ^ 2 ≤ S)
    (B : E →L[ℝ] E →L[ℝ] G) (hc : ∀ t, 0 ≤ c t) (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (i j : ℤ)
    (hi : ∑ t ∈ I, ∫ ω in {ω | K * c t < ‖D t i ω‖}, ‖D t i ω‖ ^ 2 ∂μ ≤ η)
    (hj : ∑ t ∈ I, ∫ ω in {ω | K * c t < ‖D t j ω‖}, ‖D t j ω‖ ^ 2 ∂μ ≤ η)
    (hρ : ∀ t ∈ I, ∀ s ∈ I, t + i = s + j → |1 - w t s| ≤ ρ)
    (hδ : ∑ t ∈ I, ∑ s ∈ I, w t s ^ 2 * c t ^ 2 * c s ^ 2 ≤ δ) :
    ∫ ω, ‖weightedForm I (fun t s => if t + i = s + j then 1 else 0) B (fun t => D t i ω)
        (fun t => D t j ω) - weightedForm I w B (fun t => D t i ω) (fun t => D t j ω)‖ ∂μ ≤
      ‖B‖ * (ρ * S) + ‖B‖ * (2 * √(40 * K ^ 2 * δ) + √(2 * 1 * (4 * η)) * √(2 * 1 * S) +
          √(2 * 1 * (10 * S)) * √(2 * 1 * (4 * η))) := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hS
  have sD : ∀ j, ∑ t ∈ I, ∫ ω, ‖D t j ω‖ ^ 2 ∂μ ≤ S := fun j =>
    (Finset.sum_le_sum fun t ht => hX.integral_norm_sq_le hb1 ht j).trans hS
  have iD : ∀ w : ℤ → ℤ → ℝ, Integrable (fun ω => weightedForm I w B (fun t => D t i ω)
      (fun t => D t j ω)) μ := fun w =>
    integrable_weightedForm w B (hX.isMartingaleDifference i).memLp (hX.isMartingaleDifference j).memLp
  have e : ∀ ω, weightedForm I (fun t s => if t + i = s + j then 1 else 0) B (fun t => D t i ω)
        (fun t => D t j ω) - weightedForm I w B (fun t => D t i ω) (fun t => D t j ω) =
      weightedForm I (fun t s => if t + i = s + j then 1 - w t s else 0) B (fun t => D t i ω)
        (fun t => D t j ω) +
      -weightedForm I (fun t s => if t + i = s + j then 0 else w t s) B (fun t => D t i ω)
        (fun t => D t j ω) := by
    intro ω
    simp only [weightedForm, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : t + i = s + j <;> simp [h, sub_smul]
  simp_rw [e]
  refine (integral_norm_add_le (iD _) (iD _).neg).trans (add_le_add ?_ ?_)
  · refine ((hX.isMartingaleDifference i).integral_norm_weightedForm_le (hX.isMartingaleDifference j)
      (SchurBound.diagonal i j (w := fun t s => 1 - w t s) hρ hρ0) hρ0 B (sD i) (sD j)).trans
      (le_of_eq ?_)
    rw [Real.mul_self_sqrt (mul_nonneg hρ0 hS0)]
  · simp only [Pi.neg_apply, norm_neg]
    exact (hX.isMartingaleDifference i).integral_norm_offDiagonal_le (hX.isMartingaleDifference j) hw zero_le_one B hc hK
      (fun t ht => hX.integral_norm_sq_le hb1 ht i) (fun t ht => hX.integral_norm_sq_le hb1 ht j)
      hS hi hj hδ

/-- Changing the set of lags changes the quadratic variation by little. -/
theorem integral_norm_sum_antidiagonalSum_lags_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb : ∀ j, 0 < b j)
    (hbs : Summable fun j => (b j)⁻¹) {S : ℝ} (hS : ∑ t ∈ I, c t ^ 2 ≤ S) (B : E →L[ℝ] E →L[ℝ] G)
    {N₀ N : ℕ} (hN : N₀ ≤ N) (T : Finset ℤ) :
    ∫ ω, ‖∑ s ∈ T, B (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s)
          (antidiagonalSum I (lagRange N) (fun t j => D t j ω) s) -
        ∑ s ∈ T, B (antidiagonalSum I (lagRange N₀) (fun t j => D t j ω) s)
          (antidiagonalSum I (lagRange N₀) (fun t j => D t j ω) s)‖ ∂μ ≤
      ‖B‖ * (√(lagTail (fun j => (b j)⁻¹) N₀ * S) *
        (√((∑' j, (b j)⁻¹) * S) + √((∑' j, (b j)⁻¹) * S))) := by
  have nn : ∀ j, 0 ≤ (b j)⁻¹ := fun j => (inv_pos.2 (hb j)).le
  have hc0 : 0 ≤ ∑ t ∈ I, c t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let Z : ℕ → ℤ → Ω → E := fun N s ω => antidiagonalSum I (lagRange N) (fun t j => D t j ω) s
  have mZ : ∀ N, ∀ s ∈ T, MemLp (Z N s) 2 μ := fun N s _ => memLp_antidiagonalSum hX _ s
  have h := sum_integral_norm_bilin_sub_le 0 B (mZ N) (mZ N₀)
  simp only [add_zero, Finset.filter_mem_eq_inter, Finset.inter_self] at h
  have iZ : ∀ s ∈ T, Integrable (fun ω => B (Z N s ω) (Z N s ω) - B (Z N₀ s ω) (Z N₀ s ω)) μ :=
    fun s hs => (integrable_bilin B (mZ N s hs) (mZ N s hs)).sub
      (integrable_bilin B (mZ N₀ s hs) (mZ N₀ s hs))
  have h1 : ∫ ω, ‖∑ s ∈ T, B (Z N s ω) (Z N s ω) - ∑ s ∈ T, B (Z N₀ s ω) (Z N₀ s ω)‖ ∂μ ≤
      ∑ s ∈ T, ∫ ω, ‖B (Z N s ω) (Z N s ω) - B (Z N₀ s ω) (Z N₀ s ω)‖ ∂μ := by
    simp_rw [← Finset.sum_sub_distrib]
    exact integral_norm_sum_le T iZ
  refine h1.trans (h.trans (mul_le_mul_of_nonneg_left ?_ B.opNorm_nonneg))
  have h2 : ∀ N, ∑ s ∈ T, ∫ ω, ‖Z N s ω‖ ^ 2 ∂μ ≤ (∑' j, (b j)⁻¹) * S := fun N =>
    (sum_integral_norm_antidiagonalSum_sq_le hX hb _ T).trans (mul_le_mul (hbs.sum_le_tsum _ fun j _ => nn j)
      hS hc0 (tsum_nonneg nn))
  have h3 : ∑ s ∈ T, ∫ ω, ‖Z N s ω - Z N₀ s ω‖ ^ 2 ∂μ ≤ lagTail (fun j => (b j)⁻¹) N₀ * S := by
    have e : ∀ s ω, Z N s ω - Z N₀ s ω =
        antidiagonalSum I (lagRange N \ lagRange N₀) (fun t j => D t j ω) s := fun s ω => by
      rw [sub_eq_iff_eq_add]; exact (antidiagonalSum_sdiff_add (lagRange_mono hN) s).symm
    simp_rw [e]
    exact (sum_integral_norm_antidiagonalSum_sq_le hX hb _ T).trans (mul_le_mul
      (sum_lagRange_sdiff_le hbs nn hN) hS hc0 (lagTail_nonneg hbs nn N₀))
  exact mul_le_mul (Real.sqrt_le_sqrt h3) (add_le_add (Real.sqrt_le_sqrt (h2 _))
    (Real.sqrt_le_sqrt (h2 _))) (by positivity) (Real.sqrt_nonneg _)

end Row

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {I : ι → Finset ℤ} {b : ℤ → ℝ} {S : ℝ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {X : ∀ n, ℤ → Ω n → E} {D : ∀ n, ℤ → ℤ → Ω n → E}

private theorem exists_pos_lt {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x > 0, f x < ε := by
  have h2 : f 0 < ε := by rwa [h0]
  have h3 := ((hf.tendsto 0).eventually (gt_mem_nhds h2)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  obtain ⟨η, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
  exact ⟨η, h5, h4⟩

/-- **The quadratic variation and the Bartlett estimator.** For every `ε` and every large enough number
`M` of lags, the quadratic variation of the regrouped array up to time `k` is, eventually, within `ε` in
`L¹` of the Bartlett form with `M` lags in the variables `X n t` with `t < k`, uniformly in `k`. -/
theorem IsShortRangeDecomp.exists_bartlett_bracket (hX : IsShortRangeDecomp l μ ℱ I b S c X D)
    (hc : UniformlyNegligible l I c) (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t) (B : E →L[ℝ] E →L[ℝ] G) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ᶠ p : ℕ × ι in atTop ×ˢ l, ∀ k : ℤ, 0 ≤ k →
      ∫ ω, ‖∑ s ∈ Finset.Ico 0 k, B (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s)
          (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s) -
        weightedForm ((I p.2).filter (· < k)) (fun t s => bartlett M (s - t)) B (fun t => X p.2 t ω)
          (fun t => X p.2 t ω)‖ ∂μ p.2 ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact ⟨1, one_pos, fun M _ => .of_forall fun p => (hι.false p.2).elim⟩
  have hS0 := hX.S_nonneg n₀
  set β := ∑' j, (b j)⁻¹
  have hβ : 0 ≤ β := hX.tsum_nonneg
  set τ := lagTail fun j => (b j)⁻¹
  have hτ : ∀ N, 0 ≤ τ N := lagTail_nonneg hX.summable hX.inv_nonneg
  have h8 : 0 < ε / 8 := by positivity
  -- the number of lags
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ‖B‖ * (√(τ N₀ * S) * (√(β * S) + √(β * S))) +
      2 * ‖B‖ * (√(2 * τ N₀ * (1 * S)) * √(2 * β * (1 * S))) < ε / 8 := by
    have h1 : Continuous fun x : ℝ => ‖B‖ * (√(x * S) * (√(β * S) + √(β * S))) +
      2 * ‖B‖ * (√(2 * x * (1 * S)) * √(2 * β * (1 * S))) := by fun_prop
    have h2 := (h1.tendsto 0).comp (tendsto_lagTail hX.summable)
    have h3 : ‖B‖ * (√(0 * S) * (√(β * S) + √(β * S))) +
      2 * ‖B‖ * (√(2 * 0 * (1 * S)) * √(2 * β * (1 * S))) < ε / 8 := by simpa using h8
    exact (h2.eventually (gt_mem_nhds h3)).exists
  set J := lagRange N₀
  set A : ℝ := (J.card : ℝ) ^ 2
  -- small second moments above the truncation level
  obtain ⟨η, hη0, hη⟩ := exists_pos_lt (f := fun η => A * (‖B‖ * (√(2 * 1 * (4 * η)) * √(2 * 1 * S) +
      √(2 * 1 * (10 * S)) * √(2 * 1 * (4 * η))))) (by fun_prop) (by simp) h8
  choose K₀ hK₀ using fun j => hX.lindeberg j η hη0
  set K := ∑ j ∈ J, |K₀ j|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the bandwidth
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (A * (‖B‖ * (2 * N₀ * S)) / (ε / 8))
  refine ⟨M₀ + 1, Nat.succ_pos _, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hρ : A * (‖B‖ * (2 * N₀ / M * S)) < ε / 8 := by
    have h1 : A * (‖B‖ * (2 * N₀ * S)) / (ε / 8) < M := hM₀.trans (by exact_mod_cast hM)
    rw [div_lt_iff₀ h8] at h1
    calc A * (‖B‖ * (2 * N₀ / M * S)) = A * (‖B‖ * (2 * N₀ * S)) / M := by ring
      _ < _ := by rw [div_lt_iff₀ hMr]; linarith
  -- the sizes
  obtain ⟨m, hm0, hm⟩ := exists_pos_lt (f := fun m => A * (‖B‖ * (2 * √(40 * K ^ 2 *
      (S * (2 * M * m ^ 2))))) + A * (4 * N₀ * (‖B‖ * m ^ 2))) (by fun_prop) (by simp) h8
  filter_upwards [(eventually_ge_atTop N₀).prod_mk (((Finset.eventually_all J).2 fun j _ => hK₀ j).and
    (hc m hm0))] with ⟨N, n⟩ ⟨hN, hn, hcm⟩ k hk
  have hd := hX.decomp n
  set P := (I n).filter (· < k)
  have hPI : P ⊆ I n := Finset.filter_subset _ _
  have hdP := hd.subset hPI
  have hSP : ∑ t ∈ P, c n t ^ 2 ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg hPI fun _ _ _ => sq_nonneg _).trans (hX.sum_le n)
  have hUI : ∀ j ∈ J, ∑ t ∈ P, ∫ ω in {ω | K * c n t < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n ≤ η := by
    intro j hj
    refine le_trans ?_ (hn j hj)
    refine (Finset.sum_le_sum fun t ht => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hPI
      fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)
    have h1 : K₀ j ≤ K := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |K₀ j|) (fun _ _ => abs_nonneg _) hj)
    refine setIntegral_mono_set ((hd.isMartingaleDifference j).memLp t (hPI ht)).norm.integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun ω hω => ?_)
    exact (mul_le_mul_of_nonneg_right h1 (hX.c_nonneg n t)).trans_lt hω
  have hw := schurBound_bartlett P hMpos
  have hhs : weightedHilbertSchmidtSq P (c n) (fun t s => bartlett M (s - t)) ≤ S * (2 * M * m ^ 2) :=
    weightedHilbertSchmidtSq_le_of_banded (fun t _ s _ => by
      rw [abs_of_nonneg (bartlett_nonneg _ _)]; exact bartlett_le_one _ _)
      (fun t _ s _ h => bartlett_eq_zero hMpos h) hSP
      (fun t ht => pow_le_pow_left₀ (hX.c_nonneg n t) (hcm t (hPI ht)) 2) (sq_nonneg _)
  -- the four steps
  let Z : ℕ → Ω n → G := fun N ω => ∑ s ∈ Finset.Ico 0 k,
    B (antidiagonalSum (I n) (lagRange N) (fun t j => D n t j ω) s)
      (antidiagonalSum (I n) (lagRange N) (fun t j => D n t j ω) s)
  let V : (ℤ → ℤ → ℤ → ℤ → ℝ) → Ω n → G := fun w ω => ∑ i ∈ J, ∑ j ∈ J,
    weightedForm P (w i j) B (fun t => D n t i ω) (fun t => D n t j ω)
  let W : Ω n → G := fun ω => weightedForm P (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
    (fun t => X n t ω)
  let w₁ : ℤ → ℤ → ℤ → ℤ → ℝ := fun i j t s => if t + i = s + j then 1 else 0
  let w₂ : ℤ → ℤ → ℤ → ℤ → ℝ := fun _ _ t s => bartlett M (s - t)
  have iZ : ∀ N, Integrable (Z N) (μ n) := fun N => integrable_finsetSum _ fun s _ =>
    integrable_bilin B (memLp_antidiagonalSum hd _ s) (memLp_antidiagonalSum hd _ s)
  have iD : ∀ (w : ℤ → ℤ → ℝ) i j, Integrable (fun ω => weightedForm P w B (fun t => D n t i ω)
      (fun t => D n t j ω)) (μ n) := fun w i j =>
    integrable_weightedForm w B (hdP.isMartingaleDifference i).memLp (hdP.isMartingaleDifference j).memLp
  have iV : ∀ w, Integrable (V w) (μ n) := fun w =>
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iD _ i j
  have iW : Integrable W (μ n) := integrable_weightedForm _ B hdP.memLp hdP.memLp
  have s1 : ∫ ω, ‖Z N ω - Z N₀ ω‖ ∂μ n ≤ ‖B‖ * (√(τ N₀ * S) * (√(β * S) + √(β * S))) :=
    integral_norm_sum_antidiagonalSum_lags_le hd hX.b_pos hX.summable (hX.sum_le n) B hN _
  have s2 : ∫ ω, ‖Z N₀ ω - V w₁ ω‖ ∂μ n ≤ A * (4 * N₀ * (‖B‖ * m ^ 2)) :=
    integral_norm_sum_antidiagonalSum_sub_le hd hX.one_le (hX.c_nonneg n) (hI n) hcm B N₀ hk
  have s3 : ∫ ω, ‖V w₁ ω - V w₂ ω‖ ∂μ n ≤ A * (‖B‖ * (2 * N₀ / M * S) + ‖B‖ *
      (2 * √(40 * K ^ 2 * (S * (2 * M * m ^ 2))) + √(2 * 1 * (4 * η)) * √(2 * 1 * S) +
        √(2 * 1 * (10 * S)) * √(2 * 1 * (4 * η)))) := by
    have e : ∀ ω, V w₁ ω - V w₂ ω = ∑ i ∈ J, ∑ j ∈ J,
        (weightedForm P (w₁ i j) B (fun t => D n t i ω) (fun t => D n t j ω) -
          weightedForm P (w₂ i j) B (fun t => D n t i ω) (fun t => D n t j ω)) := fun ω => by
      simp only [V, Finset.sum_sub_distrib]
    simp_rw [e]
    refine (integral_norm_sum_le J fun i _ => integrable_finsetSum _ fun j _ =>
      (iD _ i j).sub (iD _ i j)).trans ?_
    refine (Finset.sum_le_sum fun i hi => (integral_norm_sum_le J fun j _ =>
      (iD _ i j).sub (iD _ i j)).trans (Finset.sum_le_sum fun j hj =>
        integral_norm_diagonal_sub_le hdP hX.one_le hw hSP B (hX.c_nonneg n) hK0
          (by positivity : (0 : ℝ) ≤ 2 * N₀ / M) i j (hUI i hi) (hUI j hj) ?_ hhs)).trans (le_of_eq ?_)
    · intro t _ s _ hts
      rw [abs_sub_comm]
      refine (abs_bartlett_sub_one_le M _).trans ?_
      gcongr
      have h1 := abs_le.1 (abs_le_of_mem_lagRange hi)
      have h2 := abs_le.1 (abs_le_of_mem_lagRange hj)
      have h3 : |s - t| ≤ 2 * (N₀ : ℤ) := by rw [abs_le]; constructor <;> omega
      exact_mod_cast h3
    · simp only [Finset.sum_const, nsmul_eq_mul, A]; ring
  have s4 : ∫ ω, ‖W ω - V w₂ ω‖ ∂μ n ≤ 2 * ‖B‖ * (√(2 * τ N₀ * (1 * S)) * √(2 * β * (1 * S))) :=
    hdP.integral_norm_weightedForm_sub_le hdP hX.b_pos hX.summable hw zero_le_one hSP B J
  have s4' : ∫ ω, ‖V w₂ ω - W ω‖ ∂μ n = ∫ ω, ‖W ω - V w₂ ω‖ ∂μ n := by simp_rw [norm_sub_rev]
  have e : ∀ ω, Z N ω - W ω = (Z N ω - Z N₀ ω) + ((Z N₀ ω - V w₁ ω) +
      ((V w₁ ω - V w₂ ω) + (V w₂ ω - W ω))) := fun ω => by abel
  change ∫ ω, ‖Z N ω - W ω‖ ∂μ n ≤ ε
  simp_rw [e]
  have t1 := integral_norm_add_le ((iV w₁).sub (iV w₂)) ((iV w₂).sub iW)
  have t2 := integral_norm_add_le ((iZ N₀).sub (iV w₁)) (((iV w₁).sub (iV w₂)).add ((iV w₂).sub iW))
  have t3 := integral_norm_add_le ((iZ N).sub (iZ N₀))
    (((iZ N₀).sub (iV w₁)).add (((iV w₁).sub (iV w₂)).add ((iV w₂).sub iW)))
  simp only [Pi.add_apply, Pi.sub_apply] at t1 t2 t3
  beta_reduce at hη hm
  have e3 : A * (‖B‖ * (2 * N₀ / M * S) + ‖B‖ *
      (2 * √(40 * K ^ 2 * (S * (2 * M * m ^ 2))) + √(2 * 1 * (4 * η)) * √(2 * 1 * S) +
        √(2 * 1 * (10 * S)) * √(2 * 1 * (4 * η)))) = A * (‖B‖ * (2 * N₀ / M * S)) +
      A * (‖B‖ * (2 * √(40 * K ^ 2 * (S * (2 * M * m ^ 2))))) +
      A * (‖B‖ * (√(2 * 1 * (4 * η)) * √(2 * 1 * S) +
        √(2 * 1 * (10 * S)) * √(2 * 1 * (4 * η)))) := by ring
  rw [e3] at s3
  linarith

end FunctionalLimit
