/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.Maximal

/-!
# Regrouping an array into one martingale difference sequence

Let `X t = ∑ⱼ D t j` as in `LongRunVariance.IsMartingaleDecomp`, where `D t j` is a martingale difference
at time `t + j`. For a finite set `J` of lags the variables `antidiagonalSum I J D s = ∑_{j ∈ J} D (s - j) j`
collect the terms known at time `s` and not before, so they are martingale differences in `s`. Their
partial sums differ from those of `∑_{j ∈ J} D · j` only by terms near the two ends of the summation
range.

## Main definitions

* `antidiagonalSum I J d s = ∑_{j ∈ J} d (s - j) j`, with the terms for `s - j ∉ I` left out.

## Main results

* `condExp_antidiagonalSum`: martingale differences.
* `sum_integral_norm_antidiagonalSum_sq_le`: `∑ₛ E ‖antidiagonalSum I J D s‖ ^ 2 ≤ ∑_{j ∈ J} 1 / b j * ∑ₜ c t ^ 2`.
* `norm_sum_antidiagonalSum_sub_prefixSum_le`: the distance between the partial sums.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped InnerProductSpace

namespace FunctionalLimit

/-- The terms `d t j` with `t + j = s`, `t ∈ I`, and `j ∈ J`. -/
def antidiagonalSum {E : Type*} [AddCommMonoid E] (I J : Finset ℤ) (d : ℤ → ℤ → E) (s : ℤ) : E :=
  ∑ j ∈ J, if s - j ∈ I then d (s - j) j else 0

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] {I J J₀ : Finset ℤ} {d : ℤ → ℤ → E}

theorem antidiagonalSum_sdiff_add (h : J₀ ⊆ J) (s : ℤ) :
    antidiagonalSum I (J \ J₀) d s + antidiagonalSum I J₀ d s = antidiagonalSum I J d s :=
  Finset.sum_sdiff h

/-- A sum over a window of `I` is a difference of two partial sums. -/
theorem sum_window_eq {a b : ℤ} (hab : a ≤ b) (x : ℤ → E) :
    ∑ t ∈ I with a ≤ t ∧ t < b, x t = prefixSum I x b - prefixSum I x a := by
  classical
  rw [eq_sub_iff_add_eq, prefixSum, prefixSum, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h)
      · exact ⟨h.1, h.2.2⟩
      · exact ⟨h.1, h.2.trans_le hab⟩
    · intro h
      by_cases hta : a ≤ t
      · exact .inl ⟨h.1, hta, h.2⟩
      · exact .inr ⟨h.1, not_le.1 hta⟩
  · rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

theorem norm_sum_window_le {a b : ℤ} {x : ℤ → E} {m : ℝ} (hm : ∀ t ∈ I, ‖x t‖ ≤ m) (hm0 : 0 ≤ m) :
    ‖∑ t ∈ I with a ≤ t ∧ t < b, x t‖ ≤ (b - a).toNat * m := by
  calc _ ≤ ∑ t ∈ I with a ≤ t ∧ t < b, m :=
        norm_sum_le_of_le _ fun t ht => hm t (Finset.mem_filter.1 ht).1
    _ = ((I.filter fun t => a ≤ t ∧ t < b).card : ℝ) * m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hm0
        rw [← Int.card_Ico]
        refine Nat.cast_le.2 (Finset.card_le_card fun t ht => ?_)
        exact Finset.mem_Ico.2 (Finset.mem_filter.1 ht).2

theorem norm_prefixSum_sub_le {a b : ℤ} {x : ℤ → E} {m : ℝ} (hm : ∀ t ∈ I, ‖x t‖ ≤ m) (hm0 : 0 ≤ m) :
    ‖prefixSum I x b - prefixSum I x a‖ ≤ |(b : ℝ) - a| * m := by
  have key : ∀ a b : ℤ, a ≤ b → ‖prefixSum I x b - prefixSum I x a‖ ≤ |(b : ℝ) - a| * m := by
    intro a b hab
    rw [← sum_window_eq hab]
    refine (norm_sum_window_le hm hm0).trans (le_of_eq ?_)
    have h1 : (((b - a).toNat : ℤ) : ℝ) = b - a := by
      rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
    rw [← h1, abs_of_nonneg (by rw [h1]; linarith)]
    norm_cast
  rcases le_total a b with h | h
  · exact key a b h
  · rw [norm_sub_rev, abs_sub_comm]; exact key b a h

/-- The sum of the regrouped array over `[0, k)`, lag by lag. -/
theorem sum_antidiagonalSum_eq (I J : Finset ℤ) (d : ℤ → ℤ → E) {k : ℤ} (hk : 0 ≤ k) :
    ∑ s ∈ Finset.Ico 0 k, antidiagonalSum I J d s =
      ∑ j ∈ J, (prefixSum I (fun t => d t j) (k - j) - prefixSum I (fun t => d t j) (-j)) := by
  simp only [antidiagonalSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_window_eq (by omega), ← Finset.sum_filter]
  refine Finset.sum_bij' (fun s _ => s - j) (fun t _ => t + j) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_Ico] at hs ⊢
    exact ⟨hs.2, by omega, by omega⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_Ico] at ht ⊢
    exact ⟨⟨by omega, by omega⟩, by simpa using ht.1⟩
  · intro s _; ring
  · intro t _; ring
  · intro s _; rfl

/-- **Partial sums before and after regrouping.** For the lags in `J₀` the difference is a sum of at most
`2 * |j|` terms, bounded by `m`; for the other lags it is at most three times the maximal partial
sum. -/
theorem norm_sum_antidiagonalSum_sub_prefixSum_le (hI : ∀ t ∈ I, 0 ≤ t) (hJ : J₀ ⊆ J) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ j ∈ J₀, ∀ t ∈ I, ‖d t j‖ ≤ m) {g : ℤ → ℝ}
    (hg : ∀ j k, ‖prefixSum I (fun t => d t j) k‖ ≤ g j) {k : ℤ} (hk : 0 ≤ k) :
    ‖∑ s ∈ Finset.Ico 0 k, antidiagonalSum I J d s - prefixSum I (fun t => ∑ j ∈ J, d t j) k‖ ≤
      (∑ j ∈ J₀, 2 * |(j : ℝ)|) * m + 3 * ∑ j ∈ J \ J₀, g j := by
  rw [sum_antidiagonalSum_eq I J d hk, prefixSum_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sdiff hJ, add_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j hj => ?_
    have h0 : prefixSum I (fun t => d t j) 0 = 0 := by
      rw [prefixSum, Finset.filter_false_of_mem fun t ht => not_lt.2 (hI t ht), Finset.sum_empty]
    have h1 := norm_prefixSum_sub_le (a := k) (b := k - j) (hm j hj) hm0
    have h2 := norm_prefixSum_sub_le (a := -j) (b := 0) (hm j hj) hm0
    rw [h0] at h2
    have e : prefixSum I (fun t => d t j) (k - j) - prefixSum I (fun t => d t j) (-j) -
        prefixSum I (fun t => d t j) k = (prefixSum I (fun t => d t j) (k - j) -
          prefixSum I (fun t => d t j) k) + (0 - prefixSum I (fun t => d t j) (-j)) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    rw [show (k : ℝ) - j - k = -j by ring, show (0 : ℝ) - -j = j by ring, abs_neg]; ring
  · rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun j _ => ?_
    refine (norm_sub_le _ _).trans ?_
    have := norm_sub_le (prefixSum I (fun t => d t j) (k - j)) (prefixSum I (fun t => d t j) (-j))
    linarith [hg j (k - j), hg j (-j), hg j k]

end Deterministic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {I : Finset ℤ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {b c : ℤ → ℝ} {X : ℤ → Ω → E} {D : ℤ → ℤ → Ω → E}

theorem memLp_antidiagonalSum (hX : IsMartingaleDecomp μ ℱ I b c X D) (J : Finset ℤ) (s : ℤ) :
    MemLp (fun ω => antidiagonalSum I J (fun t j => D t j ω) s) 2 μ := by
  refine memLp_finsetSum _ fun j _ => ?_
  by_cases h : s - j ∈ I
  · simpa only [h, ite_true] using (hX.isMartingaleDifference j).memLp _ h
  · simp only [h, ite_false]; exact MemLp.zero'

theorem stronglyMeasurable_antidiagonalSum (hX : IsMartingaleDecomp μ ℱ I b c X D) (J : Finset ℤ) (s : ℤ) :
    StronglyMeasurable[ℱ s] fun ω => antidiagonalSum I J (fun t j => D t j ω) s := by
  refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  by_cases h : s - j ∈ I
  · have h1 := (hX.isMartingaleDifference j).stronglyMeasurable _ h
    rw [sub_add_cancel] at h1
    simpa only [h, ite_true] using h1
  · simp only [h, ite_false]; exact stronglyMeasurable_const

/-- The regrouped array consists of martingale differences. -/
theorem condExp_antidiagonalSum (hX : IsMartingaleDecomp μ ℱ I b c X D) (J : Finset ℤ) (s : ℤ) :
    μ[fun ω => antidiagonalSum I J (fun t j => D t j ω) s | ℱ (s - 1)] =ᵐ[μ] 0 := by
  let f : ℤ → Ω → E := fun j ω => if s - j ∈ I then D (s - j) j ω else 0
  have hf : ∀ j ∈ J, Integrable (f j) μ := fun j _ => by
    by_cases h : s - j ∈ I
    · simpa only [f, h, ite_true] using ((hX.isMartingaleDifference j).memLp _ h).integrable one_le_two
    · simp only [f, h, ite_false]; exact integrable_zero _ _ _
  have e : (fun ω => antidiagonalSum I J (fun t j => D t j ω) s) = ∑ j ∈ J, f j := by
    ext ω; simp [antidiagonalSum, f]
  rw [e]
  refine (condExp_finsetSum hf _).trans ?_
  have h0 : ∀ j ∈ J, μ[f j | ℱ (s - 1)] =ᵐ[μ] 0 := fun j _ => by
    by_cases h : s - j ∈ I
    · have := (hX.isMartingaleDifference j).condExp_eq_zero _ h
      simpa only [f, h, ite_true, sub_add_cancel] using this
    · have e : f j = 0 := by ext ω; simp [f, h]
      rw [e, condExp_zero]
  filter_upwards [(Finset.eventually_all J).2 h0] with ω hω
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero hω

/-- The second moments of the regrouped array, summed over any finite set of times. -/
theorem sum_integral_norm_antidiagonalSum_sq_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb : ∀ j, 0 < b j)
    (J T : Finset ℤ) : ∑ s ∈ T, ∫ ω, ‖antidiagonalSum I J (fun t j => D t j ω) s‖ ^ 2 ∂μ ≤
      (∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, c t ^ 2 := by
  classical
  let m : ℤ → ℤ → ℝ := fun s j => if s - j ∈ I then ∫ ω, ‖D (s - j) j ω‖ ^ 2 ∂μ else 0
  have hB : 0 ≤ ∑ j ∈ J, (b j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (hb j)).le
  have h1 : ∀ s, ∫ ω, ‖antidiagonalSum I J (fun t j => D t j ω) s‖ ^ 2 ∂μ ≤
      (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * m s j := by
    intro s
    let a : ℤ → Ω → ℝ := fun j ω => ‖if s - j ∈ I then D (s - j) j ω else 0‖
    have hi : ∀ j ∈ J, Integrable (fun ω => b j * a j ω ^ 2) μ := fun j _ => by
      by_cases h : s - j ∈ I
      · simpa only [a, h, ite_true] using
          ((hX.isMartingaleDifference j).memLp _ h).norm.integrable_sq.const_mul (b j)
      · simp [a, h]
    have e : ∀ j ∈ J, ∫ ω, b j * a j ω ^ 2 ∂μ = b j * m s j := fun j _ => by
      rw [integral_const_mul]
      by_cases h : s - j ∈ I <;> simp [a, m, h]
    rw [← Finset.sum_congr rfl e, ← integral_finsetSum _ hi, ← integral_const_mul]
    refine integral_mono (memLp_antidiagonalSum hX J s).norm.integrable_sq
      ((integrable_finsetSum _ hi).const_mul _) fun ω => ?_
    beta_reduce
    calc _ ≤ (∑ j ∈ J, a j ω) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ _ := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => (inv_pos.2 (hb j)).le)
          (fun j _ => mul_nonneg (hb j).le (sq_nonneg _)) fun j _ => by
            rw [← mul_assoc, inv_mul_cancel₀ (hb j).ne', one_mul]
  have h2 : ∀ j, ∑ s ∈ T, m s j ≤ ∑ t ∈ I, ∫ ω, ‖D t j ω‖ ^ 2 ∂μ := by
    intro j
    simp only [m]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_image (f := fun t => ∫ ω, ‖D t j ω‖ ^ 2 ∂μ) (g := fun s => s - j)
      (fun _ _ _ _ h => by simpa using h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact (Finset.mem_filter.1 hs).2
  calc _ ≤ ∑ s ∈ T, (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * m s j := Finset.sum_le_sum fun s _ => h1 s
    _ = (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * ∑ s ∈ T, m s j := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * ∑ t ∈ I, ∫ ω, ‖D t j ω‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (h2 j) (hb j).le) hB
    _ = (∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, ∑ j ∈ J, b j * ∫ ω, ‖D t j ω‖ ^ 2 ∂μ := by
        rw [Finset.sum_comm (s := I)]
        simp_rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => hX.sum_le t ht J) hB

end FunctionalLimit
