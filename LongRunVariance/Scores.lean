/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Studentize

/-!
# Mean-zero scores, demeaning, and least squares

* `ShortRange.integral_eq_zero`: `ShortRange` implies that the scores have mean zero.
* `boundedInProb_demean`: subtracting the sample mean satisfies the condition of `Plugin` on estimated scores.
* `boundedInProb_ols`: so do the scores of a linear regression with residuals in place of errors.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

section
variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {X : ∀ n, ℤ → Ω n → E}

/-- Every score in a `ShortRange` array has mean zero. -/
theorem ShortRange.integral_eq_zero (hX : ShortRange l μ I c X) (n : ι) {t : ℤ}
    (ht : t ∈ I n) : ∫ ω, X n t ω ∂μ n = 0 := by
  obtain ⟨ℱ, b, S, D, hb, hbs, hc, hS, hD, -⟩ := hX
  have hD := hD n
  have h0 : ∀ j, ∫ ω, D n t j ω ∂μ n = 0 := fun j => by
    rw [← integral_condExp ((ℱ n).le (t + j - 1)), integral_congr_ae ((hD.isMartingaleDifference j).condExp_eq_zero t ht)]
    simp
  have hXi := (hD.memLp t ht).integrable one_le_two
  have hDi : ∀ j, MemLp (D n t j) 2 (μ n) := fun j => (hD.isMartingaleDifference j).memLp t ht
  have h1 : ∀ M : ℕ, ‖∫ ω, X n t ω ∂μ n‖ ≤
      √(∫ ω, ‖X n t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D n t j ω‖ ^ 2 ∂μ n) := fun M => by
    have hs : MemLp (fun ω => ∑ j ∈ Finset.Icc (-M : ℤ) M, D n t j ω) 2 (μ n) :=
      memLp_finsetSum _ fun j _ => hDi j
    have e : ∫ ω, X n t ω ∂μ n = ∫ ω, (X n t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D n t j ω) ∂μ n := by
      rw [integral_sub hXi (hs.integrable one_le_two), integral_finsetSum _ fun j _ =>
        (hDi j).integrable one_le_two]
      simp [h0]
    rw [e]
    exact (norm_integral_le_integral_norm _).trans (integral_norm_le_sqrt ((hD.memLp t ht).sub hs))
  have h2 := (hD.tendsto t ht).sqrt
  rw [Real.sqrt_zero] at h2
  exact norm_le_zero_iff.1 (ge_of_tendsto' h2 h1)

/-! ### Estimated scores -/

/-- Subtracting the sample mean satisfies the condition on estimated scores, under `ShortRange` alone. -/
theorem boundedInProb_demean (hX : ShortRange l μ I c X) :
    BoundedInProb μ (fun n ω => ((I n).card : ℝ) *
      ∑ t ∈ I n, ‖(X n t ω - ((I n).card : ℝ)⁻¹ • ∑ s ∈ I n, X n s ω) - X n t ω‖ ^ 2) l := by
  have h := hX.boundedInProb_sum.mono (Z' := fun n ω => ‖∑ s ∈ I n, X n s ω‖)
    (.of_forall fun n => .of_forall fun ω => (norm_norm _).le)
  refine (h.mul h).mono (.of_forall fun n => .of_forall fun ω => ?_)
  refine le_of_eq (congrArg _ ?_)
  simp only [sub_sub_cancel_left, norm_neg, norm_smul, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (I n).card with h | h
  · rw [Finset.card_eq_zero] at h; simp [h]
  · have : ((I n).card : ℝ) ≠ 0 := by positivity
    simp only [norm_inv, Real.norm_natCast]; field_simp

/-- **Least squares.** The scores `u t • x t / √n` with residuals in place of errors satisfy the condition
on estimated scores if `n⁻¹ ∑ₜ ‖x t‖ ^ 4 = O_p(1)` and `√n * ‖b - β‖ = O_p(1)`. -/
theorem boundedInProb_ols {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {x : ℤ → Ω → F} {y : ℤ → Ω → ℝ} {β : F} {b : ℕ → Ω → F}
    (hx : BoundedInProb (fun _ : ℕ => P)
      (fun n ω => (n : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), ‖x t ω‖ ^ 4) atTop)
    (hb : BoundedInProb (fun _ : ℕ => P) (fun n ω => √(n : ℝ) * ‖b n ω - β‖) atTop) :
    BoundedInProb (fun _ : ℕ => P) (fun n ω => (n : ℝ) * ∑ t ∈ Finset.Ico 0 (n : ℤ),
      ‖(√(n : ℝ))⁻¹ • (y t ω - ⟪x t ω, b n ω⟫_ℝ) • x t ω -
        (√(n : ℝ))⁻¹ • (y t ω - ⟪x t ω, β⟫_ℝ) • x t ω‖ ^ 2) atTop := by
  refine boundedInProb_of_lipschitz (L := fun n t ω => (√(n : ℝ))⁻¹ * ‖x t ω‖ ^ 2)
    (.of_forall fun n => Nat.cast_nonneg n) (hx.mono (.of_forall fun n => .of_forall fun ω => ?_)) hb ?_
  · refine le_of_eq (congrArg _ ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  · refine (tendsto_const_nhds (x := (0 : ℝ≥0∞))).congr fun n => ?_
    rw [eq_comm, ← measure_empty (μ := P)]
    congr 1
    refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun t _ => ?_
    rw [← smul_sub, ← sub_smul, sub_sub_sub_cancel_left, ← inner_sub_right, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (√(n : ℝ))⁻¹), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := norm_inner_le_norm (𝕜 := ℝ) (x t ω) (β - b n ω)
    rw [norm_sub_rev β] at this
    nlinarith [norm_nonneg (x t ω)]
end

end LongRunVariance
