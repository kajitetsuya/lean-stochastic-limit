/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.MartingaleArray

/-!
# Arrays that decompose into martingale differences

The dependence condition of this library. A row `X t`, `t ∈ I`, of a square-integrable array is a sum
`X t = ∑ⱼ D t j` over `j : ℤ` of variables such that, for each fixed `j`, the variables `D t j` are
martingale differences in `t` (`D t j` is measurable at time `t + j` and centered given time
`t + j - 1`). The sizes satisfy `∑ⱼ b j * E ‖D t j‖ ^ 2 ≤ c t ^ 2` for fixed weights with
`∑ⱼ 1 / b j < ∞`. With `D t j = E[X t | ℱ (t + j)] - E[X t | ℱ (t + j - 1)]` this covers mixingales
of size `-1/2` (McLeish) and Hannan's condition `∑ⱼ ‖P₀ X j‖₂ < ∞`; for linear processes `D t (-j)` is
the `j`-th term.

## Main results

* `IsMartingaleDecomp.integral_gramSum_sub_le`: the second moment of `∑ₜ u t ⊗ (X t - ∑_{j ∈ J} D t j)` is at
  most `2 * ∑_{j ∉ J} 1 / b j * ∑ₜ ‖u t‖ ^ 2 * c t ^ 2`.
* `IsMartingaleDecomp.integral_norm_weightedForm_le`: a bound for the first moment of a weighted form, in
  which every term is small when the weights are small near the diagonal and in the weighted
  Hilbert-Schmidt norm.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace LongRunVariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {I : Finset ℤ} {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `X t = ∑ⱼ D t j` in `L²` for `t ∈ I`, with martingale differences `D · j` for each `j`, and
`∑ⱼ b j * E ‖D t j‖ ^ 2 ≤ c t ^ 2`. -/
structure IsMartingaleDecomp (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (I : Finset ℤ) (b c : ℤ → ℝ)
    (X : ℤ → Ω → E) (D : ℤ → ℤ → Ω → E) : Prop where
  memLp : ∀ t ∈ I, MemLp (X t) 2 μ
  isMartingaleDifference : ∀ j, IsMartingaleDifference μ ℱ I j fun t => D t j
  sum_le : ∀ t ∈ I, ∀ J : Finset ℤ, ∑ j ∈ J, b j * ∫ ω, ‖D t j ω‖ ^ 2 ∂μ ≤ c t ^ 2
  tendsto : ∀ t ∈ I, Tendsto (fun M : ℕ => ∫ ω, ‖X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω‖ ^ 2 ∂μ)
    atTop (𝓝 0)

theorem gramSum_le_sum_mul_sum {α : Type*} (I : Finset α) (u : α → H) (x : α → E) :
    gramSum I u x ≤ (∑ t ∈ I, ‖u t‖ ^ 2) * ∑ t ∈ I, ‖x t‖ ^ 2 := by
  calc gramSum I u x ≤ ∑ t ∈ I, ∑ s ∈ I, (‖u t‖ * ‖x t‖) * (‖u s‖ * ‖x s‖) := by
        refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        calc _ ≤ (‖u t‖ * ‖u s‖) * (‖x t‖ * ‖x s‖) :=
              mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _) (abs_nonneg _)
                (by positivity)
          _ = _ := by ring
    _ = (∑ t ∈ I, ‖u t‖ * ‖x t‖) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem tendsto_Icc_atTop : Tendsto (fun M : ℕ => Finset.Icc (-M : ℤ) M) atTop atTop := by
  refine tendsto_atTop_finset_of_monotone (fun a b h => Finset.Icc_subset_Icc (by omega) (by omega))
    fun x => ⟨x.natAbs, by rw [Finset.mem_Icc]; omega⟩

namespace IsMartingaleDecomp

variable {b c : ℤ → ℝ} {X : ℤ → Ω → E} {D : ℤ → ℤ → Ω → E} {Y : ℤ → Ω → F} {D' : ℤ → ℤ → Ω → F}

theorem partial_memLp (hX : IsMartingaleDecomp μ ℱ I b c X D) (J : Finset ℤ) :
    ∀ t ∈ I, MemLp (fun ω => ∑ j ∈ J, D t j ω) 2 μ :=
  fun t ht => memLp_finsetSum _ fun j _ => (hX.isMartingaleDifference j).memLp t ht

theorem integral_gramSum_partial_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb : ∀ j, 0 < b j) (u : ℤ → H)
    (J : Finset ℤ) :
    ∫ ω, gramSum I u (fun t => ∑ j ∈ J, D t j ω) ∂μ ≤
      (∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, ‖u t‖ ^ 2 * c t ^ 2 := by
  have h1 : ∀ j, Integrable (fun ω => gramSum I u fun t => D t j ω) μ := fun j =>
    integrable_gramSum u (hX.isMartingaleDifference j).memLp
  calc _ ≤ ∫ ω, (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * gramSum I u (fun t => D t j ω) ∂μ :=
        integral_mono (integrable_gramSum u (hX.partial_memLp J))
          ((integrable_finsetSum _ fun j _ => (h1 j).const_mul _).const_mul _)
          fun ω => gramSum_sum_le I u J (fun j _ => hb j) fun j t => D t j ω
    _ = (∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, ‖u t‖ ^ 2 * ∑ j ∈ J, b j * ∫ ω, ‖D t j ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => (h1 j).const_mul _]
        simp_rw [integral_const_mul, (hX.isMartingaleDifference _).integral_gramSum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hX.sum_le t ht J) (sq_nonneg _)) ?_
        exact Finset.sum_nonneg fun j _ => (inv_pos.2 (hb j)).le

theorem integral_gramSum_sub_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb : ∀ j, 0 < b j)
    (hbs : Summable fun j => (b j)⁻¹) (u : ℤ → H) (J : Finset ℤ) :
    ∫ ω, gramSum I u (fun t => X t ω - ∑ j ∈ J, D t j ω) ∂μ ≤
      2 * (∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, ‖u t‖ ^ 2 * c t ^ 2 := by
  set R := ∑ t ∈ I, ‖u t‖ ^ 2 * c t ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : Tendsto (fun M : ℕ => 2 * ((∑ t ∈ I, ‖u t‖ ^ 2) *
      ∑ t ∈ I, ∫ ω, ‖X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω‖ ^ 2 ∂μ) +
      2 * ((∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹) * R)) atTop
      (𝓝 (2 * ((∑ t ∈ I, ‖u t‖ ^ 2) * ∑ t ∈ I, 0) + 2 * ((∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹) * R))) :=
    (((tendsto_finsetSum _ fun t ht => hX.tendsto t ht).const_mul _).const_mul _).add_const _
  simp only [Finset.sum_const_zero, mul_zero, zero_add, ← mul_assoc] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [tendsto_Icc_atTop.eventually_ge_atTop J] with M hM
  have m1 : ∀ t ∈ I, MemLp (fun ω => X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω) 2 μ :=
    fun t ht => (hX.memLp t ht).sub (hX.partial_memLp _ t ht)
  have m2 := hX.partial_memLp (Finset.Icc (-M : ℤ) M \ J)
  have e : ∀ ω t, X t ω - ∑ j ∈ J, D t j ω = (X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω) +
      ∑ j ∈ Finset.Icc (-M : ℤ) M \ J, D t j ω := fun ω t => by
    rw [← Finset.sum_sdiff hM]; abel
  simp_rw [e]
  have i1 := integrable_gramSum u m1
  have i2 := integrable_gramSum u m2
  have i3 : ∀ t ∈ I, Integrable (fun ω => ‖X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω‖ ^ 2) μ :=
    fun t ht => (m1 t ht).norm.integrable_sq
  calc _ ≤ ∫ ω, (2 * gramSum I u (fun t => X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω) +
        2 * gramSum I u (fun t => ∑ j ∈ Finset.Icc (-M : ℤ) M \ J, D t j ω)) ∂μ :=
        integral_mono (integrable_gramSum u fun t ht => (m1 t ht).add (m2 t ht))
          ((i1.const_mul 2).add (i2.const_mul 2)) fun ω => gramSum_add_le I u _ _
    _ = 2 * ∫ ω, gramSum I u (fun t => X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω) ∂μ +
        2 * ∫ ω, gramSum I u (fun t => ∑ j ∈ Finset.Icc (-M : ℤ) M \ J, D t j ω) ∂μ := by
        rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        simp only [mul_assoc]
        gcongr ?_ + ?_
        · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          refine (integral_mono i1 ((integrable_finsetSum _ i3).const_mul _)
            fun ω => gramSum_le_sum_mul_sum I u _).trans (le_of_eq ?_)
          rw [integral_const_mul, integral_finsetSum _ i3]
        · refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          refine (hX.integral_gramSum_partial_le hb u _).trans (mul_le_mul_of_nonneg_right ?_ hR)
          have := Finset.sum_sdiff (f := fun j => (b j)⁻¹) hM
          have h3 := hbs.sum_le_tsum (Finset.Icc (-M : ℤ) M) fun j _ => (inv_pos.2 (hb j)).le
          linarith

theorem integral_gramSum_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb : ∀ j, 0 < b j)
    (hbs : Summable fun j => (b j)⁻¹) (u : ℤ → H) :
    ∫ ω, gramSum I u (fun t => X t ω) ∂μ ≤ 2 * (∑' j, (b j)⁻¹) * ∑ t ∈ I, ‖u t‖ ^ 2 * c t ^ 2 := by
  simpa using hX.integral_gramSum_sub_le hb hbs u ∅

theorem sum_mul_le {u : ℤ → H} {C S : ℝ} (hu : ∀ t ∈ I, ‖u t‖ ^ 2 ≤ C) (hC : 0 ≤ C)
    (hS : ∑ t ∈ I, c t ^ 2 ≤ S) : ∑ t ∈ I, ‖u t‖ ^ 2 * c t ^ 2 ≤ C * S := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS hC)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hu t ht) (sq_nonneg _)

theorem integral_norm_sq_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb1 : ∀ j, 1 ≤ b j) {t : ℤ}
    (ht : t ∈ I) (j : ℤ) : ∫ ω, ‖D t j ω‖ ^ 2 ∂μ ≤ c t ^ 2 := by
  have := hX.sum_le t ht {j}
  rw [Finset.sum_singleton] at this
  nlinarith [hb1 j, (integral_nonneg fun ω => sq_nonneg ‖D t j ω‖ : 0 ≤ ∫ ω, ‖D t j ω‖ ^ 2 ∂μ)]

/-- Reduction of a weighted form to finitely many martingale difference families. The error is small
when `J` captures most of `∑ⱼ 1 / b j`. -/
theorem integral_norm_weightedForm_sub_le (hX : IsMartingaleDecomp μ ℱ I b c X D)
    (hY : IsMartingaleDecomp μ ℱ I b c Y D') (hb : ∀ j, 0 < b j) (hbs : Summable fun j => (b j)⁻¹)
    {w : ℤ → ℤ → ℝ} {C S : ℝ} (hw : SchurBound I w C) (hC : 0 ≤ C) (hS : ∑ t ∈ I, c t ^ 2 ≤ S)
    (B : E →L[ℝ] F →L[ℝ] G) (J : Finset ℤ) :
    ∫ ω, ‖weightedForm I w B (fun t => X t ω) (fun t => Y t ω) -
        ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω)‖ ∂μ ≤
      2 * ‖B‖ * (√(2 * (∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹) * (C * S)) *
        √(2 * (∑' j, (b j)⁻¹) * (C * S))) := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := hw
  have e : ∀ ω, weightedForm I w B (fun t => X t ω) (fun t => Y t ω) -
        ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω) =
      weightedForm I w B (fun t => X t ω - ∑ j ∈ J, D t j ω) (fun t => Y t ω) +
      weightedForm I w B (fun t => ∑ j ∈ J, D t j ω) (fun t => Y t ω - ∑ j ∈ J, D' t j ω) := by
    intro ω
    have e1 : ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω) =
        weightedForm I w B (fun t => ∑ j ∈ J, D t j ω) (fun t => ∑ j ∈ J, D' t j ω) := by
      simp only [weightedForm, map_sum, _root_.sum_apply, Finset.smul_sum]
      calc _ = ∑ i ∈ J, ∑ t ∈ I, ∑ s ∈ I, ∑ j ∈ J, w t s • B (D t i ω) (D' s j ω) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = ∑ t ∈ I, ∑ s ∈ I, ∑ i ∈ J, ∑ j ∈ J, w t s • B (D t i ω) (D' s j ω) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => Finset.sum_comm
    rw [e1]
    simp only [weightedForm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [map_sub, _root_.sub_apply, smul_sub]
    abel
  have nn : ∀ j, 0 ≤ (b j)⁻¹ := fun j => (inv_pos.2 (hb j)).le
  have hT : 0 ≤ ∑' j, (b j)⁻¹ := tsum_nonneg nn
  have hτ : 0 ≤ ∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹ := sub_nonneg.2 (hbs.sum_le_tsum J fun j _ => nn j)
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hS
  have mX : ∀ t ∈ I, MemLp (fun ω => X t ω - ∑ j ∈ J, D t j ω) 2 μ :=
    fun t ht => (hX.memLp t ht).sub (hX.partial_memLp J t ht)
  have mY : ∀ t ∈ I, MemLp (fun ω => Y t ω - ∑ j ∈ J, D' t j ω) 2 μ :=
    fun t ht => (hY.memLp t ht).sub (hY.partial_memLp J t ht)
  simp_rw [e]
  refine (integral_norm_add_le (integrable_weightedForm w B mX hY.memLp)
    (integrable_weightedForm w B (hX.partial_memLp J) mY)).trans ?_
  have b1 := integral_norm_weightedForm_le h B mX hY.memLp
  have b2 := integral_norm_weightedForm_le h B (hX.partial_memLp J) mY
  have c1 := Real.sqrt_le_sqrt ((hX.integral_gramSum_sub_le hb hbs u J).trans
    (mul_le_mul_of_nonneg_left (sum_mul_le hu hC hS) (by positivity)))
  have c2 := Real.sqrt_le_sqrt ((hY.integral_gramSum_le hb hbs v).trans
    (mul_le_mul_of_nonneg_left (sum_mul_le hv hC hS) (by positivity)))
  have c3 := Real.sqrt_le_sqrt ((hY.integral_gramSum_sub_le hb hbs v J).trans
    (mul_le_mul_of_nonneg_left (sum_mul_le hv hC hS) (by positivity)))
  have c4 : √(∫ ω, gramSum I u (fun t => ∑ j ∈ J, D t j ω) ∂μ) ≤ √(2 * (∑' j, (b j)⁻¹) * (C * S)) := by
    refine Real.sqrt_le_sqrt ((hX.integral_gramSum_partial_le hb u J).trans ?_)
    refine mul_le_mul ?_ (sum_mul_le hu hC hS) (Finset.sum_nonneg fun _ _ => by positivity)
      (by positivity)
    linarith
  have d1 := mul_le_mul_of_nonneg_left (mul_le_mul c1 c2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    B.opNorm_nonneg
  have d2 := mul_le_mul_of_nonneg_left (mul_le_mul c4 c3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    B.opNorm_nonneg
  linarith

/-- **Bound for the first moment of a weighted form.** `ρ` bounds the weights at the lags `j - i` with
`i, j ∈ J`, `K` is a truncation level, `η` bounds the second moments above it, and `δ` bounds the
squared weighted Hilbert-Schmidt norm of the weights. -/
theorem integral_norm_weightedForm_le (hX : IsMartingaleDecomp μ ℱ I b c X D)
    (hY : IsMartingaleDecomp μ ℱ I b c Y D') (hb1 : ∀ j, 1 ≤ b j) (hbs : Summable fun j => (b j)⁻¹)
    {w : ℤ → ℤ → ℝ} {C S K η δ ρ : ℝ} (hw : SchurBound I w C) (hC : 0 ≤ C)
    (hS : ∑ t ∈ I, c t ^ 2 ≤ S) (B : E →L[ℝ] F →L[ℝ] G) (J : Finset ℤ) (hc : ∀ t, 0 ≤ c t)
    (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ)
    (hXη : ∀ j ∈ J, ∑ t ∈ I, ∫ ω in {ω | K * c t < ‖D t j ω‖}, ‖D t j ω‖ ^ 2 ∂μ ≤ η)
    (hYη : ∀ j ∈ J, ∑ t ∈ I, ∫ ω in {ω | K * c t < ‖D' t j ω‖}, ‖D' t j ω‖ ^ 2 ∂μ ≤ η)
    (hρ : ∀ i ∈ J, ∀ j ∈ J, ∀ t ∈ I, ∀ s ∈ I, t + i = s + j → |w t s| ≤ ρ)
    (hδ : ∑ t ∈ I, ∑ s ∈ I, w t s ^ 2 * c t ^ 2 * c s ^ 2 ≤ δ) :
    ∫ ω, ‖weightedForm I w B (fun t => X t ω) (fun t => Y t ω)‖ ∂μ ≤
      2 * ‖B‖ * (√(2 * (∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹) * (C * S)) *
        √(2 * (∑' j, (b j)⁻¹) * (C * S))) +
      (J.card : ℝ) ^ 2 * (‖B‖ * (ρ * S) +
        ‖B‖ * (2 * √(40 * K ^ 2 * δ) + √(2 * C * (4 * η)) * √(2 * C * S) +
          √(2 * C * (10 * S)) * √(2 * C * (4 * η)))) := by
  have hb : ∀ j, 0 < b j := fun j => one_pos.trans_le (hb1 j)
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hS
  have sX : ∀ j, ∑ t ∈ I, ∫ ω, ‖D t j ω‖ ^ 2 ∂μ ≤ S := fun j =>
    (Finset.sum_le_sum fun t ht => hX.integral_norm_sq_le hb1 ht j).trans hS
  have sY : ∀ j, ∑ t ∈ I, ∫ ω, ‖D' t j ω‖ ^ 2 ∂μ ≤ S := fun j =>
    (Finset.sum_le_sum fun t ht => hY.integral_norm_sq_le hb1 ht j).trans hS
  have iD : ∀ (w : ℤ → ℤ → ℝ) i j, Integrable (fun ω => weightedForm I w B (fun t => D t i ω)
      (fun t => D' t j ω)) μ := fun w i j =>
    integrable_weightedForm w B (hX.isMartingaleDifference i).memLp (hY.isMartingaleDifference j).memLp
  have pair : ∀ i ∈ J, ∀ j ∈ J, ∫ ω, ‖weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω)‖ ∂μ ≤
      ‖B‖ * (ρ * S) + ‖B‖ * (2 * √(40 * K ^ 2 * δ) + √(2 * C * (4 * η)) * √(2 * C * S) +
          √(2 * C * (10 * S)) * √(2 * C * (4 * η))) := by
    intro i hi j hj
    have e : ∀ ω, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω) =
        weightedForm I (fun t s => if t + i = s + j then w t s else 0) B (fun t => D t i ω)
          (fun t => D' t j ω) +
        weightedForm I (fun t s => if t + i = s + j then 0 else w t s) B (fun t => D t i ω)
          (fun t => D' t j ω) := by
      intro ω
      simp only [weightedForm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      by_cases h : t + i = s + j <;> simp [h]
    simp_rw [e]
    refine (integral_norm_add_le (iD _ i j) (iD _ i j)).trans (add_le_add ?_ ?_)
    · refine ((hX.isMartingaleDifference i).integral_norm_weightedForm_le (hY.isMartingaleDifference j)
        (SchurBound.diagonal i j (hρ i hi j hj) hρ0) hρ0 B (sX i) (sY j)).trans (le_of_eq ?_)
      rw [Real.mul_self_sqrt (mul_nonneg hρ0 hS0)]
    · exact (hX.isMartingaleDifference i).integral_norm_offDiagonal_le (hY.isMartingaleDifference j) hw hC B hc hK
        (fun t ht => hX.integral_norm_sq_le hb1 ht i) (fun t ht => hY.integral_norm_sq_le hb1 ht j)
        hS (hXη i hi) (hYη j hj) hδ
  have h1 := hX.integral_norm_weightedForm_sub_le hY hb hbs hw hC hS B J
  have iS : Integrable (fun ω => ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω)
      (fun t => D' t j ω)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iD w i j
  have h2 : ∫ ω, ‖∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω)‖ ∂μ ≤
      (J.card : ℝ) ^ 2 * (‖B‖ * (ρ * S) + ‖B‖ * (2 * √(40 * K ^ 2 * δ) +
        √(2 * C * (4 * η)) * √(2 * C * S) + √(2 * C * (10 * S)) * √(2 * C * (4 * η)))) := by
    refine (integral_norm_sum_le J fun i _ => integrable_finsetSum _ fun j _ => iD w i j).trans ?_
    calc _ ≤ ∑ i ∈ J, ∑ j ∈ J, ∫ ω, ‖weightedForm I w B (fun t => D t i ω)
          (fun t => D' t j ω)‖ ∂μ :=
          Finset.sum_le_sum fun i _ => integral_norm_sum_le J fun j _ => iD w i j
      _ ≤ _ := (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => pair i hi j hj).trans
          (le_of_eq (by simp only [Finset.sum_const, nsmul_eq_mul]; ring))
  have h3 := integral_norm_add_le ((integrable_weightedForm w B hX.memLp hY.memLp).sub iS) iS
  simp only [Pi.sub_apply, sub_add_cancel] at h3
  linarith

/-- **Bound for the mean of a weighted form.** Only the weights near the diagonal matter. -/
theorem norm_integral_weightedForm_le (hX : IsMartingaleDecomp μ ℱ I b c X D)
    (hY : IsMartingaleDecomp μ ℱ I b c Y D') (hb1 : ∀ j, 1 ≤ b j) (hbs : Summable fun j => (b j)⁻¹)
    {w : ℤ → ℤ → ℝ} {C S ρ : ℝ} (hw : SchurBound I w C) (hC : 0 ≤ C)
    (hS : ∑ t ∈ I, c t ^ 2 ≤ S) (B : E →L[ℝ] F →L[ℝ] G) (J : Finset ℤ) (hρ0 : 0 ≤ ρ)
    (hρ : ∀ i ∈ J, ∀ j ∈ J, ∀ t ∈ I, ∀ s ∈ I, t + i = s + j → |w t s| ≤ ρ) :
    ‖∫ ω, weightedForm I w B (fun t => X t ω) (fun t => Y t ω) ∂μ‖ ≤
      2 * ‖B‖ * (√(2 * (∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹) * (C * S)) *
        √(2 * (∑' j, (b j)⁻¹) * (C * S))) + (J.card : ℝ) ^ 2 * (‖B‖ * (ρ * S)) := by
  have hb : ∀ j, 0 < b j := fun j => one_pos.trans_le (hb1 j)
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hS
  have sX : ∀ j, ∑ t ∈ I, ∫ ω, ‖D t j ω‖ ^ 2 ∂μ ≤ S := fun j =>
    (Finset.sum_le_sum fun t ht => hX.integral_norm_sq_le hb1 ht j).trans hS
  have sY : ∀ j, ∑ t ∈ I, ∫ ω, ‖D' t j ω‖ ^ 2 ∂μ ≤ S := fun j =>
    (Finset.sum_le_sum fun t ht => hY.integral_norm_sq_le hb1 ht j).trans hS
  have iD : ∀ (w : ℤ → ℤ → ℝ) i j, Integrable (fun ω => weightedForm I w B (fun t => D t i ω)
      (fun t => D' t j ω)) μ := fun w i j =>
    integrable_weightedForm w B (hX.isMartingaleDifference i).memLp (hY.isMartingaleDifference j).memLp
  have pair : ∀ i ∈ J, ∀ j ∈ J, ‖∫ ω, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω) ∂μ‖ ≤
      ‖B‖ * (ρ * S) := by
    intro i hi j hj
    have e : ∫ ω, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω) ∂μ =
        ∫ ω, weightedForm I (fun t s => if t + i = s + j then w t s else 0) B (fun t => D t i ω)
          (fun t => D' t j ω) ∂μ := by
      rw [integral_weightedForm _ B (hX.isMartingaleDifference i).memLp (hY.isMartingaleDifference j).memLp,
        integral_weightedForm _ B (hX.isMartingaleDifference i).memLp (hY.isMartingaleDifference j).memLp]
      refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun s hs => ?_
      by_cases h : t + i = s + j
      · simp [h]
      · rw [(hX.isMartingaleDifference i).integral_bilin_eq_zero_of_ne (hY.isMartingaleDifference j) B ht hs h]; simp
    rw [e]
    refine (norm_integral_le_integral_norm _).trans (((hX.isMartingaleDifference i).integral_norm_weightedForm_le
      (hY.isMartingaleDifference j) (SchurBound.diagonal i j (hρ i hi j hj) hρ0) hρ0 B (sX i) (sY j)).trans
      (le_of_eq ?_))
    rw [Real.mul_self_sqrt (mul_nonneg hρ0 hS0)]
  have h1 := hX.integral_norm_weightedForm_sub_le hY hb hbs hw hC hS B J
  have iS : Integrable (fun ω => ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω)
      (fun t => D' t j ω)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iD w i j
  have h2 : ‖∫ ω, ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω) ∂μ‖ ≤
      (J.card : ℝ) ^ 2 * (‖B‖ * (ρ * S)) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iD w i j]
    calc _ ≤ ∑ i ∈ J, ∑ j ∈ J, ‖B‖ * (ρ * S) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [integral_finsetSum _ fun j _ => iD w i j]
          exact norm_sum_le_of_le _ fun j hj => pair i hi j hj
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring
  have i0 := integrable_weightedForm w B hX.memLp hY.memLp
  have h3 : ∫ ω, weightedForm I w B (fun t => X t ω) (fun t => Y t ω) ∂μ =
      ∫ ω, (weightedForm I w B (fun t => X t ω) (fun t => Y t ω) -
        ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω)) ∂μ +
      ∫ ω, ∑ i ∈ J, ∑ j ∈ J, weightedForm I w B (fun t => D t i ω) (fun t => D' t j ω) ∂μ := by
    rw [integral_sub i0 iS, sub_add_cancel]
  rw [h3]
  exact (norm_add_le _ _).trans (add_le_add ((norm_integral_le_integral_norm _).trans h1) h2)

end IsMartingaleDecomp

end LongRunVariance
