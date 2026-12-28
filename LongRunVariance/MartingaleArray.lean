/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Schur
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Process.Filtration

/-!
# Bilinear forms in martingale differences

Square-integrable martingale differences with values in Hilbert spaces, along a filtration indexed by
`ℤ` and with a time shift: `A t` is measurable at time `t + i`. The off-diagonal part of a weighted
form `∑ₜ ∑ₛ w t s • B (A t) (Y s)` in two such families is again a sum of martingale differences, so its
second moment is at most a multiple of `∑ₜ ∑ₛ w t s ^ 2 * a t ^ 2 * E ‖Y s‖ ^ 2` when `‖A t‖ ≤ a t`.

## Main results

* `IsMartingaleDifference.integral_gramSum`: `E gramSum I u A = ∑ₜ ‖u t‖ ^ 2 * E ‖A t‖ ^ 2`.
* `IsMartingaleDifference.integral_norm_sq_lower_le`: the second moment of the part with `s + j < t + i`.
* `IsMartingaleDifference.exists_truncation`: a martingale difference is a bounded one plus a small one.
* `IsMartingaleDifference.integral_norm_offDiagonal_le`: the first moment of the off-diagonal part.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

section Integrals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {α E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cauchy-Schwarz for integrals of products of square roots. -/
theorem integral_sqrt_mul_sqrt_le {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) :
    ∫ ω, √(f ω) * √(g ω) ∂μ ≤ √(∫ ω, f ω ∂μ) * √(∫ ω, g ω ∂μ) := by
  have h2 : ENNReal.ofReal 2 = 2 := by norm_num
  have hm : ∀ {f : Ω → ℝ}, Integrable f μ → (∀ ω, 0 ≤ f ω) →
      MemLp (fun ω => √(f ω)) (ENNReal.ofReal 2) μ := by
    intro f hf hf0
    rw [h2, memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hf.aestronglyMeasurable)]
    exact hf.congr (.of_forall fun ω => (Real.sq_sqrt (hf0 ω)).symm)
  have := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (.of_forall fun ω => Real.sqrt_nonneg (f ω)) (.of_forall fun ω => Real.sqrt_nonneg (g ω))
    (hm hf hf0) (hm hg hg0)
  refine this.trans (le_of_eq ?_)
  simp only [Real.rpow_two, Real.sq_sqrt (hf0 _), Real.sq_sqrt (hg0 _), ← Real.sqrt_eq_rpow]

theorem integrable_inner_of_memLp {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => ⟪f ω, g ω⟫_ℝ) μ :=
  memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1 hf hg)

theorem integrable_gramSum {I : Finset α} (u : α → H) {X : α → Ω → E} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) :
    Integrable (fun ω => gramSum I u fun t => X t ω) μ :=
  integrable_finsetSum _ fun t ht => integrable_finsetSum _ fun s hs =>
    (integrable_inner_of_memLp (hX t ht) (hX s hs)).const_mul _

theorem integral_gramSum {I : Finset α} (u : α → H) {X : α → Ω → E} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) :
    ∫ ω, gramSum I u (fun t => X t ω) ∂μ =
      ∑ t ∈ I, ∑ s ∈ I, ⟪u t, u s⟫_ℝ * ∫ ω, ⟪X t ω, X s ω⟫_ℝ ∂μ := by
  simp only [gramSum]
  rw [integral_finsetSum _ fun t ht => integrable_finsetSum _ fun s hs =>
    (integrable_inner_of_memLp (hX t ht) (hX s hs)).const_mul _]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [integral_finsetSum _ fun s hs => (integrable_inner_of_memLp (hX t ht) (hX s hs)).const_mul _]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

theorem integrable_weightedForm {I : Finset α} (w : α → α → ℝ) (B : E →L[ℝ] F →L[ℝ] G)
    {X : α → Ω → E} {Y : α → Ω → F} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) (hY : ∀ t ∈ I, MemLp (Y t) 2 μ) :
    Integrable (fun ω => weightedForm I w B (fun t => X t ω) fun t => Y t ω) μ :=
  integrable_finsetSum _ fun t ht => integrable_finsetSum _ fun s hs =>
    (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX t ht) (hY s hs))).smul (w t s)

theorem integral_weightedForm {I : Finset α} (w : α → α → ℝ) (B : E →L[ℝ] F →L[ℝ] G)
    {X : α → Ω → E} {Y : α → Ω → F} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) (hY : ∀ t ∈ I, MemLp (Y t) 2 μ) :
    ∫ ω, weightedForm I w B (fun t => X t ω) (fun t => Y t ω) ∂μ =
      ∑ t ∈ I, ∑ s ∈ I, w t s • ∫ ω, B (X t ω) (Y s ω) ∂μ := by
  have iB : ∀ t ∈ I, ∀ s ∈ I, Integrable (fun ω => w t s • B (X t ω) (Y s ω)) μ := fun t ht s hs =>
    (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX t ht) (hY s hs))).smul (w t s)
  simp only [weightedForm]
  rw [integral_finsetSum _ fun t ht => integrable_finsetSum _ fun s hs => iB t ht s hs]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [integral_finsetSum _ fun s hs => iB t ht s hs]
  exact Finset.sum_congr rfl fun s _ => integral_smul _ _

/-- First moment of a weighted form with a Schur bound, in terms of second moments. -/
theorem integral_norm_weightedForm_le {I : Finset α} {w : α → α → ℝ} {u v : α → H}
    (hw : ∀ t ∈ I, ∀ s ∈ I, w t s = ⟪u t, v s⟫_ℝ) (B : E →L[ℝ] F →L[ℝ] G)
    {X : α → Ω → E} {Y : α → Ω → F} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) (hY : ∀ t ∈ I, MemLp (Y t) 2 μ) :
    ∫ ω, ‖weightedForm I w B (fun t => X t ω) fun t => Y t ω‖ ∂μ ≤
      ‖B‖ * (√(∫ ω, gramSum I u (fun t => X t ω) ∂μ) * √(∫ ω, gramSum I v (fun t => Y t ω) ∂μ)) := by
  have h1 := integrable_gramSum u hX
  have h2 := integrable_gramSum v hY
  have h3 : Integrable (fun ω => √(gramSum I u fun t => X t ω) * √(gramSum I v fun t => Y t ω)) μ := by
    refine Integrable.mono' (h1.add h2) ((Real.continuous_sqrt.comp_aestronglyMeasurable
      h1.aestronglyMeasurable).mul (Real.continuous_sqrt.comp_aestronglyMeasurable
      h2.aestronglyMeasurable)) (.of_forall fun ω => ?_)
    have e1 := Real.sq_sqrt (gramSum_nonneg I u fun t => X t ω)
    have e2 := Real.sq_sqrt (gramSum_nonneg I v fun t => Y t ω)
    rw [Real.norm_of_nonneg (by positivity), Pi.add_apply]
    nlinarith [sq_nonneg (√(gramSum I u fun t => X t ω) - √(gramSum I v fun t => Y t ω)),
      gramSum_nonneg I u fun t => X t ω, gramSum_nonneg I v fun t => Y t ω]
  calc _ ≤ ∫ ω, ‖B‖ * (√(gramSum I u fun t => X t ω) * √(gramSum I v fun t => Y t ω)) ∂μ :=
        integral_mono (integrable_weightedForm w B hX hY).norm (h3.const_mul _)
          fun ω => norm_weightedForm_le I hw B _ _
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_sqrt_mul_sqrt_le h1 h2 (fun _ => gramSum_nonneg _ _ _)
          fun _ => gramSum_nonneg _ _ _) B.opNorm_nonneg

omit [NormedSpace ℝ G] in
theorem integral_norm_le_sqrt [IsProbabilityMeasure μ] {f : Ω → G} (hf : MemLp f 2 μ) :
    ∫ ω, ‖f ω‖ ∂μ ≤ √(∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  have h := integral_sqrt_mul_sqrt_le (μ := μ) (f := fun ω => ‖f ω‖ ^ 2) (g := fun _ => 1)
    hf.norm.integrable_sq (integrable_const _) (fun _ => sq_nonneg _) (fun _ => zero_le_one)
  simpa using h

omit [NormedSpace ℝ G] in
theorem integral_norm_add_sq_le {f g : Ω → G} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ‖f ω + g ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖f ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hf.norm.integrable_sq.const_mul 2) (hg.norm.integrable_sq.const_mul 2)]
  refine integral_mono (hf.add hg).norm.integrable_sq
    ((hf.norm.integrable_sq.const_mul 2).add (hg.norm.integrable_sq.const_mul 2)) fun ω => ?_
  have := norm_add_le (f ω) (g ω)
  beta_reduce
  nlinarith [norm_nonneg (f ω + g ω), sq_nonneg (‖f ω‖ - ‖g ω‖), norm_nonneg (f ω), norm_nonneg (g ω)]

omit [NormedSpace ℝ G] in
theorem setIntegral_norm_sq_le {f : Ω → G} (hf : MemLp f 2 μ) (T : Set Ω) :
    ∫ ω in T, ‖f ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ :=
  setIntegral_le_integral hf.norm.integrable_sq (.of_forall fun _ => sq_nonneg _)

omit [NormedSpace ℝ G] in
theorem integral_norm_add_le {f g : Ω → G} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ ω, ‖f ω + g ω‖ ∂μ ≤ ∫ ω, ‖f ω‖ ∂μ + ∫ ω, ‖g ω‖ ∂μ := by
  rw [← integral_add hf.norm hg.norm]
  exact integral_mono (hf.add hg).norm (hf.norm.add hg.norm) fun ω => norm_add_le _ _

omit [NormedSpace ℝ G] in
theorem integral_norm_sum_le {β : Type*} (J : Finset β) {f : β → Ω → G}
    (hf : ∀ j ∈ J, Integrable (f j) μ) :
    ∫ ω, ‖∑ j ∈ J, f j ω‖ ∂μ ≤ ∑ j ∈ J, ∫ ω, ‖f j ω‖ ∂μ := by
  rw [← integral_finsetSum _ fun j hj => (hf j hj).norm]
  exact integral_mono (integrable_finsetSum _ hf).norm
    (integrable_finsetSum _ fun j hj => (hf j hj).norm) fun ω => norm_sum_le _ _

theorem integral_norm_condExp_sq_le [IsProbabilityMeasure μ] [CompleteSpace G] {f : Ω → G}
    (hf : MemLp f 2 μ) (m : MeasurableSpace Ω) :
    ∫ ω, ‖(μ[f | m]) ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  have key : ∀ {g : Ω → G}, MemLp g 2 μ → ∫ ω, ‖g ω‖ ^ 2 ∂μ = (eLpNorm g 2 μ).toReal ^ 2 := by
    intro g hg
    rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
    norm_num
  rw [key hf, key (hf.condExp one_le_two)]
  gcongr
  · exact hf.eLpNorm_ne_top
  · exact eLpNorm_condExp_le_eLpNorm f one_le_two

end Integrals

/-! ### Martingale differences with a time shift -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {I : Finset ℤ} {i j : ℤ} {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `A t`, for `t ∈ I`, are square-integrable martingale differences, where `A t` is measurable at time
`t + i`. -/
structure IsMartingaleDifference (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (I : Finset ℤ) (i : ℤ) (A : ℤ → Ω → E) :
    Prop where
  memLp : ∀ t ∈ I, MemLp (A t) 2 μ
  stronglyMeasurable : ∀ t ∈ I, StronglyMeasurable[ℱ (t + i)] (A t)
  condExp_eq_zero : ∀ t ∈ I, μ[A t | ℱ (t + i - 1)] =ᵐ[μ] 0

namespace IsMartingaleDifference

variable {A : ℤ → Ω → E} {Y : ℤ → Ω → F}

omit [CompleteSpace F] in
/-- A martingale difference is orthogonal to everything in its strict past, also after a bilinear map. -/
theorem integral_bilin_eq_zero (hA : IsMartingaleDifference μ ℱ I i A) (B : E →L[ℝ] F →L[ℝ] G) {t : ℤ} (ht : t ∈ I)
    {Z : Ω → F} (hZ : MemLp Z 2 μ) (hZm : StronglyMeasurable[ℱ (t + i - 1)] Z) :
    ∫ ω, B (A t ω) (Z ω) ∂μ = 0 := by
  have h1 := condExp_bilin_of_stronglyMeasurable_right B hZm
    (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hA.memLp t ht) hZ))
    ((hA.memLp t ht).integrable one_le_two)
  rw [← integral_condExp (ℱ.le (t + i - 1)), integral_congr_ae h1]
  rw [integral_congr_ae (g := fun _ => (0 : G))]
  · simp
  · filter_upwards [hA.condExp_eq_zero t ht] with ω hω
    simp [hω]

omit [CompleteSpace F] in
theorem integral_bilin_eq_zero_of_lt (hA : IsMartingaleDifference μ ℱ I i A) (hY : IsMartingaleDifference μ ℱ I j Y)
    (B : E →L[ℝ] F →L[ℝ] G) {t s : ℤ} (ht : t ∈ I) (hs : s ∈ I) (hst : s + j < t + i) :
    ∫ ω, B (A t ω) (Y s ω) ∂μ = 0 :=
  hA.integral_bilin_eq_zero B ht (hY.memLp s hs)
    ((hY.stronglyMeasurable s hs).mono (ℱ.mono (by omega)))

theorem integral_bilin_eq_zero_of_ne (hA : IsMartingaleDifference μ ℱ I i A) (hY : IsMartingaleDifference μ ℱ I j Y)
    (B : E →L[ℝ] F →L[ℝ] G) {t s : ℤ} (ht : t ∈ I) (hs : s ∈ I) (hst : t + i ≠ s + j) :
    ∫ ω, B (A t ω) (Y s ω) ∂μ = 0 := by
  rcases lt_or_gt_of_ne hst with h | h
  · exact hY.integral_bilin_eq_zero_of_lt hA B.flip hs ht h
  · exact hA.integral_bilin_eq_zero_of_lt hY B ht hs h

theorem integral_inner_eq_zero (hA : IsMartingaleDifference μ ℱ I i A) {t s : ℤ} (ht : t ∈ I) (hs : s ∈ I)
    (hst : t ≠ s) : ∫ ω, ⟪A t ω, A s ω⟫_ℝ ∂μ = 0 :=
  hA.integral_bilin_eq_zero_of_ne hA (innerSL ℝ) ht hs (by omega)

theorem integral_gramSum (hA : IsMartingaleDifference μ ℱ I i A) (u : ℤ → H) :
    ∫ ω, gramSum I u (fun t => A t ω) ∂μ = ∑ t ∈ I, ‖u t‖ ^ 2 * ∫ ω, ‖A t ω‖ ^ 2 ∂μ := by
  rw [LongRunVariance.integral_gramSum u hA.memLp]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single t (fun s hs hst => by
    rw [hA.integral_inner_eq_zero ht hs hst.symm, mul_zero]) (fun h => absurd ht h)]
  simp only [real_inner_self_eq_norm_sq]

/-- Orthogonality of martingale differences. -/
theorem integral_norm_sum_sq (hA : IsMartingaleDifference μ ℱ I i A) (a : ℤ → ℝ) :
    ∫ ω, ‖∑ t ∈ I, a t • A t ω‖ ^ 2 ∂μ = ∑ t ∈ I, a t ^ 2 * ∫ ω, ‖A t ω‖ ^ 2 ∂μ := by
  have h1 : ∀ ω, ‖∑ t ∈ I, a t • A t ω‖ ^ 2 = gramSum I a fun t => A t ω := fun ω => by
    rw [gramSum_eq_of_coordinates (κ := Unit) (a := fun _ t => a t)]
    · simp
    · intro t _ s _; simp [mul_comm]
  simp_rw [h1]
  rw [hA.integral_gramSum]
  simp [sq_abs]

omit [CompleteSpace F] in
/-- The product of a bounded martingale difference and a variable from the strict past. -/
theorem bilin (hA : IsMartingaleDifference μ ℱ I i A) (B : E →L[ℝ] F →L[ℝ] G) {K : ℤ → ℝ}
    (hK : ∀ t ∈ I, ∀ᵐ ω ∂μ, ‖A t ω‖ ≤ K t) {Z : ℤ → Ω → F} (hZ : ∀ t ∈ I, MemLp (Z t) 2 μ)
    (hZm : ∀ t ∈ I, StronglyMeasurable[ℱ (t + i - 1)] (Z t)) :
    IsMartingaleDifference μ ℱ I i fun t ω => B (A t ω) (Z t ω) where
  memLp t ht := B.memLp_of_bilin 2 (memLp_top_of_bound (hA.memLp t ht).aestronglyMeasurable _ (hK t ht))
    (hZ t ht)
  stronglyMeasurable t ht := B.continuous₂.comp_stronglyMeasurable
    ((hA.stronglyMeasurable t ht).prodMk ((hZm t ht).mono (ℱ.mono (by omega))))
  condExp_eq_zero t ht := by
    refine (condExp_bilin_of_stronglyMeasurable_right B (hZm t ht)
      (memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hA.memLp t ht) (hZ t ht)))
      ((hA.memLp t ht).integrable one_le_two)).trans ?_
    filter_upwards [hA.condExp_eq_zero t ht] with ω hω
    simp [hω]

/-- Second moment of the part of a weighted form in which the bounded factor is the later one. -/
theorem integral_norm_sq_lower_le (hA : IsMartingaleDifference μ ℱ I i A) (hY : IsMartingaleDifference μ ℱ I j Y)
    (B : E →L[ℝ] F →L[ℝ] G) {K : ℤ → ℝ} (hK : ∀ t ∈ I, ∀ᵐ ω ∂μ, ‖A t ω‖ ≤ K t) (w : ℤ → ℤ → ℝ) :
    MemLp (fun ω => weightedForm I (fun t s => if s + j < t + i then w t s else 0) B
        (fun t => A t ω) fun t => Y t ω) 2 μ ∧
    ∫ ω, ‖weightedForm I (fun t s => if s + j < t + i then w t s else 0) B
        (fun t => A t ω) fun t => Y t ω‖ ^ 2 ∂μ ≤
      ‖B‖ ^ 2 * ∑ t ∈ I, ∑ s ∈ I, w t s ^ 2 * K t ^ 2 * ∫ ω, ‖Y s ω‖ ^ 2 ∂μ := by
  classical
  set w' : ℤ → ℤ → ℝ := fun t s => if s + j < t + i then w t s else 0
  let Z : ℤ → Ω → F := fun t ω => ∑ s ∈ I, w' t s • Y s ω
  have hZ : ∀ t ∈ I, MemLp (Z t) 2 μ := fun t _ =>
    memLp_finsetSum _ fun s hs => (hY.memLp s hs).const_smul _
  have hZm : ∀ t ∈ I, StronglyMeasurable[ℱ (t + i - 1)] (Z t) := by
    intro t _
    refine Finset.stronglyMeasurable_fun_sum _ fun s hs => ?_
    by_cases h : s + j < t + i
    · exact ((hY.stronglyMeasurable s hs).mono (ℱ.mono (by omega))).const_smul _
    · simp only [w', h, ite_false, zero_smul]; exact stronglyMeasurable_const
  have hT := hA.bilin B hK hZ hZm
  have e : ∀ ω, weightedForm I w' B (fun t => A t ω) (fun t => Y t ω) =
      ∑ t ∈ I, (1 : ℝ) • B (A t ω) (Z t ω) := fun ω => by
    simp [weightedForm, Z, map_sum]
  simp_rw [e]
  refine ⟨memLp_finsetSum _ fun t ht => (hT.memLp t ht).const_smul _, ?_⟩
  rw [hT.integral_norm_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [one_pow, one_mul]
  calc _ ≤ ∫ ω, (‖B‖ ^ 2 * K t ^ 2) * ‖Z t ω‖ ^ 2 ∂μ := by
        refine integral_mono_ae (hT.memLp t ht).norm.integrable_sq
          ((hZ t ht).norm.integrable_sq.const_mul _) ?_
        filter_upwards [hK t ht] with ω hω
        rw [← mul_pow, ← mul_pow]
        gcongr
        refine (B.le_opNorm₂ _ _).trans ?_
        gcongr
    _ = (‖B‖ ^ 2 * K t ^ 2) * ∑ s ∈ I, w' t s ^ 2 * ∫ ω, ‖Y s ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, hY.integral_norm_sum_sq]
    _ ≤ _ := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        have h0 : 0 ≤ ∫ ω, ‖Y s ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        have h1 : w' t s ^ 2 ≤ w t s ^ 2 := by
          by_cases h : s + j < t + i <;> simp [w', h, sq_nonneg]
        nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg (K t)) h0)]

/-- **Truncation.** A martingale difference is the sum of one bounded by `2 * K t` and one whose second
moment is at most four times that of the part of `A t` above `K t`. -/
theorem exists_truncation (hA : IsMartingaleDifference μ ℱ I i A) {K : ℤ → ℝ} (hK : ∀ t, 0 ≤ K t) :
    ∃ A' A'' : ℤ → Ω → E, IsMartingaleDifference μ ℱ I i A' ∧ IsMartingaleDifference μ ℱ I i A'' ∧ (∀ t ω, A t ω = A' t ω + A'' t ω) ∧
      (∀ t ∈ I, ∀ᵐ ω ∂μ, ‖A' t ω‖ ≤ 2 * K t) ∧
      ∀ t ∈ I, ∫ ω, ‖A'' t ω‖ ^ 2 ∂μ ≤ 4 * ∫ ω in {ω | K t < ‖A t ω‖}, ‖A t ω‖ ^ 2 ∂μ := by
  let S : ℤ → Set Ω := fun t => {ω | K t < ‖A t ω‖}
  let g : ℤ → Ω → E := fun t => (S t).indicator (A t)
  let P : ℤ → Ω → E := fun t => μ[g t | ℱ (t + i - 1)]
  have hSm : ∀ t ∈ I, MeasurableSet[ℱ (t + i)] (S t) := fun t ht =>
    stronglyMeasurable_const.measurableSet_lt (hA.stronglyMeasurable t ht).norm
  have hg : ∀ t ∈ I, MemLp (g t) 2 μ := fun t ht => 
    (hA.memLp t ht).indicator (ℱ.le _ _ (hSm t ht)).nullMeasurableSet
  have hP : ∀ t ∈ I, MemLp (P t) 2 μ := fun t ht => (hg t ht).condExp one_le_two
  have hPm : ∀ t, StronglyMeasurable[ℱ (t + i - 1)] (P t) := fun t => stronglyMeasurable_condExp
  have hPP : ∀ t, μ[P t | ℱ (t + i - 1)] = P t := fun t =>
    condExp_of_stronglyMeasurable (ℱ.le _) (hPm t) integrable_condExp
  have hA2 : IsMartingaleDifference μ ℱ I i fun t => g t - P t := by
    refine ⟨fun t ht => (hg t ht).sub (hP t ht), fun t ht =>
      ((hA.stronglyMeasurable t ht).indicator (hSm t ht)).sub ((hPm t).mono (ℱ.mono (by omega))),
      fun t ht => ?_⟩
    refine (condExp_sub ((hg t ht).integrable one_le_two) ((hP t ht).integrable one_le_two) _).trans ?_
    rw [hPP t]
    exact .of_forall fun ω => sub_self _
  have hA1 : IsMartingaleDifference μ ℱ I i fun t => A t - (g t - P t) := by
    refine ⟨fun t ht => (hA.memLp t ht).sub (hA2.memLp t ht), fun t ht =>
      (hA.stronglyMeasurable t ht).sub (hA2.stronglyMeasurable t ht), fun t ht => ?_⟩
    refine (condExp_sub ((hA.memLp t ht).integrable one_le_two)
      ((hA2.memLp t ht).integrable one_le_two) _).trans ?_
    filter_upwards [hA.condExp_eq_zero t ht, hA2.condExp_eq_zero t ht] with ω h1 h2
    simp [h1, h2]
  refine ⟨_, _, hA1, hA2, fun t ω => by simp, fun t ht => ?_, fun t ht => ?_⟩
  · -- the small part is `h - E[h | past]` with `h` the truncated variable
    have h1 : ∀ᵐ ω ∂μ, ‖(μ[A t - g t | ℱ (t + i - 1)]) ω‖ ≤ K t := by
      refine ae_bdd_norm_condExp_of_ae_bdd_norm (.of_forall fun ω => ?_)
      by_cases h : ω ∈ S t
      · simp [g, h, hK t]
      · simp only [g, Pi.sub_apply, Set.indicator_of_notMem h, sub_zero]
        exact not_lt.1 h
    have h2 := condExp_sub (μ := μ) ((hA.memLp t ht).integrable one_le_two)
      ((hg t ht).integrable one_le_two) (ℱ (t + i - 1))
    filter_upwards [h1, h2, hA.condExp_eq_zero t ht] with ω h1 h2 h3
    have h4 : ‖A t ω - g t ω‖ ≤ K t := by
      by_cases h : ω ∈ S t
      · simp [g, h, hK t]
      · simp only [g, Set.indicator_of_notMem h, sub_zero]
        exact not_lt.1 h
    have h5 : ‖P t ω‖ ≤ K t := by
      rw [h2, Pi.sub_apply, h3] at h1
      simpa [P] using h1
    calc ‖(A t - (g t - P t)) ω‖ = ‖(A t ω - g t ω) + P t ω‖ := by
          simp only [Pi.sub_apply]; congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · have h1 := integral_norm_add_sq_le (hg t ht) (hP t ht).neg
    have h2 := integral_norm_condExp_sq_le (hg t ht) (ℱ (t + i - 1))
    have h3 : ∫ ω, ‖g t ω‖ ^ 2 ∂μ = ∫ ω in S t, ‖A t ω‖ ^ 2 ∂μ := by
      rw [← integral_indicator (ℱ.le _ _ (hSm t ht))]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      by_cases h : ω ∈ S t <;> simp [g, h]
    simp only [Pi.neg_apply, norm_neg, ← sub_eq_add_neg] at h1
    rw [h3] at h1 h2
    simp only [Pi.sub_apply]
    linarith

/-! ### The diagonal and the off-diagonal part -/

/-- Weights supported on one diagonal have the Schur bound of their absolute bound. -/
theorem _root_.LongRunVariance.SchurBound.diagonal {I : Finset ℤ} {w : ℤ → ℤ → ℝ} {ρ : ℝ} (i j : ℤ)
    (hρ : ∀ t ∈ I, ∀ s ∈ I, t + i = s + j → |w t s| ≤ ρ) (hρ0 : 0 ≤ ρ) :
    SchurBound I (fun t s => if t + i = s + j then w t s else 0) ρ := by
  classical
  let J : Finset ℤ := I.image (· + i) ∪ I.image (· + j)
  have h1 : ∀ t ∈ I, t + i ∈ J := fun t ht =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (· + i) ht)
  have h2 : ∀ t ∈ I, t + j ∈ J := fun t ht =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem (· + j) ht)
  let a : ℤ → ℝ := fun t => if t + i - j ∈ I then w t (t + i - j) / ρ else 0
  have ha : ∀ t ∈ I, a t ^ 2 ≤ 1 := by
    intro t ht
    by_cases h : t + i - j ∈ I
    · have := hρ t ht _ h (by ring)
      simp only [a, h, ite_true]
      rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_nonneg hρ0]
      exact div_le_one_of_le₀ this hρ0
    · simp [a, h]
  have key : SchurBound I (fun t s => if t + i = s + j then w t s / ρ else 0) 1 := by
    refine .of_inner (H := EuclideanSpace ℝ J)
      (fun t => if h : t + i ∈ J then EuclideanSpace.single ⟨t + i, h⟩ (a t) else 0)
      (fun s => if h : s + j ∈ J then EuclideanSpace.single ⟨s + j, h⟩ 1 else 0) ?_ ?_ ?_
    · intro t ht; simpa [h1 t ht] using ha t ht
    · intro t ht; simp [h2 t ht]
    · intro t ht s hs
      by_cases h : t + i = s + j
      · have e : t + i - j = s := by omega
        simp [h2 s hs, h, a, hs, EuclideanSpace.inner_single_left]
      · simp [h1 t ht, h2 s hs, h, EuclideanSpace.inner_single_left]
  have := key.smul ρ
  rw [abs_of_nonneg hρ0, mul_one] at this
  refine this.congr fun t ht s hs => ?_
  by_cases h : t + i = s + j
  · simp only [h, ite_true]
    rcases hρ0.eq_or_lt with h0 | h0
    · have := hρ t ht s hs h
      rw [← h0] at this ⊢
      simp [abs_nonpos_iff.1 this]
    · field_simp
  · simp [h]

omit [CompleteSpace G] in
/-- First moment of a weighted form in two martingale difference families. -/
theorem integral_norm_weightedForm_le (hA : IsMartingaleDifference μ ℱ I i A) (hY : IsMartingaleDifference μ ℱ I j Y)
    {w : ℤ → ℤ → ℝ} {C S S' : ℝ} (hw : SchurBound I w C) (hC : 0 ≤ C) (B : E →L[ℝ] F →L[ℝ] G)
    (hS : ∑ t ∈ I, ∫ ω, ‖A t ω‖ ^ 2 ∂μ ≤ S) (hS' : ∑ t ∈ I, ∫ ω, ‖Y t ω‖ ^ 2 ∂μ ≤ S') :
    ∫ ω, ‖weightedForm I w B (fun t => A t ω) fun t => Y t ω‖ ∂μ ≤
      ‖B‖ * (√(C * S) * √(C * S')) := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := hw
  refine (LongRunVariance.integral_norm_weightedForm_le h B hA.memLp hY.memLp).trans ?_
  gcongr
  · rw [hA.integral_gramSum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS hC)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hu t ht)
      (integral_nonneg fun _ => sq_nonneg _)
  · rw [hY.integral_gramSum]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS' hC)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hv t ht)
      (integral_nonneg fun _ => sq_nonneg _)

/-- **The off-diagonal part is small** when the weights are small in the weighted Hilbert-Schmidt norm:
`K` is a truncation level, `η` bounds the second moments above it, and `δ` is the squared norm. -/
theorem integral_norm_offDiagonal_le (hA : IsMartingaleDifference μ ℱ I i A) (hY : IsMartingaleDifference μ ℱ I j Y)
    {w : ℤ → ℤ → ℝ} {C S K η δ : ℝ} {c : ℤ → ℝ} (hw : SchurBound I w C) (hC : 0 ≤ C)
    (B : E →L[ℝ] F →L[ℝ] G) (hc : ∀ t, 0 ≤ c t) (hK : 0 ≤ K)
    (hAc : ∀ t ∈ I, ∫ ω, ‖A t ω‖ ^ 2 ∂μ ≤ c t ^ 2) (hYc : ∀ t ∈ I, ∫ ω, ‖Y t ω‖ ^ 2 ∂μ ≤ c t ^ 2)
    (hS : ∑ t ∈ I, c t ^ 2 ≤ S)
    (hAη : ∑ t ∈ I, ∫ ω in {ω | K * c t < ‖A t ω‖}, ‖A t ω‖ ^ 2 ∂μ ≤ η)
    (hYη : ∑ t ∈ I, ∫ ω in {ω | K * c t < ‖Y t ω‖}, ‖Y t ω‖ ^ 2 ∂μ ≤ η)
    (hδ : ∑ t ∈ I, ∑ s ∈ I, w t s ^ 2 * c t ^ 2 * c s ^ 2 ≤ δ) :
    ∫ ω, ‖weightedForm I (fun t s => if t + i = s + j then 0 else w t s) B
        (fun t => A t ω) fun t => Y t ω‖ ∂μ ≤
      ‖B‖ * (2 * √(40 * K ^ 2 * δ) + √(2 * C * (4 * η)) * √(2 * C * S) +
        √(2 * C * (10 * S)) * √(2 * C * (4 * η))) := by
  obtain ⟨A', A'', hA', hA'', eA, bA', bA''⟩ := hA.exists_truncation fun t => mul_nonneg hK (hc t)
  obtain ⟨Y', Y'', hY', hY'', eY, bY', bY''⟩ := hY.exists_truncation fun t => mul_nonneg hK (hc t)
  set w₀ : ℤ → ℤ → ℝ := fun t s => if t + i = s + j then 0 else w t s with hw₀
  have hw0 : SchurBound I w₀ (2 * C) := by
    have := hw.sub (SchurBound.diagonal i j (fun t ht s hs _ => hw.abs_le ht hs) hC)
    rw [← two_mul] at this
    refine this.congr fun t _ s _ => ?_
    by_cases h : t + i = s + j <;> simp [w₀, h]
  -- second moments of the pieces
  have hA's : ∀ t ∈ I, ∫ ω, ‖A' t ω‖ ^ 2 ∂μ ≤ 10 * c t ^ 2 := by
    intro t ht
    have h1 := integral_norm_add_sq_le (hA.memLp t ht) (hA''.memLp t ht).neg
    have h2 : ∀ ω, A t ω + (-A'' t) ω = A' t ω := fun ω => by simp [eA]
    simp only [h2] at h1
    simp only [Pi.neg_apply, norm_neg] at h1
    linarith [bA'' t ht, setIntegral_norm_sq_le (hA.memLp t ht) {ω | K * c t < ‖A t ω‖}, hAc t ht]
  have hY's : ∀ t ∈ I, ∫ ω, ‖Y' t ω‖ ^ 2 ∂μ ≤ 10 * c t ^ 2 := by
    intro t ht
    have h1 := integral_norm_add_sq_le (hY.memLp t ht) (hY''.memLp t ht).neg
    have h2 : ∀ ω, Y t ω + (-Y'' t) ω = Y' t ω := fun ω => by simp [eY]
    simp only [h2] at h1
    simp only [Pi.neg_apply, norm_neg] at h1
    linarith [bY'' t ht, setIntegral_norm_sq_le (hY.memLp t ht) {ω | K * c t < ‖Y t ω‖}, hYc t ht]
  have sA' : ∑ t ∈ I, ∫ ω, ‖A' t ω‖ ^ 2 ∂μ ≤ 10 * S :=
    (Finset.sum_le_sum hA's).trans (by rw [← Finset.mul_sum]; linarith)
  have sY : ∑ t ∈ I, ∫ ω, ‖Y t ω‖ ^ 2 ∂μ ≤ S := (Finset.sum_le_sum hYc).trans hS
  have sA'' : ∑ t ∈ I, ∫ ω, ‖A'' t ω‖ ^ 2 ∂μ ≤ 4 * η :=
    (Finset.sum_le_sum bA'').trans (by rw [← Finset.mul_sum]; linarith)
  have sY'' : ∑ t ∈ I, ∫ ω, ‖Y'' t ω‖ ^ 2 ∂μ ≤ 4 * η :=
    (Finset.sum_le_sum bY'').trans (by rw [← Finset.mul_sum]; linarith)
  -- the bounded parts, split into the lower and the upper triangle
  obtain ⟨mL, hL⟩ := hA'.integral_norm_sq_lower_le hY' B bA' w
  obtain ⟨mU, hU⟩ := hY'.integral_norm_sq_lower_le hA' B.flip bY' fun t s => w s t
  have hL' : ‖B‖ ^ 2 * ∑ t ∈ I, ∑ s ∈ I, w t s ^ 2 * (2 * (K * c t)) ^ 2 * ∫ ω, ‖Y' s ω‖ ^ 2 ∂μ ≤
      ‖B‖ ^ 2 * (40 * K ^ 2 * δ) := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hδ (by positivity)))
      (sq_nonneg _)
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s hs => ?_
    calc _ ≤ w t s ^ 2 * (2 * (K * c t)) ^ 2 * (10 * c s ^ 2) :=
          mul_le_mul_of_nonneg_left (hY's s hs) (by positivity)
      _ = _ := by ring
  have hU' : ‖B.flip‖ ^ 2 * ∑ t ∈ I, ∑ s ∈ I, w s t ^ 2 * (2 * (K * c t)) ^ 2 *
      ∫ ω, ‖A' s ω‖ ^ 2 ∂μ ≤ ‖B‖ ^ 2 * (40 * K ^ 2 * δ) := by
    rw [ContinuousLinearMap.opNorm_flip]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_left hδ (by positivity)))
      (sq_nonneg _)
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun s _ => ?_
    calc _ ≤ w t s ^ 2 * (2 * (K * c s)) ^ 2 * (10 * c t ^ 2) :=
          mul_le_mul_of_nonneg_left (hA's t ht) (by positivity)
      _ = _ := by ring
  have hsq : √(‖B‖ ^ 2 * (40 * K ^ 2 * δ)) = ‖B‖ * √(40 * K ^ 2 * δ) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq B.opNorm_nonneg]
  have iL := (integral_norm_le_sqrt mL).trans (Real.sqrt_le_sqrt (hL.trans hL'))
  have iU := (integral_norm_le_sqrt mU).trans (Real.sqrt_le_sqrt (hU.trans hU'))
  rw [hsq] at iL iU
  have i1 := hA''.integral_norm_weightedForm_le hY hw0 (by positivity) B sA'' sY
  have i2 := hA'.integral_norm_weightedForm_le hY'' hw0 (by positivity) B sA' sY''
  -- the decomposition
  have e : ∀ ω, weightedForm I w₀ B (fun t => A t ω) (fun t => Y t ω) =
      weightedForm I (fun t s => if s + j < t + i then w t s else 0) B (fun t => A' t ω)
        (fun t => Y' t ω) +
      weightedForm I (fun t s => if s + i < t + j then w s t else 0) B.flip (fun t => Y' t ω)
        (fun t => A' t ω) +
      weightedForm I w₀ B (fun t => A'' t ω) (fun t => Y t ω) +
      weightedForm I w₀ B (fun t => A' t ω) (fun t => Y'' t ω) := by
    intro ω
    simp only [weightedForm]
    rw [Finset.sum_comm (s := I) (t := I)
      (f := fun t s => (if s + i < t + j then w s t else 0) • (B.flip (Y' t ω)) (A' s ω))]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [w₀, ContinuousLinearMap.flip_apply, eA t ω, eY s ω, map_add, add_apply]
    rcases lt_trichotomy (t + i) (s + j) with h | h | h
    · simp only [h.ne, h, not_lt.2 h.le, ite_true, ite_false, zero_smul, smul_add]; abel
    · simp only [h, lt_irrefl, ite_true, ite_false, zero_smul]; simp
    · simp only [h.ne', h, not_lt.2 h.le, ite_true, ite_false, zero_smul, smul_add]; abel
  have j1 := integrable_weightedForm w₀ B hA''.memLp hY.memLp
  have j2 := integrable_weightedForm w₀ B hA'.memLp hY''.memLp
  have jL := mL.integrable one_le_two
  have jU := mU.integrable one_le_two
  simp_rw [e]
  refine (integral_norm_add_le ((jL.add jU).add j1) j2).trans ?_
  have k1 := integral_norm_add_le (jL.add jU) j1
  have k2 := integral_norm_add_le jL jU
  simp only [Pi.add_apply] at k1 k2 ⊢
  linarith

end IsMartingaleDifference

end LongRunVariance
