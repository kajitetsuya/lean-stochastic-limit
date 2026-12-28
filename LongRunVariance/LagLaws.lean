/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Consistency

/-!
# Laws of large numbers for sample autocovariances

The consistency theorems assume a law of large numbers for the sample autocovariance at each fixed lag.
This file shows that this property passes to `L²` limits of arrays, which is how it is proved for dependent
arrays: approximate the scores by bounded functions of finitely many base variables.

## Main results

* `sum_integral_norm_bilin_sub_le`: the error of an autocovariance is at most the `L²` error of the scores.
* `tendsto_integral_norm_lagForm_of_approx`: the law of large numbers passes to `L²` limits.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LongRunVariance

section OneRow

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The Cauchy-Schwarz inequality for sums of expectations of products. -/
theorem sum_integral_norm_mul_le {J : Finset ℤ} {f g : ℤ → Ω → E} (hf : ∀ t ∈ J, MemLp (f t) 2 μ)
    (hg : ∀ t ∈ J, MemLp (g t) 2 μ) :
    ∑ t ∈ J, ∫ ω, ‖f t ω‖ * ‖g t ω‖ ∂μ ≤
      √(∑ t ∈ J, ∫ ω, ‖f t ω‖ ^ 2 ∂μ) * √(∑ t ∈ J, ∫ ω, ‖g t ω‖ ^ 2 ∂μ) := by
  calc _ ≤ ∑ t ∈ J, √(∫ ω, ‖f t ω‖ ^ 2 ∂μ) * √(∫ ω, ‖g t ω‖ ^ 2 ∂μ) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have h := integral_sqrt_mul_sqrt_le (hf t ht).norm.integrable_sq (hg t ht).norm.integrable_sq
          (fun _ => sq_nonneg _) fun _ => sq_nonneg _
        simpa using h
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _ (fun t => integral_nonneg fun _ => sq_nonneg _)
        fun t => integral_nonneg fun _ => sq_nonneg _

theorem sum_filter_shift_le (I : Finset ℤ) (h : ℤ) {a : ℤ → ℝ} (ha : ∀ t, 0 ≤ a t) :
    ∑ t ∈ I.filter (fun t => t + h ∈ I), a (t + h) ≤ ∑ t ∈ I, a t := by
  rw [← Finset.sum_image (f := a) (g := fun t => t + h) fun a _ b _ e => by simpa using e]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun t _ _ => ha t
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
  exact (Finset.mem_filter.1 ht).2

theorem lagForm_eq_sum_filter (I : Finset ℤ) (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G) (x : ℤ → E) :
    lagForm I h B x = ∑ t ∈ I.filter (fun t => t + h ∈ I), B (x t) (x (t + h)) := by
  rw [lagForm, Finset.sum_filter]

theorem integrable_bilin (B : E →L[ℝ] E →L[ℝ] G) {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => B (f ω) (g ω)) μ :=
  memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 hf hg)

/-- The error in the terms of a sample autocovariance when the scores `x` are replaced by `y`. -/
theorem sum_integral_norm_bilin_sub_le {I : Finset ℤ} (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G) {x y : ℤ → Ω → E}
    (hx : ∀ t ∈ I, MemLp (x t) 2 μ) (hy : ∀ t ∈ I, MemLp (y t) 2 μ) :
    ∑ t ∈ I.filter (fun t => t + h ∈ I),
        ∫ ω, ‖B (x t ω) (x (t + h) ω) - B (y t ω) (y (t + h) ω)‖ ∂μ ≤
      ‖B‖ * (√(∑ t ∈ I, ∫ ω, ‖x t ω - y t ω‖ ^ 2 ∂μ) *
        (√(∑ t ∈ I, ∫ ω, ‖x t ω‖ ^ 2 ∂μ) + √(∑ t ∈ I, ∫ ω, ‖y t ω‖ ^ 2 ∂μ))) := by
  set J := I.filter (fun t => t + h ∈ I)
  have hJ : ∀ t ∈ J, t ∈ I := fun t ht => (Finset.mem_filter.1 ht).1
  have hJ' : ∀ t ∈ J, t + h ∈ I := fun t ht => (Finset.mem_filter.1 ht).2
  have hd : ∀ t ∈ I, MemLp (fun ω => x t ω - y t ω) 2 μ := fun t ht => (hx t ht).sub (hy t ht)
  have hprod : ∀ {f g : Ω → E}, MemLp f 2 μ → MemLp g 2 μ → Integrable (fun ω => ‖f ω‖ * ‖g ω‖) μ :=
    fun hf hg => hf.norm.integrable_mul hg.norm
  have hnn : ∀ f : ℤ → Ω → E, ∀ t, 0 ≤ ∫ ω, ‖f t ω‖ ^ 2 ∂μ := fun f t =>
    integral_nonneg fun _ => sq_nonneg _
  have hsub : ∀ f : ℤ → Ω → E, ∑ t ∈ J, ∫ ω, ‖f t ω‖ ^ 2 ∂μ ≤ ∑ t ∈ I, ∫ ω, ‖f t ω‖ ^ 2 ∂μ := fun f =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ => hnn f t
  have hsh : ∀ f : ℤ → Ω → E, ∑ t ∈ J, ∫ ω, ‖f (t + h) ω‖ ^ 2 ∂μ ≤ ∑ t ∈ I, ∫ ω, ‖f t ω‖ ^ 2 ∂μ :=
    fun f => sum_filter_shift_le I h (hnn f)
  have h1 : ∀ t ∈ J, ∫ ω, ‖B (x t ω) (x (t + h) ω) - B (y t ω) (y (t + h) ω)‖ ∂μ ≤
      ‖B‖ * (∫ ω, ‖x t ω - y t ω‖ * ‖x (t + h) ω‖ ∂μ + ∫ ω, ‖y t ω‖ * ‖x (t + h) ω - y (t + h) ω‖ ∂μ) := by
    intro t ht
    have i1 := hprod (hd t (hJ t ht)) (hx _ (hJ' t ht))
    have i2 := hprod (hy t (hJ t ht)) (hd _ (hJ' t ht))
    rw [← integral_add i1 i2, ← integral_const_mul]
    refine integral_mono ((integrable_bilin B (hx t (hJ t ht)) (hx _ (hJ' t ht))).sub
      (integrable_bilin B (hy t (hJ t ht)) (hy _ (hJ' t ht)))).norm ((i1.add i2).const_mul _) fun ω => ?_
    have e : B (x t ω) (x (t + h) ω) - B (y t ω) (y (t + h) ω) =
        B (x t ω - y t ω) (x (t + h) ω) + B (y t ω) (x (t + h) ω - y (t + h) ω) := by
      simp only [map_sub, _root_.sub_apply]; abel
    simp only [e]
    refine (norm_add_le _ _).trans ((add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _)).trans (le_of_eq ?_))
    ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ B.opNorm_nonneg
  have h2 := sum_integral_norm_mul_le (f := fun t ω => x t ω - y t ω) (g := fun t => x (t + h))
    (fun t ht => hd t (hJ t ht)) fun t ht => hx _ (hJ' t ht)
  have h3 := sum_integral_norm_mul_le (f := y) (g := fun t ω => x (t + h) ω - y (t + h) ω)
    (fun t ht => hy t (hJ t ht)) fun t ht => hd _ (hJ' t ht)
  have h4 := h2.trans (mul_le_mul (Real.sqrt_le_sqrt (hsub fun t ω => x t ω - y t ω))
    (Real.sqrt_le_sqrt (hsh x)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h5 := h3.trans (mul_le_mul (Real.sqrt_le_sqrt (hsub y))
    (Real.sqrt_le_sqrt (hsh fun t ω => x t ω - y t ω)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine (add_le_add h4 h5).trans (le_of_eq ?_)
  ring

/-- The centered sample autocovariances of two arrays differ in `L¹` by at most a multiple of their `L²`
distance. -/
theorem integral_norm_lagForm_centered_le [CompleteSpace E] [CompleteSpace G] {I : Finset ℤ} (h : ℤ)
    (B : E →L[ℝ] E →L[ℝ] G) {x y : ℤ → Ω → E}
    (hx : ∀ t ∈ I, MemLp (x t) 2 μ) (hy : ∀ t ∈ I, MemLp (y t) 2 μ) :
    ∫ ω, ‖lagForm I h B (fun t => x t ω) - ∫ ω, lagForm I h B (fun t => x t ω) ∂μ‖ ∂μ ≤
      ∫ ω, ‖lagForm I h B (fun t => y t ω) - ∫ ω, lagForm I h B (fun t => y t ω) ∂μ‖ ∂μ +
      2 * (‖B‖ * (√(∑ t ∈ I, ∫ ω, ‖x t ω - y t ω‖ ^ 2 ∂μ) *
        (√(∑ t ∈ I, ∫ ω, ‖x t ω‖ ^ 2 ∂μ) + √(∑ t ∈ I, ∫ ω, ‖y t ω‖ ^ 2 ∂μ)))) := by
  have ix := integrable_lagForm h B hx
  have iy := integrable_lagForm h B hy
  have hdiff : ∫ ω, ‖lagForm I h B (fun t => x t ω) - lagForm I h B (fun t => y t ω)‖ ∂μ ≤
      ‖B‖ * (√(∑ t ∈ I, ∫ ω, ‖x t ω - y t ω‖ ^ 2 ∂μ) *
        (√(∑ t ∈ I, ∫ ω, ‖x t ω‖ ^ 2 ∂μ) + √(∑ t ∈ I, ∫ ω, ‖y t ω‖ ^ 2 ∂μ))) := by
    refine le_trans ?_ (sum_integral_norm_bilin_sub_le h B hx hy)
    simp only [lagForm_eq_sum_filter, ← Finset.sum_sub_distrib]
    exact integral_norm_sum_le _ fun t ht =>
      (integrable_bilin B (hx t (Finset.mem_filter.1 ht).1) (hx _ (Finset.mem_filter.1 ht).2)).sub
        (integrable_bilin B (hy t (Finset.mem_filter.1 ht).1) (hy _ (Finset.mem_filter.1 ht).2))
  have hmean : ‖∫ ω, lagForm I h B (fun t => x t ω) ∂μ - ∫ ω, lagForm I h B (fun t => y t ω) ∂μ‖ ≤
      ∫ ω, ‖lagForm I h B (fun t => x t ω) - lagForm I h B (fun t => y t ω)‖ ∂μ := by
    rw [← integral_sub ix iy]; exact norm_integral_le_integral_norm _
  set a := ∫ ω, lagForm I h B (fun t => x t ω) ∂μ
  set b := ∫ ω, lagForm I h B (fun t => y t ω) ∂μ
  have i1 : Integrable (fun ω => ‖lagForm I h B (fun t => y t ω) - b‖) μ :=
    (iy.sub (integrable_const b)).norm
  have i2 : Integrable (fun ω => ‖lagForm I h B (fun t => x t ω) - lagForm I h B (fun t => y t ω)‖) μ :=
    (ix.sub iy).norm
  calc _ ≤ ∫ ω, (‖lagForm I h B (fun t => y t ω) - b‖ +
        ‖lagForm I h B (fun t => x t ω) - lagForm I h B (fun t => y t ω)‖ + ‖a - b‖) ∂μ := by
        refine integral_mono (ix.sub (integrable_const a)).norm ((i1.add i2).add (integrable_const _))
          fun ω => ?_
        have e : lagForm I h B (fun t => x t ω) - a = (lagForm I h B (fun t => y t ω) - b) +
          (lagForm I h B (fun t => x t ω) - lagForm I h B (fun t => y t ω)) + (b - a) := by abel
        simp only [e]
        exact norm_add₃_le.trans (by rw [norm_sub_rev b a])
    _ = ∫ ω, ‖lagForm I h B (fun t => y t ω) - b‖ ∂μ +
        ∫ ω, ‖lagForm I h B (fun t => x t ω) - lagForm I h B (fun t => y t ω)‖ ∂μ + ‖a - b‖ := by
        have e1 := integral_add (i1.add i2) (integrable_const ‖a - b‖)
        have e2 := integral_add i1 i2
        simp only [integral_const, probReal_univ, one_smul] at e1
        rw [← e2]; exact e1
    _ ≤ _ := by linarith

end OneRow

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **The law of large numbers for a sample autocovariance passes to `L²` limits.** -/
theorem tendsto_integral_norm_lagForm_of_approx {X : ∀ n, ℤ → Ω n → E} (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G)
    (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n)) {T : ℝ}
    (hT : ∀ᶠ n in l, ∑ t ∈ I n, ∫ ω, ‖X n t ω‖ ^ 2 ∂μ n ≤ T)
    (happ : ∀ η > 0, ∃ Y : ∀ n, ℤ → Ω n → E, (∀ᶠ n in l, ∀ t ∈ I n, MemLp (Y n t) 2 (μ n)) ∧
      (∀ᶠ n in l, ∑ t ∈ I n, ∫ ω, ‖X n t ω - Y n t ω‖ ^ 2 ∂μ n ≤ η) ∧
      Tendsto (fun n => ∫ ω, ‖lagForm (I n) h B (fun t => Y n t ω) -
        ∫ ω, lagForm (I n) h B (fun t => Y n t ω) ∂μ n‖ ∂μ n) l (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n‖ ∂μ n) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη0, hη1, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      2 * (‖B‖ * (√η * (√T + √(2 * T + 2)))) < ε / 2 := by
    have hc : Continuous fun η : ℝ => 2 * (‖B‖ * (√η * (√T + √(2 * T + 2)))) := by fun_prop
    have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 2 * (‖B‖ * (√η * (√T + √(2 * T + 2)))) < ε / 2 :=
      nhdsWithin_le_nhds (hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε)))
    obtain ⟨η, h2, h3, h4⟩ := (h1.and ((Ioc_mem_nhdsGT one_pos))).exists
    exact ⟨η, h3, h4, h2⟩
  obtain ⟨Y, hY, hXY, hlim⟩ := happ η hη0
  filter_upwards [hT, hY, hXY, hlim.eventually (gt_mem_nhds (half_pos hε))] with n h1 h2 h3 h4
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine (integral_norm_lagForm_centered_le h B (hX n) h2).trans_lt ?_
  have h5 : ∑ t ∈ I n, ∫ ω, ‖Y n t ω‖ ^ 2 ∂μ n ≤ 2 * T + 2 := by
    calc _ ≤ ∑ t ∈ I n, (2 * ∫ ω, ‖X n t ω‖ ^ 2 ∂μ n + 2 * ∫ ω, ‖X n t ω - Y n t ω‖ ^ 2 ∂μ n) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have := integral_norm_add_sq_le (hX n t ht) ((hX n t ht).sub (h2 t ht)).neg
          simpa [norm_sub_rev] using this
      _ ≤ _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
  have h6 : 2 * (‖B‖ * (√(∑ t ∈ I n, ∫ ω, ‖X n t ω - Y n t ω‖ ^ 2 ∂μ n) *
      (√(∑ t ∈ I n, ∫ ω, ‖X n t ω‖ ^ 2 ∂μ n) + √(∑ t ∈ I n, ∫ ω, ‖Y n t ω‖ ^ 2 ∂μ n)))) ≤
      2 * (‖B‖ * (√η * (√T + √(2 * T + 2)))) := by
    have := B.opNorm_nonneg
    gcongr
  linarith

end LongRunVariance
