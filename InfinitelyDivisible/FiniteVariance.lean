/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.NormalReal

/-!
# Finite second moments and Gaussian limits

* `tendsto_clippedVarianceAlong`: the truncated variances converge to the variances if `E ‖X‖² < ∞`.
* `inDomainOfAttraction_gaussian_of_integrable_sq`: a law on a finite-dimensional space with finite
  second moments is attracted to every Gaussian law with the same covariance `C ≠ 0`. The covariance can
  be singular.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem inv_smul_radialClip_smul {r : ℝ} (hr : 0 < r) (x : E) :
    r⁻¹ • radialClip (r • x) = (max 1 ‖r • x‖)⁻¹ • x := by
  rw [radialClip, smul_smul, smul_smul]; congr 1; field_simp

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem norm_inv_smul_radialClip_le {r : ℝ} (hr : 0 < r) (x : E) : ‖r⁻¹ • radialClip (r • x)‖ ≤ ‖x‖ := by
  rw [inv_smul_radialClip_smul hr, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (le_max_left _ _))

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem tendsto_inv_smul_radialClip (x : E) :
    Tendsto (fun r : ℝ => r⁻¹ • radialClip (r • x)) (𝓝[>] 0) (𝓝 x) := by
  have h0 : Tendsto (fun r : ℝ => (max 1 ‖r • x‖)⁻¹ • x) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous fun r : ℝ => (max 1 ‖r • x‖)⁻¹ • x :=
      ((by fun_prop : Continuous fun r : ℝ => max 1 ‖r • x‖).inv₀ fun r => by positivity).smul
        continuous_const
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine h0.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using (inv_smul_radialClip_smul hr x).symm

/-- The truncated variances, on the original scale, converge to the variances. -/
theorem tendsto_clippedVarianceAlong (h2 : Integrable (fun x : E => ‖x‖ ^ 2) P) (t : E) :
    Tendsto (fun r : ℝ => (r⁻¹) ^ 2 * clippedVarianceAlong (P.map (r • ·)) t) (𝓝[>] 0)
      (𝓝 (Var[fun x => ⟪x, t⟫; P])) := by
  have hm : MemLp (fun x : E => x) 2 P :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 h2
  have hmt : MemLp (fun x : E => ⟪x, t⟫) 2 P := hm.inner_const t
  have hb : ∀ r : ℝ, 0 < r → ∀ x : E, |⟪r⁻¹ • radialClip (r • x), t⟫| ≤ ‖x‖ * ‖t‖ := fun r hr x =>
    (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_inv_smul_radialClip_le hr x)
  have hc : ∀ r : ℝ, Continuous fun x : E => ⟪r⁻¹ • radialClip (r • x), t⟫ := fun r => by fun_prop
  have l1 : Tendsto (fun r : ℝ => ∫ x, ⟪r⁻¹ • radialClip (r • x), t⟫ ∂P) (𝓝[>] 0)
      (𝓝 (∫ x, ⟪x, t⟫ ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖x‖ * ‖t‖)
      (Eventually.of_forall fun r => (hc r).aestronglyMeasurable) ?_
      ((hm.integrable one_le_two).norm.mul_const _)
      (ae_of_all _ fun x => (tendsto_inv_smul_radialClip x).inner tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with r hr using ae_of_all _ (hb r hr)
  have l2 : Tendsto (fun r : ℝ => ∫ x, ⟪r⁻¹ • radialClip (r • x), t⟫ ^ 2 ∂P) (𝓝[>] 0)
      (𝓝 (∫ x, ⟪x, t⟫ ^ 2 ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖x‖ ^ 2 * ‖t‖ ^ 2)
      (Eventually.of_forall fun r => ((hc r).pow 2).aestronglyMeasurable) ?_ (h2.mul_const _)
      (ae_of_all _ fun x => ((tendsto_inv_smul_radialClip x).inner tendsto_const_nhds).pow 2)
    filter_upwards [self_mem_nhdsWithin] with r hr
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    gcongr; exact hb r hr x
  have h3 := l2.sub (l1.pow 2)
  have e0 : Var[fun x => ⟪x, t⟫; P] = ∫ x, ⟪x, t⟫ ^ 2 ∂P - (∫ x, ⟪x, t⟫ ∂P) ^ 2 := by
    rw [variance_eq_sub hmt]; rfl
  rw [e0]
  refine h3.congr fun r => ?_
  rw [clippedVarianceAlong, variance_eq_sub (memLp_inner_radialClip _ t)]
  simp only [Pi.pow_apply]
  rw [integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [real_inner_smul_left, mul_pow]
  rw [integral_const_mul, integral_const_mul]
  ring

/-- **Finite second moments suffice in every finite dimension**: `P` is attracted to every Gaussian
law with the covariance of `P`, if this covariance is not zero. -/
theorem inDomainOfAttraction_gaussian_of_integrable_sq {Q : Measure E} {b : E}
    {C : E →L[ℝ] E →L[ℝ] ℝ} (hQ : HasLevyTriplet Q b C 0) (hC : C ≠ 0)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) P) (hcov : ∀ t, C t t = Var[fun x => ⟪x, t⟫; P]) :
    InDomainOfAttraction P Q := by
  have hP : IsNondegenerate P := by
    intro x hx
    refine hC (ContinuousLinearMap.ext fun s => ContinuousLinearMap.ext fun t => ?_)
    have h0 : ∀ t, C t t = 0 := fun t => by rw [hcov, hx, variance_dirac]
    have h1 := h0 (s + t)
    simp only [map_add, add_apply, h0] at h1
    have := hQ.symm s t
    simp only [zero_apply]; linarith
  refine (inDomainOfAttraction_gaussian_iff hQ hC).2
    ⟨(tendsto_tail_iff hP).2 (tendsto_tail_of_integrable_sq hP h2), fun t => ?_⟩
  have hs : Tendsto (fun r : ℝ => (r⁻¹) ^ 2 * clippedVariance (P.map (r • ·))) (𝓝[>] 0)
      (𝓝 (∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i))) := by
    have := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      tendsto_clippedVarianceAlong h2 (stdOrthonormalBasis ℝ E i)
    simp only [← hcov] at this
    refine this.congr fun r => ?_
    rw [clippedVariance_eq_sum, Finset.mul_sum]
  have hT : ∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) ≠ 0 :=
    (trace_pos hQ.nonneg hQ.symm hC).ne'
  have hd := tendsto_clippedVarianceAlong h2 t
  rw [← hcov] at hd
  refine (hd.div hs hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have : (r⁻¹) ^ 2 ≠ 0 := pow_ne_zero _ (inv_ne_zero (ne_of_gt hr))
  exact mul_div_mul_left _ _ this

end InfinitelyDivisible
