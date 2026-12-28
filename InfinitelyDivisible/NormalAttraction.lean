/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.StableCLT

/-!
# The domain of attraction of Gaussian laws

* `clippedVariance κ`: the variance `∫ ‖radialClip x - m‖² κ(dx)` of the truncated variable. For the law of `r • X`
  this is `r²` times the variance of `X` after projection to the ball of radius `1 / r`.
* `inDomainOfAttraction_gaussian_iff`: a law on a finite-dimensional space is attracted to a
  Gaussian law with covariance `C ≠ 0` if and only if, as `r ↓ 0`,
  `P(‖X‖ > 1 / r) / clippedVariance (law of r • X) → 0` and the normalized covariances of the truncated
  variables converge to the normalized covariance `C`. Finite second moments are not needed.
-/

open Complex (I)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### The truncated variance -/

/-- The variance of the truncated variable, `∫ ‖radialClip x‖² κ(dx) - ‖∫ radialClip x κ(dx)‖²`. -/
noncomputable def clippedVariance (κ : Measure E) : ℝ := ∫ x, ‖radialClip x‖ ^ 2 ∂κ - ‖clippedMean κ‖ ^ 2

/-- The variance of the truncated variable in the direction `t`. -/
noncomputable def clippedVarianceAlong (κ : Measure E) (t : E) : ℝ := Var[fun x => ⟪radialClip x, t⟫; κ]

variable {κ P : Measure E} [IsProbabilityMeasure κ] [IsProbabilityMeasure P]

theorem clippedVariance_eq_sum (κ : Measure E) [IsProbabilityMeasure κ] :
    clippedVariance κ = ∑ i, clippedVarianceAlong κ (stdOrthonormalBasis ℝ E i) := by
  have h1 : ∀ i, clippedVarianceAlong κ (stdOrthonormalBasis ℝ E i) =
      ∫ x, ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫ ^ 2 ∂κ -
        ⟪clippedMean κ, stdOrthonormalBasis ℝ E i⟫ ^ 2 := fun i => by
    rw [clippedVarianceAlong, variance_eq_sub (memLp_inner_radialClip κ _), inner_clippedMean]; rfl
  simp only [clippedVariance, h1, Finset.sum_sub_distrib, norm_radialClip_sq]
  rw [integral_levyWeight_eq_sum, ← (stdOrthonormalBasis ℝ E).sum_sq_inner_left (clippedMean κ)]

theorem integral_norm_radialClip_sub_sq (κ : Measure E) [IsProbabilityMeasure κ] (a : E) :
    ∫ x, ‖radialClip x - a‖ ^ 2 ∂κ = clippedVariance κ + ‖clippedMean κ - a‖ ^ 2 := by
  have i1 : Integrable (fun x : E => ‖radialClip x‖ ^ 2) κ :=
    integrable_of_continuous_bounded κ (c := 1) (by fun_prop) fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (norm_nonneg _) (norm_radialClip_le_one x)
  have i2 : Integrable (fun x : E => 2 * ⟪radialClip x, a⟫) κ :=
    ((memLp_inner_radialClip κ a).integrable one_le_two).const_mul 2
  have h1 : ∀ x : E, ‖radialClip x - a‖ ^ 2 = ‖radialClip x‖ ^ 2 - 2 * ⟪radialClip x, a⟫ + ‖a‖ ^ 2 := fun x =>
    norm_sub_sq_real _ _
  have h2 : ∫ x, (‖radialClip x‖ ^ 2 - 2 * ⟪radialClip x, a⟫ + ‖a‖ ^ 2) ∂κ =
      ∫ x, (‖radialClip x‖ ^ 2 - 2 * ⟪radialClip x, a⟫) ∂κ + ∫ _, ‖a‖ ^ 2 ∂κ :=
    integral_add (i1.sub i2) (integrable_const _)
  simp only [h1]
  rw [h2, integral_sub i1 i2, integral_const_mul, ← inner_clippedMean, norm_sub_sq_real, clippedVariance]
  simp; ring

theorem clippedVariance_eq_integral (κ : Measure E) [IsProbabilityMeasure κ] :
    clippedVariance κ = ∫ x, ‖radialClip x - clippedMean κ‖ ^ 2 ∂κ := by
  rw [integral_norm_radialClip_sub_sq]; simp

theorem clippedVariance_nonneg (κ : Measure E) [IsProbabilityMeasure κ] : 0 ≤ clippedVariance κ := by
  rw [clippedVariance_eq_integral]; exact integral_nonneg fun x => by positivity

theorem clippedVariance_le (κ : Measure E) [IsProbabilityMeasure κ] (a : E) :
    clippedVariance κ ≤ ∫ x, ‖radialClip x - a‖ ^ 2 ∂κ := by
  rw [integral_norm_radialClip_sub_sq]; linarith [sq_nonneg ‖clippedMean κ - a‖]

theorem integral_map_smul' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : Measure E) (r : ℝ) {f : E → F} (hf : Continuous f) :
    ∫ x, f x ∂(P.map (r • ·)) = ∫ x, f (r • x) ∂P :=
  integral_map (measurable_smul_const r).aemeasurable hf.aestronglyMeasurable

theorem continuous_clippedVariance_map (P : Measure E) [IsProbabilityMeasure P] :
    Continuous fun r : ℝ => clippedVariance (P.map (r • ·)) := by
  have h1 : ∀ r : ℝ, clippedVariance (P.map (r • ·)) =
      ∫ x, ‖radialClip (r • x)‖ ^ 2 ∂P - ‖∫ x, radialClip (r • x) ∂P‖ ^ 2 := fun r => by
    rw [clippedVariance, clippedMean, integral_map_smul' P r (by fun_prop), integral_map_smul' P r (by fun_prop)]
  simp only [h1]
  have hc : Continuous fun r : ℝ => ∫ x, radialClip (r • x) ∂P :=
    continuous_of_dominated (bound := fun _ => 1)
      (fun r => Continuous.aestronglyMeasurable (by fun_prop))
      (fun r => ae_of_all _ fun x => norm_radialClip_le_one _)
      (integrable_const _) (ae_of_all _ fun x => by fun_prop)
  refine Continuous.sub ?_ (hc.norm.pow 2)
  · refine continuous_of_dominated (bound := fun _ => 1)
      (fun r => Continuous.aestronglyMeasurable (by fun_prop)) (fun r => ae_of_all _ fun x => ?_)
      (integrable_const _) (ae_of_all _ fun x => by fun_prop)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_one₀ (norm_nonneg _) (norm_radialClip_le_one _)

theorem clippedVariance_map_zero (P : Measure E) :
    clippedVariance (P.map ((0 : ℝ) • ·)) = 0 := by
  rw [clippedVariance, clippedMean, integral_map_smul' P 0 (by fun_prop), integral_map_smul' P 0 (by fun_prop)]
  simp

/-- The truncated variance of a law that is not a point mass is positive at high levels. -/
theorem clippedVariance_map_pos (hP : IsNondegenerate P) :
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → 0 < clippedVariance (P.map (r • ·)) := by
  obtain ⟨R, hR0, hR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_normTailMass_atTop P).eventually (gt_mem_nhds one_pos))).exists
  refine ⟨(2 * R)⁻¹, by positivity, fun r hr hr1 => ?_⟩
  refine lt_of_le_of_ne (clippedVariance_nonneg _) fun h0 => ?_
  set m := clippedMean (P.map (r • ·))
  have hi : Integrable (fun x : E => ‖radialClip (r • x) - m‖ ^ 2) P :=
    integrable_of_continuous_bounded P (c := (1 + ‖m‖) ^ 2) (by fun_prop) fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_radialClip_le_one _)
  have hae : ∀ᵐ x ∂P, radialClip (r • x) = m := by
    rw [clippedVariance_eq_integral, integral_map_smul' P r (f := fun x => ‖radialClip x - m‖ ^ 2) (by fun_prop)]
      at h0
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => by positivity) hi).1 h0.symm] with x hx
    have hx : ‖radialClip (r • x) - m‖ ^ 2 = 0 := hx
    rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hx
  have hm : ‖m‖ < 1 := by
    by_contra hm
    have : ∀ᵐ x ∂P, x ∈ {x : E | R < ‖x‖} := by
      filter_upwards [hae] with x hx
      by_contra hxR
      have hxR : ‖x‖ ≤ R := not_lt.1 hxR
      have h1 : ‖m‖ ≤ r * ‖x‖ := by
        rw [← hx]; refine (norm_radialClip_le _).trans_eq ?_
        rw [norm_smul, Real.norm_of_nonneg hr.le]
      have h2 : r * ‖x‖ ≤ (2 * R)⁻¹ * R := by gcongr
      have h3 : (2 * R)⁻¹ * R = 1 / 2 := by field_simp
      linarith
    have h1 : normTailMass P R = 1 := by
      have h2 : P {x : E | R < ‖x‖} = 1 := by
        rw [← measure_univ (μ := P)]
        exact measure_congr (by filter_upwards [this] with x hx; exact iff_of_true hx (mem_univ x))
      rw [normTailMass, measureReal_def, h2, ENNReal.toReal_one]
    linarith
  have hconst : ∀ᵐ x ∂P, x = r⁻¹ • m := by
    filter_upwards [hae] with x hx
    have h1 : ‖r • x‖ ≤ 1 := by
      by_contra h
      rw [← hx, radialClip_eq_dir (not_le.1 h).le, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith [not_le.1 h])] at hm
      exact lt_irrefl _ hm
    rw [← hx, radialClip_of_norm_le h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  refine hP (r⁻¹ • m) ?_
  calc P = P.map id := Measure.map_id.symm
    _ = P.map fun _ => r⁻¹ • m := Measure.map_congr hconst
    _ = Measure.dirac (r⁻¹ • m) := by simp [Measure.map_const]

/-- Comparison of the truncated variances at two levels. -/
theorem clippedVariance_map_div_le {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    clippedVariance (P.map ((r / ε) • ·)) ≤
      2 * ε⁻¹ ^ 2 * clippedVariance (P.map (r • ·)) + 8 * ε⁻¹ ^ 2 * normTailMass P (ε / r) := by
  set m := clippedMean (P.map (r • ·))
  have hε2 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε1
  refine (clippedVariance_le _ (ε⁻¹ • m)).trans ?_
  rw [integral_map_smul' P (r / ε) (f := fun x => ‖radialClip x - ε⁻¹ • m‖ ^ 2) (by fun_prop)]
  have hi : Integrable (fun x : E => ‖radialClip (r • x) - m‖ ^ 2) P :=
    integrable_of_continuous_bounded P (c := (1 + ‖m‖) ^ 2) (by fun_prop) fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      gcongr
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_radialClip_le_one _)
  have hi2 : Integrable (indicator {x : E | ε / r < ‖x‖} fun _ => (1 : ℝ)) P :=
    (integrable_const _).indicator (measurableSet_norm_gt _)
  have hpt : ∀ x : E, ‖radialClip ((r / ε) • x) - ε⁻¹ • m‖ ^ 2 ≤ 2 * ε⁻¹ ^ 2 * ‖radialClip (r • x) - m‖ ^ 2 +
      8 * ε⁻¹ ^ 2 * indicator {x : E | ε / r < ‖x‖} (fun _ => (1 : ℝ)) x := by
    intro x
    have h1 : radialClip ((r / ε) • x) - ε⁻¹ • m =
        ε⁻¹ • (radialClip (r • x) - m) + (radialClip ((r / ε) • x) - ε⁻¹ • radialClip (r • x)) := by
      rw [smul_sub]; abel
    have h2 : ‖radialClip ((r / ε) • x) - ε⁻¹ • radialClip (r • x)‖ ^ 2 ≤
        4 * ε⁻¹ ^ 2 * indicator {x : E | ε / r < ‖x‖} (fun _ => (1 : ℝ)) x := by
      by_cases hx : ε / r < ‖x‖
      · rw [indicator_of_mem (by exact hx), mul_one, show 4 * ε⁻¹ ^ 2 = (ε⁻¹ + ε⁻¹) ^ 2 by ring]
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add
          ((norm_radialClip_le_one _).trans hε2) ?_)) 2
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (norm_radialClip_le_one _)
      · have hx : ‖x‖ ≤ ε / r := not_lt.1 hx
        have h3 : r * ‖x‖ ≤ ε := by rwa [le_div_iff₀ hr, mul_comm] at hx
        rw [radialClip_of_norm_le (x := r • x) (by
            rw [norm_smul, Real.norm_of_nonneg hr.le]; linarith),
          radialClip_of_norm_le (x := (r / ε) • x) (by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hε]
            exact h3), smul_smul, div_eq_inv_mul, sub_self, norm_zero,
          indicator_of_notMem (by exact not_lt.2 hx)]
        simp
    calc _ ≤ (‖ε⁻¹ • (radialClip (r • x) - m)‖ + ‖radialClip ((r / ε) • x) - ε⁻¹ • radialClip (r • x)‖) ^ 2 := by
          rw [h1]; gcongr; exact norm_add_le _ _
      _ ≤ 2 * (‖ε⁻¹ • (radialClip (r • x) - m)‖ ^ 2 + ‖radialClip ((r / ε) • x) - ε⁻¹ • radialClip (r • x)‖ ^ 2) :=
          add_sq_le
      _ ≤ _ := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ ε⁻¹), mul_pow]
          linarith
  calc _ ≤ ∫ x, (2 * ε⁻¹ ^ 2 * ‖radialClip (r • x) - m‖ ^ 2 +
        8 * ε⁻¹ ^ 2 * indicator {x : E | ε / r < ‖x‖} (fun _ => (1 : ℝ)) x) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          ((hi.const_mul _).add (hi2.const_mul _)) (ae_of_all _ hpt)
    _ = _ := by
      rw [integral_add (hi.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
        integral_indicator (measurableSet_norm_gt _), setIntegral_const, clippedVariance_eq_integral,
        integral_map_smul' P r (f := fun x => ‖radialClip x - m‖ ^ 2) (by fun_prop), normTailMass]
      simp

/-! ### The conditions -/

/-- The condition for attraction to a Gaussian law with covariance `C`: jumps are negligible with
respect to the truncated variance, and the shape of the truncated covariance converges. -/
structure GaussianAttraction (P : Measure E) (C : E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  tail : Tendsto (fun r : ℝ => normTailMass P r⁻¹ / clippedVariance (P.map (r • ·))) (𝓝[>] 0) (𝓝 0)
  shape : ∀ t, Tendsto (fun r : ℝ => clippedVarianceAlong (P.map (r • ·)) t / clippedVariance (P.map (r • ·))) (𝓝[>] 0)
    (𝓝 (C t t / ∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)))

omit [BorelSpace E] [MeasurableSpace E] in
theorem trace_pos {C : E →L[ℝ] E →L[ℝ] ℝ} (hC : ∀ t, 0 ≤ C t t) (hs : ∀ s t, C s t = C t s)
    (h0 : C ≠ 0) : 0 < ∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hC _) fun h => h0 ?_
  have h1 : ∀ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hC _).1 h.symm i (Finset.mem_univ i)
  have h2 : ∀ i j, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j) = 0 := fun i j => by
    have a1 := hC (stdOrthonormalBasis ℝ E i + stdOrthonormalBasis ℝ E j)
    have a2 := hC (stdOrthonormalBasis ℝ E i - stdOrthonormalBasis ℝ E j)
    simp only [map_add, map_sub, add_apply, sub_apply, h1,
      hs (stdOrthonormalBasis ℝ E j) (stdOrthonormalBasis ℝ E i)] at a1 a2
    linarith
  ext s t
  rw [← (stdOrthonormalBasis ℝ E).sum_repr s, ← (stdOrthonormalBasis ℝ E).sum_repr t]
  simp [sum_apply, smul_apply, h2]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Convergence to zero away from the origin follows from the tails. -/
theorem tendstoAwayFromZero_zero_of_normTailMass {ι : Type*} {l : Filter ι} {κ : ι → Measure E}
    [∀ n, IsFiniteMeasure (κ n)] (h : ∀ ε > 0, Tendsto (fun n => normTailMass (κ n) ε) l (𝓝 0)) :
    TendstoAwayFromZero κ l 0 := by
  rintro f hf ⟨c, hc⟩ ⟨ε, hε, hf0⟩
  rw [integral_zero_measure]
  refine squeeze_zero_norm (a := fun n => c * normTailMass (κ n) (ε / 2)) (fun n => ?_) (by
    simpa using (h (ε / 2) (by positivity)).const_mul c)
  have hi : Integrable (indicator {x : E | ε / 2 < ‖x‖} fun _ => c) (κ n) :=
    (integrable_const _).indicator (measurableSet_norm_gt _)
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun x => ?_)).trans_eq ?_
  · by_cases hx : ε / 2 < ‖x‖
    · rw [indicator_of_mem (by exact hx)]; exact hc x
    · rw [indicator_of_notMem (by exact hx), hf0 x (by linarith [not_lt.1 hx]), norm_zero]
  · rw [integral_indicator (measurableSet_norm_gt _), setIntegral_const, normTailMass, smul_eq_mul, mul_comm]

/-- The tail condition holds at every multiple of the level. -/
theorem tendsto_tail_div_clippedVariance (hpos : ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → 0 < clippedVariance (P.map (r • ·)))
    (h : Tendsto (fun r : ℝ => normTailMass P r⁻¹ / clippedVariance (P.map (r • ·))) (𝓝[>] 0) (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun r : ℝ => normTailMass P (ε / r) / clippedVariance (P.map (r • ·))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r₀, hr₀, hp⟩ := hpos
  have hsm : ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ δ := fun δ hδ =>
    mem_of_superset (Ioc_mem_nhdsGT hδ) fun r hr => hr
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      Tendsto (fun r : ℝ => normTailMass P (ε / r) / clippedVariance (P.map (r • ·))) (𝓝[>] 0) (𝓝 0) := by
    intro ε hε hε1
    have hsc : Tendsto (fun r : ℝ => r / ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((continuous_id.div_const ε).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact div_pos hr hε
    have h1 := h.comp hsc
    refine squeeze_zero' ?_ ?_ (by simpa using h1.const_mul (4 * ε⁻¹ ^ 2))
    · exact Eventually.of_forall fun r => div_nonneg (normTailMass_nonneg _ _) (clippedVariance_nonneg _)
    · filter_upwards [hsm r₀ hr₀, hsm (r₀ * ε) (by positivity),
        h1.eventually (gt_mem_nhds (show 0 < ε ^ 2 / 16 by positivity))] with r hr hr' hr2
      simp only [Function.comp_apply, inv_div] at hr2 ⊢
      have hs1 := hp r hr.1 hr.2
      have hs2 := hp (r / ε) (div_pos hr.1 hε) ((div_le_iff₀ hε).2 hr'.2)
      have h2 := clippedVariance_map_div_le (P := P) hr.1 hε hε1
      have h3 : normTailMass P (ε / r) ≤ ε ^ 2 / 16 * clippedVariance (P.map ((r / ε) • ·)) :=
        ((div_lt_iff₀ hs2).1 hr2).le
      have h4 : 8 * ε⁻¹ ^ 2 * normTailMass P (ε / r) ≤ 1 / 2 * clippedVariance (P.map ((r / ε) • ·)) := by
        calc _ ≤ 8 * ε⁻¹ ^ 2 * (ε ^ 2 / 16 * clippedVariance (P.map ((r / ε) • ·))) := by gcongr
          _ = _ := by field_simp; norm_num
      rw [mul_div_assoc', div_le_div_iff₀ hs1 hs2]
      have h5 : clippedVariance (P.map ((r / ε) • ·)) ≤ 4 * ε⁻¹ ^ 2 * clippedVariance (P.map (r • ·)) := by linarith
      calc _ ≤ normTailMass P (ε / r) * (4 * ε⁻¹ ^ 2 * clippedVariance (P.map (r • ·))) := by
            gcongr; exact normTailMass_nonneg _ _
        _ = _ := by ring
  rcases le_total ε 1 with h1 | h1
  · exact key ε hε h1
  · refine squeeze_zero' ?_ ?_ (key 1 one_pos le_rfl)
    · exact Eventually.of_forall fun r => div_nonneg (normTailMass_nonneg _ _) (clippedVariance_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr : 0 < r := hr
      have := clippedVariance_nonneg (P.map (r • ·))
      gcongr
      exact normTailMass_anti (finiteTails_of_isFiniteMeasure P) (by positivity) (by gcongr)

/-! ### Sufficiency -/

/-- Norming constants with `clippedVariance (law of r n • X) = T / n`. -/
theorem exists_norming_clippedVariance (hP : IsNondegenerate P) {T : ℝ} (hT : 0 < T) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, clippedVariance (P.map (r n • ·)) = T / n := by
  obtain ⟨r₀, hr₀, hp⟩ := clippedVariance_map_pos hP
  have hc := continuous_clippedVariance_map P
  have h0 := clippedVariance_map_zero P
  have hT0 : Tendsto (fun n : ℕ => T / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat T
  have h1 : ∀ᶠ n : ℕ in atTop, ∃ r, 0 < r ∧ r ≤ r₀ ∧ clippedVariance (P.map (r • ·)) = T / n := by
    filter_upwards [hT0.eventually (ge_mem_nhds (hp r₀ hr₀ le_rfl)), eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    obtain ⟨r, hr, hr2⟩ := intermediate_value_Icc hr₀.le hc.continuousOn
      (show T / n ∈ Icc _ _ from ⟨by simp only [h0]; positivity, hn⟩)
    refine ⟨r, lt_of_le_of_ne hr.1 fun h => ?_, hr.2, hr2⟩
    simp only [← h, h0] at hr2
    exact (div_pos hT hn').ne hr2
  classical
  let r : ℕ → ℝ := fun n => if h : ∃ r, 0 < r ∧ r ≤ r₀ ∧ clippedVariance (P.map (r • ·)) = T / n then
    h.choose else 1
  have hr : ∀ᶠ n in atTop, 0 < r n ∧ r n ≤ r₀ ∧ clippedVariance (P.map (r n • ·)) = T / n := by
    filter_upwards [h1] with n hn
    simp only [r, dite_eq_left hn]
    exact hn.choose_spec
  refine ⟨r, fun n => ?_, ?_, hr.mono fun n hn => hn.2.2⟩
  · by_cases hn : ∃ r, 0 < r ∧ r ≤ r₀ ∧ clippedVariance (P.map (r • ·)) = T / n
    · simp only [r, dite_eq_left hn]; exact hn.choose_spec.1
    · simp only [r, dite_eq_right hn]; exact one_pos
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    by_cases hδr : δ ≤ r₀
    · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨δ, ⟨le_rfl, hδr⟩⟩
        (hc.continuousOn (s := Icc δ r₀))
      have hxp := hp x (hδ.trans_le hx.1) hx.2
      filter_upwards [hr, hT0.eventually (gt_mem_nhds hxp)] with n hn hn2
      rw [Real.dist_eq, sub_zero, abs_of_pos hn.1]
      by_contra hcon
      have := hmin (show r n ∈ Icc δ r₀ from ⟨not_lt.1 hcon, hn.2.1⟩)
      simp only [mem_ofPred_eq, hn.2.2] at this
      linarith
    · filter_upwards [hr] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos hn.1]
      linarith [hn.2.1]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem modifiedCovariance_zero (C : E →L[ℝ] E →L[ℝ] ℝ) (t : E) : modifiedCovariance C 0 t t = C t t := by simp [modifiedCovariance]

variable {Q : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ}

theorem GaussianAttraction.isNondegenerate (hQ : HasLevyTriplet Q b C 0) (hC : C ≠ 0)
    (h : GaussianAttraction P C) : IsNondegenerate P := by
  rintro x rfl
  have hT := trace_pos hQ.nonneg hQ.symm hC
  have h1 : ∀ r : ℝ, clippedVariance ((Measure.dirac x).map (r • ·)) = 0 := fun r => by
    rw [Measure.map_dirac' (measurable_smul_const r), clippedVariance, clippedMean]; simp
  have h2 := tendsto_finsetSum Finset.univ fun i _ => h.shape (stdOrthonormalBasis ℝ E i)
  simp only [h1, div_zero, Finset.sum_const_zero] at h2
  rw [← Finset.sum_div, div_self hT.ne'] at h2
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h2)

theorem GaussianAttraction.inDomainOfAttraction (hQ : HasLevyTriplet Q b C 0) (hC : C ≠ 0)
    (h : GaussianAttraction P C) : InDomainOfAttraction P Q := by
  have hT := trace_pos hQ.nonneg hQ.symm hC
  have hP := h.isNondegenerate hQ hC
  set T := ∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)
  obtain ⟨r, hr, hr0, hrs⟩ := exists_norming_clippedVariance hP hT
  have hr0' : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hr0, Eventually.of_forall hr⟩
  refine ⟨r, fun n => b - (n : ℝ) • clippedMean (P.map (r n • ·)), hr,
    (attractedTo_iff_arrayLimitConditions hr hr0 hQ).2 ⟨?_, fun t => ?_, ?_⟩⟩
  · refine tendsto_const_nhds.congr fun n => ?_
    simp [iidArray, Nat.cast_smul_eq_nsmul]
  · rw [modifiedCovariance_zero]
    have h1 := ((h.shape t).comp hr0').const_mul T
    rw [mul_div_cancel₀ _ hT.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [hrs, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    simp only [Function.comp_apply, hn, iidArray, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    change _ = n * clippedVarianceAlong _ t
    field_simp
  · refine tendstoAwayFromZero_zero_of_normTailMass fun ε hε => ?_
    have h1 := ((tendsto_tail_div_clippedVariance (clippedVariance_map_pos hP) h.tail hε).comp hr0').const_mul T
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hrs, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [normTailMass_rowSum]
    simp only [Function.comp_apply, hn, iidArray, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, normTailMass_map_smul P (hr n)]
    field_simp

/-! ### Necessity -/

/-- The norming constants of a nondegenerate limit have ratios tending to one. -/
theorem AttractedTo.tendsto_ratio [IsProbabilityMeasure Q] (hQ : IsNondegenerate Q) {r : ℕ → ℝ}
    {c : ℕ → E} (hr : ∀ n, 0 < r n) (h : AttractedTo P Q r c) :
    Tendsto (fun n => r (n + 1) / r n) atTop (𝓝 1) := by
  let R : ℕ → ProbabilityMeasure E := fun n => ⟨affineLaw (convPow P n) (r n) (c n), inferInstance⟩
  let Q' : ProbabilityMeasure E := ⟨Q, inferInstance⟩
  have hr0 := h.tendsto_zero hQ hr
  have h1 : ∀ t, Tendsto (fun n => charFun (affineLaw (R n : Measure E) (r (n + 1) / r n)
      (c (n + 1) - (r (n + 1) / r n) • c n)) t) atTop (𝓝 (charFun (Q' : Measure E) t)) := by
    intro t
    have h2 := (h t).comp (tendsto_add_atTop_nat 1)
    have h3 : Tendsto (fun n => charFun P (r (n + 1) • t)) atTop (𝓝 1) := by
      have : Tendsto (fun n => r (n + 1) • t) atTop (𝓝 0) := by
        simpa using (hr0.comp (tendsto_add_atTop_nat 1)).smul_const t
      simpa [Function.comp_def] using ((continuous_charFun (μ := P)).tendsto 0).comp this
    have h4 := h2.div h3 one_ne_zero
    rw [div_one] at h4
    refine h4.congr' ?_
    filter_upwards [h3.eventually_ne one_ne_zero] with n hn
    simp only [Pi.div_apply, Function.comp_apply]
    have e : affineLaw (R n : Measure E) (r (n + 1) / r n) (c (n + 1) - (r (n + 1) / r n) • c n) =
        affineLaw (convPow P n) (r (n + 1)) (c (n + 1)) := by
      change affineLaw (affineLaw _ _ _) _ _ = _
      rw [affineLaw_affineLaw, div_mul_cancel₀ _ (hr n).ne', add_sub_cancel]
    rw [e, charFun_affineLaw_convPow, charFun_affineLaw_convPow, pow_succ]
    field_simp
  obtain ⟨r₀, hr₀, c₀, h2, -, h3⟩ := convergence_of_types (P := R) (Q := Q') (Q' := Q')
    (fun n => div_pos (hr _) (hr _)) h h1 hQ hQ
  have h4 : affineLaw Q 1 0 = affineLaw Q r₀ c₀ := by rw [affineLaw_one_zero]; exact h3
  rwa [← (affine_unique hQ one_pos hr₀ h4).1] at h2

/-- Along every sequence of scales, there are row sizes for which the sums converge. -/
theorem AttractedTo.exists_rows [IsProbabilityMeasure Q] (hQ : IsNondegenerate Q) {r : ℕ → ℝ}
    {c : ℕ → E} (hr : ∀ n, 0 < r n) (h : AttractedTo P Q r c) {s : ℕ → ℝ} (hs : ∀ k, 0 < s k)
    (hs0 : Tendsto s atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, ∃ d : ℕ → E, ∀ t, Tendsto (fun k => charFun (affineLaw (convPow P (m k)) (s k) (d k)) t)
      atTop (𝓝 (charFun Q t)) := by
  classical
  have hr0 := h.tendsto_zero hQ hr
  have hex : ∀ k, ∃ m, r m < s k := fun k => (hr0.eventually (gt_mem_nhds (hs k))).exists
  let M : ℕ → ℕ := fun k => Nat.find (hex k)
  have hM1 : ∀ k, r (M k) < s k := fun k => Nat.find_spec (hex k)
  have hM2 : ∀ k j, j < M k → s k ≤ r j := fun k j hj => not_lt.1 (Nat.find_min (hex k) hj)
  have hMtop : Tendsto M atTop atTop := by
    rw [tendsto_atTop]
    intro K
    have h1 : ∀ᶠ k in atTop, ∀ j ∈ Finset.range K, s k < r j :=
      (Finset.eventually_all _).2 fun j _ => hs0.eventually (gt_mem_nhds (hr j))
    filter_upwards [h1] with k hk
    by_contra hcon
    exact lt_asymm (hk _ (Finset.mem_range.2 (not_le.1 hcon))) (hM1 k)
  let m : ℕ → ℕ := fun k => M k - 1
  have hmtop : Tendsto m atTop atTop := (tendsto_sub_atTop_nat 1).comp hMtop
  have hratio : Tendsto (fun k => s k / r (m k)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ((h.tendsto_ratio hQ hr).comp hmtop)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hMtop.eventually_ge_atTop 1] with k hk
      have e : m k + 1 = M k := Nat.sub_add_cancel hk
      simp only [Function.comp_apply, e]
      have := hr (m k)
      gcongr
      exact (hM1 k).le
    · filter_upwards [hMtop.eventually_ge_atTop 1] with k hk
      rw [div_le_one (hr _)]
      exact hM2 k _ (Nat.sub_lt hk one_pos)
  refine ⟨m, fun k => (s k / r (m k)) • c (m k), fun t => ?_⟩
  let R : ℕ → ProbabilityMeasure E := fun k =>
    ⟨affineLaw (convPow P (m k)) (r (m k)) (c (m k)), inferInstance⟩
  let Q' : ProbabilityMeasure E := ⟨Q, inferInstance⟩
  have h1 := tendsto_charFun_of_tendsto (P := R) (Q := Q') (fun t => (h t).comp hmtop)
    (x := fun k => (s k / r (m k)) • t) (x₀ := t) (by simpa using hratio.smul_const t)
  refine h1.congr fun k => ?_
  change charFun (affineLaw _ _ _) _ = _
  rw [charFun_affineLaw_convPow, charFun_affineLaw_convPow, smul_smul,
    mul_div_cancel₀ _ (hr (m k)).ne', real_inner_smul_right, real_inner_smul_left]

theorem InDomainOfAttraction.gaussianAttraction (hQ : HasLevyTriplet Q b C 0) (hC : C ≠ 0)
    (h : InDomainOfAttraction P Q) : GaussianAttraction P C := by
  have hQp := hQ.isProbabilityMeasure
  have hQn : IsNondegenerate Q := hQ.isNondegenerate_iff.2 fun h => hC h.1
  have hT := trace_pos hQ.nonneg hQ.symm hC
  obtain ⟨r, c, hr, hrc⟩ := h
  have key : ∀ s : ℕ → ℝ, (∀ k, 0 < s k) → Tendsto s atTop (𝓝 0) →
      Tendsto (fun k => normTailMass P (s k)⁻¹ / clippedVariance (P.map (s k • ·))) atTop (𝓝 0) ∧
      ∀ t, Tendsto (fun k => clippedVarianceAlong (P.map (s k • ·)) t / clippedVariance (P.map (s k • ·))) atTop
        (𝓝 (C t t / ∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i))) := by
    intro s hs hs0
    obtain ⟨m, d, hm⟩ := hrc.exists_rows hQn hr hs hs0
    have hA : ArrayLimitConditions (iidArray P s) (fun k => Finset.range (m k)) (fun k => -d k) atTop
        b C 0 := by
      refine (tendsto_prod_charFun_iff (isNullArray_iidArray hs hs0) hQ).1 fun t => ?_
      refine (hm t).congr fun k => ?_
      rw [charFun_affineLaw_convPow]
      simp only [iidArray, charFun_map_smul, Finset.prod_const, Finset.card_range, inner_neg_left,
        Complex.ofReal_neg, neg_mul, neg_neg]
      ring
    have hcov : ∀ t, Tendsto (fun k => (m k : ℝ) * clippedVarianceAlong (P.map (s k • ·)) t) atTop (𝓝 (C t t)) := by
      intro t
      have := hA.cov t
      rw [modifiedCovariance_zero] at this
      refine this.congr fun k => ?_
      simp only [iidArray, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rfl
    have hsp : Tendsto (fun k => (m k : ℝ) * clippedVariance (P.map (s k • ·))) atTop
        (𝓝 (∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i))) := by
      refine (tendsto_finsetSum Finset.univ fun i _ => hcov (stdOrthonormalBasis ℝ E i)).congr
        fun k => ?_
      rw [clippedVariance_eq_sum, Finset.mul_sum]
    have htail : Tendsto (fun k => (m k : ℝ) * normTailMass P (s k)⁻¹) atTop (𝓝 0) := by
      have h1 := hA.away (ramp (1 / 2) 1) (continuous_ramp _ _)
        ⟨1, fun x => by rw [abs_of_nonneg (ramp_nonneg _ _ x)]; exact ramp_le_one _ _ x⟩
        ⟨1 / 2, by norm_num, fun x hx => ramp_eq_zero (by norm_num) hx.le⟩
      rw [integral_zero_measure] at h1
      refine squeeze_zero (fun k => mul_nonneg (Nat.cast_nonneg _) (normTailMass_nonneg _ _))
        (fun k => ?_) h1
      have e : (m k : ℝ) * normTailMass P (s k)⁻¹ =
          normTailMass (∑ j ∈ Finset.range (m k), iidArray P s k j) 1 := by
        rw [normTailMass_rowSum]; simp [iidArray, normTailMass_map_smul P (hs k)]
      rw [e, normTailMass, ← integral_indicator_one (measurableSet_norm_gt 1)]
      refine integral_mono ((integrable_const 1).indicator (measurableSet_norm_gt 1))
        (Integrable.of_bound (continuous_ramp _ _).aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (ramp_nonneg _ _ x)]; exact ramp_le_one _ _ x)) fun x => ?_
      by_cases hx : 1 < ‖x‖
      · rw [indicator_of_mem (by exact hx), ramp_eq_one (by norm_num) hx.le]; rfl
      · rw [indicator_of_notMem (by exact hx)]; exact ramp_nonneg _ _ x
    have hm0 : ∀ᶠ k in atTop, (m k : ℝ) ≠ 0 := by
      filter_upwards [hsp.eventually_ne hT.ne'] with k hk h0
      exact hk (by rw [h0, zero_mul])
    refine ⟨?_, fun t => ?_⟩
    · have := htail.div hsp hT.ne'
      rw [zero_div] at this
      refine this.congr' ?_
      filter_upwards [hm0] with k hk
      exact mul_div_mul_left _ _ hk
    · refine ((hcov t).div hsp hT.ne').congr' ?_
      filter_upwards [hm0] with k hk
      exact mul_div_mul_left _ _ hk
  have red : ∀ (f : ℝ → ℝ) (y : ℝ), (∀ s : ℕ → ℝ, (∀ k, 0 < s k) → Tendsto s atTop (𝓝 0) →
      Tendsto (fun k => f (s k)) atTop (𝓝 y)) → Tendsto f (𝓝[>] 0) (𝓝 y) := by
    intro f y hf
    refine tendsto_of_seq_tendsto fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := tendsto_nhdsWithin_iff.1 hu
    classical
    have hv : (fun k => if 0 < u k then u k else 1 / ((k : ℝ) + 1)) =ᶠ[atTop] u := by
      filter_upwards [hu2] with k hk
      exact ite_eq_left hk
    refine (hf (fun k => if 0 < u k then u k else 1 / ((k : ℝ) + 1)) (fun k => ?_)
      (hu1.congr' hv.symm)).congr' (hv.fun_comp f)
    split_ifs with h
    · exact h
    · positivity
  exact ⟨red _ _ fun s hs hs0 => (key s hs hs0).1, fun t => red _ _ fun s hs hs0 => (key s hs hs0).2 t⟩

/-- **The domain of attraction of a Gaussian law** on a finite-dimensional space. -/
theorem inDomainOfAttraction_gaussian_iff (hQ : HasLevyTriplet Q b C 0) (hC : C ≠ 0) :
    InDomainOfAttraction P Q ↔ GaussianAttraction P C :=
  ⟨fun h => h.gaussianAttraction hQ hC, fun h => h.inDomainOfAttraction hQ hC⟩

end InfinitelyDivisible
