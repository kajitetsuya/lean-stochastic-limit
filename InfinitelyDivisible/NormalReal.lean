/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.NormalAttraction

/-!
# The domain of attraction of the normal law on the line

* `tendsto_tail_iff`: for a law that is not a point mass, the tail condition of `GaussianAttraction`
  is the classical condition `y² P(‖X‖ > y) / E min(‖X‖, y)² → 0`.
* `inDomainOfAttraction_gaussianReal_iff`: on the line, this condition characterizes the domain of
  attraction of the normal law (Lévy, Khintchine, and Feller).
* `inDomainOfAttraction_gaussianReal_of_integrable_sq`: finite variance is sufficient.
* `inDomainOfAttraction_gaussianReal_of_isRegularlyVarying`: so is a regularly varying tail of index `-2`, for
  which the variance can be infinite.
-/

open Complex (I)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure E} [IsProbabilityMeasure P]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem mul_norm_radialClip_inv_smul {y : ℝ} (hy : 0 < y) (x : E) :
    y * ‖radialClip (y⁻¹ • x)‖ = min ‖x‖ y := by
  have h1 : ‖y⁻¹ • x‖ = ‖x‖ / y := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hy.le, inv_mul_eq_div]
  rcases le_total ‖x‖ y with hx | hx
  · rw [radialClip_of_norm_le (by rw [h1]; exact (div_le_one hy).2 hx), h1, min_eq_left hx,
      mul_div_cancel₀ _ hy.ne']
  · have h2 : 1 ≤ ‖y⁻¹ • x‖ := by rw [h1]; exact (one_le_div hy).2 hx
    rw [radialClip_eq_dir h2, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith), mul_one,
      min_eq_right hx]

omit [IsProbabilityMeasure P] in
/-- The truncated variance and the truncated second moment. -/
theorem sq_mul_clippedVariance_eq {y : ℝ} (hy : 0 < y) : y ^ 2 * clippedVariance (P.map (y⁻¹ • ·)) =
    clippedMoment P 2 y - (y * ‖clippedMean (P.map (y⁻¹ • ·))‖) ^ 2 := by
  rw [clippedVariance, integral_map_smul' P y⁻¹ (f := fun x => ‖radialClip x‖ ^ 2) (by fun_prop), mul_sub,
    ← integral_const_mul, clippedMoment]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [← mul_pow, mul_norm_radialClip_inv_smul hy]
  · ring

omit [IsProbabilityMeasure P] in
theorem sq_mul_clippedVariance_le {y : ℝ} (hy : 0 < y) :
    y ^ 2 * clippedVariance (P.map (y⁻¹ • ·)) ≤ clippedMoment P 2 y := by
  rw [sq_mul_clippedVariance_eq hy]; linarith [sq_nonneg (y * ‖clippedMean (P.map (y⁻¹ • ·))‖)]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem radialClip_radialClip_smul {r r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) (x : E) :
    radialClip ((r / r') • radialClip (r' • x)) = radialClip (r • x) := by
  have hr : 0 < r := hr'.trans_le h
  have h0 : 1 ≤ r / r' := (one_le_div hr').2 h
  rcases le_total ‖r' • x‖ 1 with hx | hx
  · rw [radialClip_of_norm_le hx, smul_smul, div_mul_cancel₀ _ hr'.ne']
  · have hx0 : 0 < ‖x‖ := by
      by_contra hc
      have : ‖x‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
      rw [norm_smul, this, mul_zero] at hx
      linarith
    have e1 : ‖r' • x‖ = r' * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr'.le]
    have e2 : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    have e3 : ‖(r / r') • radialClip (r' • x)‖ = r / r' := by
      rw [radialClip_eq_dir hx, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (by linarith), mul_one, Real.norm_of_nonneg (by positivity)]
    have h2 : 1 ≤ ‖r • x‖ := by
      rw [e2]; rw [e1] at hx; exact hx.trans (by gcongr)
    rw [radialClip_eq_dir (by rw [e3]; exact h0), e3, radialClip_eq_dir hx, radialClip_eq_dir h2, e1, e2]
    simp only [smul_smul]
    congr 1
    field_simp

/-- Up to a constant, the truncated variance is increasing in the level. -/
theorem sq_mul_clippedVariance_mono {y y' : ℝ} (hy : 0 < y) (h : y ≤ y') :
    y ^ 2 * clippedVariance (P.map (y⁻¹ • ·)) ≤ 4 * (y' ^ 2 * clippedVariance (P.map (y'⁻¹ • ·))) := by
  have hy' : 0 < y' := hy.trans_le h
  set m := clippedMean (P.map (y'⁻¹ • ·))
  have h1 : clippedVariance (P.map (y⁻¹ • ·)) ≤ 4 * (y' / y) ^ 2 * clippedVariance (P.map (y'⁻¹ • ·)) := by
    refine (clippedVariance_le _ (radialClip ((y' / y) • m))).trans ?_
    rw [clippedVariance_eq_integral (P.map (y'⁻¹ • ·)),
      integral_map_smul' P y⁻¹ (f := fun x => ‖radialClip x - radialClip ((y' / y) • m)‖ ^ 2) (by fun_prop),
      integral_map_smul' P y'⁻¹ (f := fun x => ‖radialClip x - m‖ ^ 2) (by fun_prop), ← integral_const_mul]
    have hi : Integrable (fun x : E => ‖radialClip (y'⁻¹ • x) - m‖ ^ 2) P :=
      integrable_of_continuous_bounded P (c := (1 + ‖m‖) ^ 2) (by fun_prop) fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_radialClip_le_one _)
    refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) (hi.const_mul _)
      (ae_of_all _ fun x => ?_)
    have e : y⁻¹ / y'⁻¹ = y' / y := by field_simp
    have h2 := radialClip_radialClip_smul (r := y⁻¹) (r' := y'⁻¹) (by positivity) (by gcongr) x
    simp only
    rw [← h2, e, show 4 * (y' / y) ^ 2 * ‖radialClip (y'⁻¹ • x) - m‖ ^ 2 =
      (2 * ((y' / y) * ‖radialClip (y'⁻¹ • x) - m‖)) ^ 2 by ring]
    gcongr
    refine (norm_radialClip_sub_le _ _).trans_eq ?_
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc _ ≤ y ^ 2 * (4 * (y' / y) ^ 2 * clippedVariance (P.map (y'⁻¹ • ·))) := by gcongr
    _ = _ := by field_simp

theorem norm_clippedMean_le_split {y M δ a : ℝ} (hy : 0 < y) (hM : 0 ≤ M) (hδ : 0 < δ) (ha : 0 < a)
    (hA : clippedMoment P 2 y ≤ a ^ 2) (hG : normTailMass P M ≤ δ ^ 2) :
    y * ‖clippedMean (P.map (y⁻¹ • ·))‖ ≤ M + δ * a := by
  have i1 := integrable_min_pow P 2 hy.le
  have i2 : Integrable (indicator {x : E | M < ‖x‖} fun _ => (1 : ℝ)) P :=
    (integrable_const _).indicator (measurableSet_norm_gt _)
  have hpt : ∀ x : E, y * ‖radialClip (y⁻¹ • x)‖ ≤ M + (δ / a / 2 * min ‖x‖ y ^ 2 +
      a / δ / 2 * indicator {x : E | M < ‖x‖} (fun _ => (1 : ℝ)) x) := by
    intro x
    rw [mul_norm_radialClip_inv_smul hy]
    have hw : 0 ≤ min ‖x‖ y := le_min (norm_nonneg _) hy.le
    by_cases hx : M < ‖x‖
    · rw [indicator_of_mem (by exact hx)]
      have h1 : 0 ≤ (δ / a) * (min ‖x‖ y - a / δ) ^ 2 := by positivity
      have h2 : (δ / a) * (min ‖x‖ y - a / δ) ^ 2 =
          δ / a * min ‖x‖ y ^ 2 - 2 * min ‖x‖ y + a / δ := by field_simp; ring
      linarith
    · rw [indicator_of_notMem (by exact hx)]
      have : 0 ≤ δ / a / 2 * min ‖x‖ y ^ 2 := by positivity
      linarith [min_le_left ‖x‖ y, not_lt.1 hx]
  have hR : Integrable (fun x : E => M + (δ / a / 2 * min ‖x‖ y ^ 2 +
      a / δ / 2 * indicator {x : E | M < ‖x‖} (fun _ => (1 : ℝ)) x)) P :=
    (integrable_const M).add ((i1.const_mul _).add (i2.const_mul _))
  calc y * ‖clippedMean (P.map (y⁻¹ • ·))‖ ≤ ∫ x, y * ‖radialClip (y⁻¹ • x)‖ ∂P := by
        rw [clippedMean, integral_map_smul' P y⁻¹ continuous_radialClip, integral_const_mul]
        gcongr
        exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, (M + (δ / a / 2 * min ‖x‖ y ^ 2 +
          a / δ / 2 * indicator {x : E | M < ‖x‖} (fun _ => (1 : ℝ)) x)) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) hR (ae_of_all _ hpt)
    _ = M + (δ / a / 2 * clippedMoment P 2 y + a / δ / 2 * normTailMass P M) := by
        have e1 : ∫ x, (M + (δ / a / 2 * min ‖x‖ y ^ 2 +
            a / δ / 2 * indicator {x : E | M < ‖x‖} (fun _ => (1 : ℝ)) x)) ∂P =
            ∫ _, M ∂P + ∫ x, (δ / a / 2 * min ‖x‖ y ^ 2 +
              a / δ / 2 * indicator {x : E | M < ‖x‖} (fun _ => (1 : ℝ)) x) ∂P :=
          integral_add (integrable_const M) ((i1.const_mul _).add (i2.const_mul _))
        rw [e1, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
          integral_indicator (measurableSet_norm_gt _), setIntegral_const, normTailMass, clippedMoment]
        simp
    _ ≤ M + (δ / a / 2 * a ^ 2 + a / δ / 2 * δ ^ 2) := by gcongr
    _ = _ := by field_simp; ring

/-- For a law that is not a point mass, the truncated second moment and the truncated variance are
comparable. -/
theorem exists_clippedMoment_le_clippedVariance (hP : IsNondegenerate P) :
    ∃ K > 0, ∃ y₀ > 0, ∀ y, y₀ ≤ y → 0 < y ^ 2 * clippedVariance (P.map (y⁻¹ • ·)) ∧
      clippedMoment P 2 y ≤ K * (y ^ 2 * clippedVariance (P.map (y⁻¹ • ·))) := by
  obtain ⟨r₀, hr₀, hp⟩ := clippedVariance_map_pos hP
  have hpos : ∀ y, r₀⁻¹ ≤ y → 0 < y ^ 2 * clippedVariance (P.map (y⁻¹ • ·)) := fun y hy => by
    have hy0 : 0 < y := (inv_pos.2 hr₀).trans_le hy
    exact mul_pos (by positivity) (hp _ (inv_pos.2 hy0) (inv_le_of_inv_le₀ hr₀ hy))
  by_cases hb : ∃ B, ∀ y, 0 < y → clippedMoment P 2 y ≤ B
  · obtain ⟨B, hB⟩ := hb
    set v := r₀⁻¹ ^ 2 * clippedVariance (P.map (r₀⁻¹⁻¹ • ·))
    have hv : 0 < v := hpos _ le_rfl
    have hB0 : 0 < B := hv.trans_le ((sq_mul_clippedVariance_le (inv_pos.2 hr₀)).trans (hB _ (inv_pos.2 hr₀)))
    refine ⟨4 * B / v, by positivity, r₀⁻¹, inv_pos.2 hr₀, fun y hy => ⟨hpos y hy, ?_⟩⟩
    have h1 := sq_mul_clippedVariance_mono (P := P) (inv_pos.2 hr₀) hy
    calc _ ≤ B := hB y ((inv_pos.2 hr₀).trans_le hy)
      _ = B / v * v := by field_simp
      _ ≤ B / v * (4 * (y ^ 2 * clippedVariance (P.map (y⁻¹ • ·)))) := by gcongr
      _ = _ := by ring
  · push Not at hb
    obtain ⟨M, hG, hM⟩ := (((tendsto_normTailMass_atTop P).eventually
      (ge_mem_nhds (show (0 : ℝ) < (1 / 4) ^ 2 by norm_num))).and (eventually_ge_atTop 0)).exists
    obtain ⟨y₁, hy₁, hA⟩ := hb ((4 * M + 1) ^ 2)
    refine ⟨2, two_pos, max y₁ r₀⁻¹, lt_max_of_lt_left hy₁, fun y hy =>
      ⟨hpos y ((le_max_right _ _).trans hy), ?_⟩⟩
    have hy0 : 0 < y := hy₁.trans_le ((le_max_left _ _).trans hy)
    have hA' : (4 * M + 1) ^ 2 < clippedMoment P 2 y :=
      hA.trans_le (clippedMoment_mono 2 hy₁.le ((le_max_left _ _).trans hy))
    set a := √(clippedMoment P 2 y)
    have ha2 : a ^ 2 = clippedMoment P 2 y := Real.sq_sqrt (by linarith [sq_nonneg (4 * M + 1)])
    have ha : 4 * M + 1 < a := by
      rw [← ha2] at hA'; exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hA'
    have h1 := norm_clippedMean_le_split (P := P) hy0 hM (δ := 1 / 4) (by norm_num)
      (show 0 < a by linarith) ha2.ge hG
    have h2 : (y * ‖clippedMean (P.map (y⁻¹ • ·))‖) ^ 2 ≤ (a / 2) ^ 2 := by
      gcongr; linarith
    rw [sq_mul_clippedVariance_eq hy0, ← ha2]
    nlinarith

/-- The tail condition in terms of the truncated second moment. -/
theorem tendsto_tail_iff (hP : IsNondegenerate P) :
    Tendsto (fun r : ℝ => normTailMass P r⁻¹ / clippedVariance (P.map (r • ·))) (𝓝[>] 0) (𝓝 0) ↔
      Tendsto (fun y : ℝ => y ^ 2 * normTailMass P y / clippedMoment P 2 y) atTop (𝓝 0) := by
  obtain ⟨K, hK, y₀, hy₀, h⟩ := exists_clippedMoment_le_clippedVariance hP
  have e : ∀ y, y₀ ≤ y → normTailMass P y / clippedVariance (P.map (y⁻¹ • ·)) =
      y ^ 2 * normTailMass P y / (y ^ 2 * clippedVariance (P.map (y⁻¹ • ·))) := fun y hy =>
    (mul_div_mul_left _ _ (pow_ne_zero 2 (hy₀.trans_le hy).ne')).symm
  constructor
  · intro h1
    have h2 := h1.comp tendsto_inv_atTop_nhdsGT_zero
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_ge_atTop 0] with y hy
      exact div_nonneg (mul_nonneg (sq_nonneg y) (normTailMass_nonneg _ _)) (clippedMoment_nonneg P 2 hy)
    · filter_upwards [eventually_ge_atTop y₀] with y hy
      simp only [Function.comp_apply, inv_inv]
      rw [e y hy]
      exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg y) (normTailMass_nonneg _ _)) (h y hy).1
        (sq_mul_clippedVariance_le (hy₀.trans_le hy))
  · intro h1
    have h2 : Tendsto (fun y => normTailMass P y / clippedVariance (P.map (y⁻¹ • ·))) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ (by simpa using h1.const_mul K)
      · exact Eventually.of_forall fun y => div_nonneg (normTailMass_nonneg _ _) (clippedVariance_nonneg _)
      · filter_upwards [eventually_ge_atTop y₀] with y hy
        have h3 := (h y hy).1
        have h4 : 0 < clippedMoment P 2 y := h3.trans_le (sq_mul_clippedVariance_le (hy₀.trans_le hy))
        rw [e y hy, mul_div_assoc', div_le_div_iff₀ h3 h4]
        have h5 : 0 ≤ y ^ 2 * normTailMass P y := mul_nonneg (sq_nonneg y) (normTailMass_nonneg _ _)
        calc _ ≤ y ^ 2 * normTailMass P y * (K * (y ^ 2 * clippedVariance (P.map (y⁻¹ • ·)))) := by
              gcongr; exact (h y hy).2
          _ = _ := by ring
    refine (h2.comp tendsto_inv_nhdsGT_zero).congr fun r => ?_
    simp only [Function.comp_apply, inv_inv]

/-- The tail condition holds if the second moment is finite. -/
theorem tendsto_tail_of_integrable_sq (hP : IsNondegenerate P)
    (h : Integrable (fun x : E => ‖x‖ ^ 2) P) :
    Tendsto (fun y : ℝ => y ^ 2 * normTailMass P y / clippedMoment P 2 y) atTop (𝓝 0) := by
  obtain ⟨K, hK, y₀, hy₀, h0⟩ := exists_clippedMoment_le_clippedVariance hP
  have hpos : 0 < clippedMoment P 2 y₀ := (h0 y₀ le_rfl).1.trans_le (sq_mul_clippedVariance_le hy₀)
  have h1 : Tendsto (fun y : ℝ => y ^ 2 * normTailMass P y) atTop (𝓝 0) := by
    have h2 : Tendsto (fun y : ℝ => ∫ x, indicator {x : E | y < ‖x‖} (fun _ => y ^ 2) x ∂P) atTop
        (𝓝 (∫ _, 0 ∂P)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖x‖ ^ 2)
        (Eventually.of_forall fun y => (measurable_const.indicator
          (measurableSet_norm_gt y)).aestronglyMeasurable) ?_ h (ae_of_all _ fun x => ?_)
      · filter_upwards [eventually_ge_atTop 0] with y hy
        refine ae_of_all _ fun x => ?_
        by_cases hx : y < ‖x‖
        · rw [indicator_of_mem (by exact hx), Real.norm_of_nonneg (by positivity)]
          gcongr
        · rw [indicator_of_notMem (by exact hx), norm_zero]; positivity
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ‖x‖] with y hy
        rw [indicator_of_notMem (by exact not_lt.2 hy)]
    rw [integral_zero] at h2
    refine h2.congr fun y => ?_
    rw [integral_indicator (measurableSet_norm_gt _), setIntegral_const, normTailMass, smul_eq_mul,
      mul_comm]
  refine squeeze_zero' ?_ ?_ (by simpa using h1.div_const (clippedMoment P 2 y₀))
  · filter_upwards [eventually_ge_atTop 0] with y hy
    exact div_nonneg (mul_nonneg (sq_nonneg y) (normTailMass_nonneg _ _)) (clippedMoment_nonneg P 2 hy)
  · filter_upwards [eventually_ge_atTop y₀] with y hy
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg y) (normTailMass_nonneg _ _)) hpos
      (clippedMoment_mono 2 hy₀.le hy)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- The tail condition holds if the tail is regularly varying with index `-2`. -/
theorem tendsto_tail_of_isRegularlyVarying (h : IsRegularlyVarying (normTailMass P) (-2)) :
    Tendsto (fun y : ℝ => y ^ 2 * normTailMass P y / clippedMoment P 2 y) atTop (𝓝 0) := by
  have hpos : ∀ᶠ y in atTop, 0 < normTailMass P y := h.1
  have hstep : ∀ y, 0 < y → clippedMoment P 2 y + 3 * y ^ 2 * normTailMass P (y * 2) ≤
      clippedMoment P 2 (y * 2) := by
    intro y hy
    have i1 := integrable_min_pow P 2 hy.le
    have i2 : Integrable (indicator {x : E | y * 2 < ‖x‖} fun _ => 3 * y ^ 2) P :=
      (integrable_const _).indicator (measurableSet_norm_gt _)
    have e : 3 * y ^ 2 * normTailMass P (y * 2) =
        ∫ x, indicator {x : E | y * 2 < ‖x‖} (fun _ => 3 * y ^ 2) x ∂P := by
      rw [integral_indicator (measurableSet_norm_gt _), setIntegral_const, normTailMass, smul_eq_mul,
        mul_comm]
    rw [e, clippedMoment, clippedMoment, ← integral_add i1 i2]
    refine integral_mono (i1.add i2) (integrable_min_pow P 2 (by positivity)) fun x => ?_
    simp only
    by_cases hx : y * 2 < ‖x‖
    · rw [indicator_of_mem (by exact hx), min_eq_right hx.le, min_eq_right (by linarith)]
      linarith
    · rw [indicator_of_notMem (by exact hx), add_zero]
      exact pow_le_pow_left₀ (le_min (norm_nonneg x) hy.le) (min_le_min_left _ (by linarith)) 2
  let H : ℝ → ℝ := fun y => clippedMoment P 2 y / (y ^ 2 * normTailMass P y)
  have hratio : Tendsto (fun y : ℝ => normTailMass P y / (4 * normTailMass P (y * 2))) atTop (𝓝 1) := by
    have h1 := (h.2 2 two_pos).inv₀ (by positivity)
    have h2 := h1.div_const 4
    have e : ((2 : ℝ) ^ (-2 : ℝ))⁻¹ / 4 = 1 := by
      rw [Real.rpow_neg two_pos.le, inv_inv]; norm_num
    rw [e] at h2
    refine h2.congr fun y => ?_
    rw [inv_div, div_div, mul_comm (4 : ℝ), mul_comm (2 : ℝ)]
  have hk : ∀ k : ℕ, ∀ᶠ y in atTop, (k : ℝ) / 2 ≤ H y := by
    intro k
    induction k with
    | zero =>
      filter_upwards [eventually_ge_atTop 0] with y hy
      simp only [Nat.cast_zero, zero_div]
      exact div_nonneg (clippedMoment_nonneg P 2 hy) (mul_nonneg (sq_nonneg y) (normTailMass_nonneg _ _))
    | succ k ih =>
      have h1 : Tendsto (fun y : ℝ => (k : ℝ) / 2 * (normTailMass P y / (4 * normTailMass P (y * 2))) + 3 / 4)
          atTop (𝓝 ((k : ℝ) / 2 * 1 + 3 / 4)) := (hratio.const_mul _).add_const _
      have h2 : ∀ᶠ y : ℝ in atTop, ((k + 1 : ℕ) : ℝ) / 2 ≤ H (y * 2) := by
        have h3 : Tendsto (fun y : ℝ => y * 2) atTop atTop := tendsto_id.atTop_mul_const two_pos
        filter_upwards [ih, h1.eventually_const_lt (show ((k + 1 : ℕ) : ℝ) / 2 < _ by
          push_cast; linarith), hpos, h3.eventually hpos, eventually_gt_atTop 0] with y a1 a2 a3 a4 a5
        refine a2.le.trans ?_
        have b1 : (k : ℝ) / 2 * (y ^ 2 * normTailMass P y) ≤ clippedMoment P 2 y :=
          (le_div_iff₀ (by positivity)).1 a1
        rw [le_div_iff₀ (by positivity)]
        calc _ = (k : ℝ) / 2 * (y ^ 2 * normTailMass P y) + 3 * y ^ 2 * normTailMass P (y * 2) := by
              have hT := a4.ne'
              generalize normTailMass P (y * 2) = T at hT
              field_simp; ring
          _ ≤ _ := (by linarith [hstep y a5])
      have h4 := (tendsto_id.atTop_div_const (two_pos (α := ℝ))).eventually h2
      filter_upwards [h4] with y hy
      simpa using hy
  have hH : Tendsto H atTop atTop := by
    rw [tendsto_atTop]
    intro B
    obtain ⟨k, hkB⟩ := exists_nat_ge (2 * B)
    filter_upwards [hk k] with y hy
    linarith
  refine hH.inv_tendsto_atTop.congr fun y => ?_
  simp only [Pi.inv_apply, H, inv_div]

end Vector

/-! ### The line -/

section Line

variable {P : Measure ℝ} [IsProbabilityMeasure P]

theorem hasLevyTriplet_gaussianReal (m : ℝ) (v : ℝ≥0) :
    HasLevyTriplet (gaussianReal m v) m ((v : ℝ) • ContinuousLinearMap.mul ℝ ℝ) 0 where
  nonneg t := by
    simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
    exact mul_nonneg v.2 (mul_self_nonneg t)
  symm s t := by simp only [smul_apply, ContinuousLinearMap.mul_apply', mul_comm s t]
  levyIntegrable := integrable_zero_measure
  singleton_zero := by simp
  isProbabilityMeasure := inferInstance
  charFun_eq t := by
    rw [charFun_gaussianReal, levyExponent]
    simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, integral_zero_measure,
      add_zero]
    have : ⟪m, t⟫ = t * m := by simp
    rw [this]
    push_cast
    ring_nf

theorem clippedVarianceAlong_real (κ : Measure ℝ) [IsProbabilityMeasure κ] (t : ℝ) :
    clippedVarianceAlong κ t = t ^ 2 * clippedVariance κ := by
  have h1 : ∀ t : ℝ, clippedVarianceAlong κ t = t ^ 2 * clippedVarianceAlong κ 1 := fun t => by
    have : (fun x : ℝ => ⟪radialClip x, t⟫) = fun x => t * ⟪radialClip x, (1 : ℝ)⟫ := by
      funext x; simp
    rw [clippedVarianceAlong, this, variance_const_mul]; rfl
  have h2 : ∑ i, (stdOrthonormalBasis ℝ ℝ i) ^ 2 = (1 : ℝ) := by
    have := (stdOrthonormalBasis ℝ ℝ).sum_sq_inner_left (1 : ℝ)
    simpa using this
  rw [clippedVariance_eq_sum, Finset.sum_congr rfl fun i _ => h1 _, ← Finset.sum_mul, h2, one_mul, h1]

theorem gaussianAttraction_real_iff {v : ℝ≥0} (hv : v ≠ 0) :
    GaussianAttraction P ((v : ℝ) • ContinuousLinearMap.mul ℝ ℝ) ↔ IsNondegenerate P ∧
      Tendsto (fun y : ℝ => y ^ 2 * normTailMass P y / clippedMoment P 2 y) atTop (𝓝 0) := by
  have hC : (v : ℝ) • ContinuousLinearMap.mul ℝ ℝ ≠ 0 := fun h => hv (by
    have := congrArg (fun C : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => C 1 1) h
    simpa [smul_apply] using this)
  constructor
  · intro h
    have hP := h.isNondegenerate (hasLevyTriplet_gaussianReal 0 v) hC
    exact ⟨hP, (tendsto_tail_iff hP).1 h.tail⟩
  · rintro ⟨hP, h⟩
    refine ⟨(tendsto_tail_iff hP).2 h, fun t => ?_⟩
    have h2 : ∑ i, (stdOrthonormalBasis ℝ ℝ i) ^ 2 = (1 : ℝ) := by
      have := (stdOrthonormalBasis ℝ ℝ).sum_sq_inner_left (1 : ℝ)
      simpa using this
    have e : ((v : ℝ) • ContinuousLinearMap.mul ℝ ℝ) t t /
        ∑ i, ((v : ℝ) • ContinuousLinearMap.mul ℝ ℝ) (stdOrthonormalBasis ℝ ℝ i)
          (stdOrthonormalBasis ℝ ℝ i) = t ^ 2 := by
      simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul, ← pow_two]
      rw [← Finset.mul_sum, h2, mul_one, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 hv)]
    rw [e]
    obtain ⟨r₀, hr₀, hp⟩ := clippedVariance_map_pos hP
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
    rw [clippedVarianceAlong_real, mul_div_cancel_right₀ _ (hp r hr.1 hr.2).ne']

/-- **The domain of attraction of the normal law**: `P` is not a point mass and
`y² P(|X| > y) / E min(|X|, y)² → 0`. The variance can be infinite. -/
theorem inDomainOfAttraction_gaussianReal_iff (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    InDomainOfAttraction P (gaussianReal m v) ↔ IsNondegenerate P ∧
      Tendsto (fun y : ℝ => y ^ 2 * normTailMass P y / clippedMoment P 2 y) atTop (𝓝 0) := by
  rw [← gaussianAttraction_real_iff hv]
  exact inDomainOfAttraction_gaussian_iff (hasLevyTriplet_gaussianReal m v) fun h => hv (by
    have := congrArg (fun C : ℝ →L[ℝ] ℝ →L[ℝ] ℝ => C 1 1) h
    simpa [smul_apply] using this)

/-- Laws with finite and positive variance are in the domain of attraction of the normal law. -/
theorem inDomainOfAttraction_gaussianReal_of_integrable_sq (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (hP : IsNondegenerate P) (h : Integrable (fun x : ℝ => x ^ 2) P) :
    InDomainOfAttraction P (gaussianReal m v) :=
  (inDomainOfAttraction_gaussianReal_iff m hv).2
    ⟨hP, tendsto_tail_of_integrable_sq hP (by simpa using h)⟩

/-- Laws with a regularly varying tail of index `-2` are in the domain of attraction of the normal
law, also if the variance is infinite. -/
theorem inDomainOfAttraction_gaussianReal_of_isRegularlyVarying (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (h : IsRegularlyVarying (normTailMass P) (-2)) : InDomainOfAttraction P (gaussianReal m v) := by
  refine (inDomainOfAttraction_gaussianReal_iff m hv).2 ⟨?_, tendsto_tail_of_isRegularlyVarying h⟩
  rintro x rfl
  obtain ⟨y, hy, hxy⟩ := (h.1.and (eventually_ge_atTop ‖x‖)).exists
  refine hy.ne' ?_
  rw [normTailMass, measureReal_def, Measure.dirac_apply' _ (measurableSet_norm_gt y),
    indicator_of_notMem (by exact not_lt.2 hxy), ENNReal.toReal_zero]

end Line

end InfinitelyDivisible
