/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Unimodal
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Probability.CDF

/-!
# Unimodal laws on the line

A law on the line is unimodal with mode `a` if its distribution function is convex on `(-∞, a)` and
concave on `(a, ∞)`. There may be an atom at `a`.

* `isUnimodal_zero_iff`: unimodality with mode `0` is `1`-unimodality in the sense of `Unimodal`;
* `isUnimodal_iff_exists`: `μ` is unimodal with mode `a` iff it is the law of `a + U Z` with `U`
  uniform on `(0, 1)` and independent of `Z` (Khintchine);
* `IsUnimodal.exists_of_tendsto`: weak limits of unimodal laws are unimodal, whatever the modes.

See Gnedenko and Kolmogorov (1968), §32, Theorems 1, 2, and 4.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

/-- A law on the line is unimodal with mode `a` if its distribution function is convex to the left
of `a` and concave to the right of `a`. -/
structure IsUnimodal (μ : Measure ℝ) (a : ℝ) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  convexOn : ConvexOn ℝ (Iio a) (cdf μ)
  concaveOn : ConcaveOn ℝ (Ioi a) (cdf μ)

variable {μ : Measure ℝ} {a : ℝ}

/-- The distribution function of `U z`, with `U` uniform. -/
noncomputable def scaledUniformCDF (z x : ℝ) : ℝ := volume.real ({u : ℝ | u * z ≤ x} ∩ Ioc 0 1)

theorem scaledUniformCDF_of_pos {x : ℝ} (hx : 0 < x) (z : ℝ) :
    scaledUniformCDF z x = if z ≤ 0 then 1 else min 1 (x / z) := by
  unfold scaledUniformCDF
  split_ifs with hz
  · rw [inter_eq_right.2 fun u (hu : u ∈ Ioc (0 : ℝ) 1) =>
      (mul_nonpos_of_nonneg_of_nonpos hu.1.le hz).trans hx.le]
    simp
  · push Not at hz
    have : {u : ℝ | u * z ≤ x} ∩ Ioc 0 1 = Ioc 0 (min 1 (x / z)) := by
      ext u
      change (u * z ≤ x ∧ 0 < u ∧ u ≤ 1) ↔ 0 < u ∧ u ≤ min 1 (x / z)
      rw [le_min_iff, le_div_iff₀ hz]; tauto
    rw [this, Real.volume_real_Ioc_of_le (by positivity), sub_zero]

theorem scaledUniformCDF_of_neg {x : ℝ} (hx : x < 0) (z : ℝ) :
    scaledUniformCDF z x = if 0 ≤ z then 0 else max 0 (1 - x / z) := by
  unfold scaledUniformCDF
  split_ifs with hz
  · have : {u : ℝ | u * z ≤ x} ∩ Ioc 0 1 = ∅ := by
      ext u
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro (h : u * z ≤ x) h1
      exact absurd (h.trans_lt hx) (not_lt.2 (mul_nonneg h1.1.le hz))
    rw [this, measureReal_empty]
  · push Not at hz
    have h0 : 0 < x / z := div_pos_of_neg_of_neg hx hz
    have : {u : ℝ | u * z ≤ x} ∩ Ioc 0 1 = Icc (x / z) 1 := by
      ext u
      change (u * z ≤ x ∧ 0 < u ∧ u ≤ 1) ↔ x / z ≤ u ∧ u ≤ 1
      rw [div_le_iff_of_neg hz]
      refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
      exact h0.trans_le ((div_le_iff_of_neg hz).2 h.1)
    rw [this, Real.volume_real_Icc, max_comm]

theorem concaveOn_scaledUniformCDF (z : ℝ) : ConcaveOn ℝ (Ioi 0) (scaledUniformCDF z) := by
  by_cases hz : z ≤ 0
  · exact (concaveOn_const 1 (convex_Ioi 0)).congr fun x hx => by
      rw [scaledUniformCDF_of_pos hx, ite_eq_left hz]
  · have h1 : ConcaveOn ℝ (Ioi (0 : ℝ)) fun x : ℝ => min 1 (x / z) :=
      (concaveOn_const 1 (convex_Ioi 0)).inf
        (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight z⁻¹).concaveOn (convex_Ioi 0))
    exact h1.congr fun x hx => by rw [scaledUniformCDF_of_pos hx, ite_eq_right hz]

theorem convexOn_scaledUniformCDF (z : ℝ) : ConvexOn ℝ (Iio 0) (scaledUniformCDF z) := by
  by_cases hz : 0 ≤ z
  · exact (convexOn_const 0 (convex_Iio 0)).congr fun x hx => by
      rw [scaledUniformCDF_of_neg hx, ite_eq_left hz]
  · have h1 : ConvexOn ℝ (Iio (0 : ℝ)) fun x : ℝ => max 0 (1 - x / z) :=
      (convexOn_const 0 (convex_Iio 0)).sup ((convexOn_const 1 (convex_Iio 0)).sub
        (((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight z⁻¹).concaveOn (convex_Iio 0)))
    exact h1.congr fun x hx => by rw [scaledUniformCDF_of_neg hx, ite_eq_right hz]

theorem measurableSet_scaledUniformCDF (x : ℝ) :
    MeasurableSet {p : ℝ × ℝ | p.2 * p.1 ≤ x ∧ p.2 ∈ Ioc (0 : ℝ) 1} := by
  have h1 : Measurable fun p : ℝ × ℝ => p.2 * p.1 := by fun_prop
  exact (measurableSet_le h1 measurable_const).inter (measurable_snd measurableSet_Ioc)

theorem measurable_scaledUniformCDF (x : ℝ) : Measurable fun z => scaledUniformCDF z x :=
  (measurable_measure_prodMk_left (measurableSet_scaledUniformCDF x)).ennreal_toReal

theorem cdf_scaleMixture_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
    cdf (scaleMixture 1 ρ) x = ∫ z, scaledUniformCDF z x ∂ρ := by
  rw [cdf_eq_real, Measure.real, scaleMixture_apply 1 ρ measurableSet_Iic]
  unfold scaledUniformCDF Measure.real
  rw [integral_toReal]
  · simp [mem_Iic]
  · exact (measurable_measure_prodMk_left (measurableSet_scaledUniformCDF x)).aemeasurable
  · exact ae_of_all _ fun z => (measure_mono inter_subset_right).trans_lt (by simp)

theorem integrable_scaledUniformCDF (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
    Integrable (fun z => scaledUniformCDF z x) ρ :=
  Integrable.of_bound (measurable_scaledUniformCDF x).aestronglyMeasurable 1 (ae_of_all _ fun z => by
    unfold scaledUniformCDF
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (measureReal_mono inter_subset_right (by simp)).trans (by simp))

theorem isUnimodal_scaleMixture_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IsUnimodal (scaleMixture 1 ρ) 0 where
  isProbabilityMeasure := inferInstance
  convexOn := ⟨convex_Iio 0, fun x hx y hy p q hp hq hpq => by
    simp only [cdf_scaleMixture_one, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_scaledUniformCDF ρ x).const_mul p) ((integrable_scaledUniformCDF ρ y).const_mul q)]
    exact integral_mono (integrable_scaledUniformCDF ρ _) (((integrable_scaledUniformCDF ρ x).const_mul p).add
      ((integrable_scaledUniformCDF ρ y).const_mul q)) fun z =>
        (convexOn_scaledUniformCDF z).2 hx hy hp hq hpq⟩
  concaveOn := ⟨convex_Ioi 0, fun x hx y hy p q hp hq hpq => by
    simp only [cdf_scaleMixture_one, smul_eq_mul]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_scaledUniformCDF ρ x).const_mul p) ((integrable_scaledUniformCDF ρ y).const_mul q)]
    exact integral_mono (((integrable_scaledUniformCDF ρ x).const_mul p).add
      ((integrable_scaledUniformCDF ρ y).const_mul q)) (integrable_scaledUniformCDF ρ _) fun z =>
        (concaveOn_scaledUniformCDF z).2 hx hy hp hq hpq⟩

/-- Unimodality with mode zero makes `F x - c F (x / c)` increasing. -/
theorem IsUnimodal.monotone_sub (h : IsUnimodal μ 0) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    Monotone fun x => cdf μ x - c * cdf μ (x / c) := by
  have := h.isProbabilityMeasure
  set F := cdf μ
  have hc0 := hc.1
  have hright : ∀ x y, 0 < x → x < y → F x - c * F (x / c) ≤ F y - c * F (y / c) := by
    intro x y hx hxy
    have hx1 : x < x / c := by rw [lt_div_iff₀ hc0]; nlinarith [hc.2]
    have hy1 : y < y / c := by rw [lt_div_iff₀ hc0]; nlinarith [hc.2]
    have hxy' : x / c < y / c := by gcongr
    have hy0 := hx.trans hxy
    have h1 : slope F x (y / c) ≤ slope F x y := h.concaveOn.slope_anti (mem_Ioi.2 hx)
      ⟨mem_Ioi.2 hy0, hxy.ne'⟩ ⟨mem_Ioi.2 (hy0.trans hy1), (hxy.trans hy1).ne'⟩ hy1.le
    have h2 : slope F (y / c) (x / c) ≤ slope F (y / c) x :=
      h.concaveOn.slope_anti (mem_Ioi.2 (hy0.trans hy1)) ⟨mem_Ioi.2 hx, (hxy.trans hy1).ne⟩
        ⟨mem_Ioi.2 (hx.trans hx1), hxy'.ne⟩ hx1.le
    rw [slope_comm, slope_comm F (y / c) x] at h2
    have h3 := h2.trans h1
    rw [slope_def_field, slope_def_field, ← sub_div, div_div_eq_mul_div,
      div_le_div_iff_of_pos_right (sub_pos.2 hxy)] at h3
    linarith
  have hleft : ∀ x y, y < 0 → x < y → F x - c * F (x / c) ≤ F y - c * F (y / c) := by
    intro x y hy hxy
    have hx := hxy.trans hy
    have hx1 : x / c < x := by rw [div_lt_iff₀ hc0]; nlinarith [hc.2]
    have hy1 : y / c < y := by rw [div_lt_iff₀ hc0]; nlinarith [hc.2]
    have hxy' : x / c < y / c := by gcongr
    have h1 : slope F (x / c) (y / c) ≤ slope F (x / c) y := h.convexOn.slope_mono
      (mem_Iio.2 (hx1.trans hx)) ⟨mem_Iio.2 (hy1.trans hy), hxy'.ne'⟩
        ⟨mem_Iio.2 hy, (hx1.trans hxy).ne'⟩ hy1.le
    have h2 : slope F y (x / c) ≤ slope F y x := h.convexOn.slope_mono (mem_Iio.2 hy)
      ⟨mem_Iio.2 (hx1.trans hx), (hx1.trans hxy).ne⟩ ⟨mem_Iio.2 hx, hxy.ne⟩ hx1.le
    rw [slope_comm, slope_comm F y x] at h2
    have h3 := h1.trans h2
    rw [slope_def_field, slope_def_field, ← sub_div, div_div_eq_mul_div,
      div_le_div_iff_of_pos_right (sub_pos.2 hxy)] at h3
    linarith
  have hzero_left : ∀ x < 0, F x - c * F (x / c) ≤ F 0 - c * F (0 / c) := by
    intro x hx
    have hl := F.mono.tendsto_leftLim 0
    have h1 : Tendsto (fun y : ℝ => y / c) (𝓝[<] 0) (𝓝[<] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun y : ℝ => y / c := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact div_neg_of_neg_of_pos hy hc0
    have h2 := hl.sub ((hl.comp h1).const_mul c)
    have h3 : F x - c * F (x / c) ≤ Function.leftLim F 0 - c * Function.leftLim F 0 := by
      refine ge_of_tendsto h2 ?_
      filter_upwards [Ioo_mem_nhdsLT hx] with y hy
      exact hleft x y hy.2 hy.1
    have h4 : Function.leftLim F 0 ≤ F 0 := F.mono.leftLim_le le_rfl
    rw [zero_div]
    nlinarith [hc.2]
  have hzero_right : ∀ y, 0 < y → F 0 - c * F (0 / c) ≤ F y - c * F (y / c) := by
    intro y hy
    have hr : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) := (F.right_continuous 0).tendsto.mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have h1 : Tendsto (fun y : ℝ => y / c) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun y : ℝ => y / c := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact div_pos hy hc0
    have h2 := hr.sub ((hr.comp h1).const_mul c)
    rw [zero_div]
    refine le_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT hy] with x hx
    exact hright x y hx.1 hx.2
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · rfl
  change F x - c * F (x / c) ≤ F y - c * F (y / c)
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · exact hleft x y hy hxy
    · exact hzero_left x hx
    · exact (hzero_left x hx).trans (hzero_right y hy)
  · exact hzero_right y hxy
  · exact hright x y hx hxy

/-- Unimodality with mode zero is `1`-unimodality. -/
theorem isUnimodal_zero_iff : IsUnimodal μ 0 ↔ IsAlphaUnimodal 1 μ := by
  constructor
  · intro h
    have := h.isProbabilityMeasure
    refine ⟨inferInstance, fun c hc => ?_⟩
    rw [Real.rpow_one]
    have hmap : IsProbabilityMeasure (μ.map (c • ·)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_const_smul c).aemeasurable).2 inferInstance
    have hfin : IsFiniteMeasure (ENNReal.ofReal c • μ.map (c • ·)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    let G : StieltjesFunction ℝ :=
      { toFun := fun x => cdf μ x - c * cdf μ (x / c)
        mono' := h.monotone_sub hc
        right_continuous' := fun x => by
          refine ((cdf μ).right_continuous x).sub (continuousWithinAt_const.mul ?_)
          have h1 : Tendsto (fun y : ℝ => y / c) (𝓝[≥] x) (𝓝[≥] (x / c)) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have : Continuous fun y : ℝ => y / c := by fun_prop
              exact (this.tendsto x).mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with y hy
              exact div_le_div_of_nonneg_right (mem_Ici.1 hy) hc.1.le
          exact ((cdf μ).right_continuous (x / c)).tendsto.comp h1 }
    have hsum : ENNReal.ofReal c • μ.map (c • ·) + G.measure = μ := by
      refine (Measure.ext_of_Ioc _ _ fun a b hab => ?_).symm
      have h1 : (fun x : ℝ => c • x) ⁻¹' Ioc a b = Ioc (a / c) (b / c) := by
        ext x
        change (a < c * x ∧ c * x ≤ b) ↔ (a / c < x ∧ x ≤ b / c)
        rw [div_lt_iff₀' hc.1, le_div_iff₀' hc.1]
      have h2 : ∀ x y, μ (Ioc x y) = ENNReal.ofReal (cdf μ y - cdf μ x) := fun x y => by
        conv_lhs => rw [← measure_cdf μ]
        rw [StieltjesFunction.measure_Ioc]
      have h3 : cdf μ (a / c) ≤ cdf μ (b / c) := monotone_cdf μ (by gcongr; exact hc.1.le)
      rw [add_apply, smul_apply, Measure.map_apply (measurable_const_smul c)
        measurableSet_Ioc, h1, h2, h2, StieltjesFunction.measure_Ioc, smul_eq_mul,
        ← ENNReal.ofReal_mul hc.1.le, ← ENNReal.ofReal_add
          (mul_nonneg hc.1.le (sub_nonneg.2 h3)) (sub_nonneg.2 (G.mono hab.le))]
      congr 1
      change _ = _ + ((cdf μ b - c * cdf μ (b / c)) - (cdf μ a - c * cdf μ (a / c)))
      ring
    conv_rhs => rw [← hsum]
    exact Measure.le_add_right le_rfl
  · intro h
    obtain ⟨ρ, hρ, rfl⟩ := h.exists_scaleMixture one_pos
    exact isUnimodal_scaleMixture_one ρ

/-! ### General modes and weak limits -/

theorem cdf_affineLaw_one [IsProbabilityMeasure μ] (b x : ℝ) :
    cdf (affineLaw μ 1 b) x = cdf μ (x - b) := by
  rw [cdf_eq_real, cdf_eq_real, affineLaw, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  congr 1
  ext y
  simp [le_sub_iff_add_le]

theorem IsUnimodal.affineLaw_one (h : IsUnimodal μ a) (b : ℝ) :
    IsUnimodal (affineLaw μ 1 b) (a + b) := by
  have := h.isProbabilityMeasure
  have hF : ⇑(cdf (affineLaw μ 1 b)) = cdf μ ∘ AffineMap.lineMap (k := ℝ) (-b) (1 - b) := by
    funext x
    rw [cdf_affineLaw_one, Function.comp_apply, AffineMap.lineMap_apply]
    congr 1; simp; ring
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [hF]
    convert! h.convexOn.comp_affineMap _ using 1
    ext x
    simp [AffineMap.lineMap_apply]
  · rw [hF]
    convert! h.concaveOn.comp_affineMap _ using 1
    ext x
    simp [AffineMap.lineMap_apply]

theorem isUnimodal_iff_affineLaw :
    IsUnimodal μ a ↔ IsAlphaUnimodal 1 (affineLaw μ 1 (-a)) := by
  rw [← isUnimodal_zero_iff]
  refine ⟨fun h => by simpa using h.affineLaw_one (-a), fun h => ?_⟩
  have h1 := h.affineLaw_one a
  rw [affineLaw_affineLaw] at h1
  simpa [affineLaw_one_zero] using h1

/-- **Khintchine's theorem**: a law is unimodal with mode `a` iff it is the law of `a + U Z`, with
`U` uniform on `(0, 1)` and independent of `Z`. -/
theorem isUnimodal_iff_exists :
    IsUnimodal μ a ↔ ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ μ = affineLaw (scaleMixture 1 ρ) 1 a := by
  rw [isUnimodal_iff_affineLaw, isAlphaUnimodal_iff_exists_scaleMixture one_pos]
  refine exists_congr fun ρ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, affineLaw_affineLaw]; simp [affineLaw_one_zero]
  · rw [h, affineLaw_affineLaw]; simp [affineLaw_one_zero]

/-- **Weak limits of unimodal laws are unimodal**; the modes may vary. -/
theorem IsUnimodal.exists_of_tendsto {P : ℕ → Measure ℝ} {m : ℕ → ℝ} [IsProbabilityMeasure μ]
    (hP : ∀ n, IsUnimodal (P n) (m n))
    (h : ∀ t, Tendsto (fun n => charFun (P n) t) atTop (𝓝 (charFun μ t))) :
    ∃ a, IsUnimodal μ a := by
  have hprob := fun n => (hP n).isProbabilityMeasure
  -- the modes are bounded
  have ht := tendsto_measure_norm_gt_of_isTightMeasureSet
    (isTightMeasureSet_of_tendsto_charFun (continuous_charFun (μ := μ)).continuousAt h)
  obtain ⟨R, hR, hR0⟩ := ((ht.eventually_lt_const (show (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) by
    simp)).and (eventually_gt_atTop 0)).exists
  have htail : ∀ n, (P n).real {x | R < ‖x‖} ≤ 1 / 4 := fun n => by
    refine ENNReal.toReal_le_of_le_ofReal (by norm_num) (le_trans ?_ hR.le)
    exact le_iSup₂_of_le (P n) ⟨n, rfl⟩ le_rfl
  have hlow : ∀ n x, x < -R → cdf (P n) x ≤ 1 / 4 := fun n x hx => by
    rw [cdf_eq_real]
    refine (measureReal_mono ?_).trans (htail n)
    intro y hy
    have hy : y ≤ x := hy
    change R < |y|
    rw [abs_of_neg (by linarith)]; linarith
  have hhigh : ∀ n, 3 / 4 ≤ cdf (P n) R := fun n => by
    have h1 : (P n).real (Iic R)ᶜ ≤ 1 / 4 := by
      refine (measureReal_mono ?_).trans (htail n)
      intro y hy
      rw [compl_Iic] at hy
      exact (mem_Ioi.1 hy).trans_le (le_abs_self y)
    rw [probReal_compl_eq_one_sub measurableSet_Iic] at h1
    rw [cdf_eq_real]; linarith
  have hbound : ∀ n, m n ∈ Icc (-(5 * R)) (4 * R) := fun n => by
    constructor
    · by_contra! hlt
      have h1 := (hP n).concaveOn.2 (mem_Ioi.2 (by linarith : m n < -5 * R))
        (mem_Ioi.2 (by linarith : m n < R)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h1
      have h2 := hlow n (1 / 2 * (-5 * R) + 1 / 2 * R) (by linarith)
      linarith [cdf_nonneg (P n) (-5 * R), hhigh n]
    · by_contra! hlt
      have h1 := (hP n).convexOn.2 (mem_Iio.2 (by linarith : -2 * R < m n))
        (mem_Iio.2 (by linarith : 4 * R < m n)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h1
      rw [show 1 / 2 * (-2 * R) + 1 / 2 * (4 * R) = R by ring] at h1
      linarith [cdf_le_one (P n) (4 * R), hhigh n, hlow n (-2 * R) (by linarith)]
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hbound
  refine ⟨a, isUnimodal_iff_affineLaw.2 (IsAlphaUnimodal.of_tendsto_charFun one_pos
    (P := fun n => affineLaw (P (φ n)) 1 (-m (φ n)))
    (fun n => isUnimodal_iff_affineLaw.1 (hP _)) fun t => ?_)⟩
  simp only [charFun_affineLaw, one_smul]
  refine Tendsto.mul ((Complex.continuous_exp.tendsto _).comp
    (((Complex.continuous_ofReal.tendsto _).comp ?_).mul_const I)) ((h t).comp hφ.tendsto_atTop)
  exact (hlim.neg.inner tendsto_const_nhds)

end InfinitelyDivisible
