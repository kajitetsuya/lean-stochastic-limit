/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Stable

/-!
# Polar decomposition of homogeneous Lévy measures

* `stableRadialMeasure α`: the measure `α r^(-α-1) dr` on `(0, ∞)`, with `(r, ∞) ↦ r^(-α)`.
* `stableLevyMeasure α σ`: the image of `σ ⊗ stableRadialMeasure α` under `(u, r) ↦ r • u`. Here `σ` is a
  finite measure on the unit sphere, written as a measure on the whole space with `‖u‖ = 1` almost
  everywhere. It is a homogeneous Lévy measure of index `α` when `0 < α < 2`.
* `spectralMeasure ν`: the image of `ν` restricted to `{‖x‖ > 1}` under `x ↦ ‖x‖⁻¹ • x`.
* `IsHomogeneous.eq_stableLevyMeasure`: every homogeneous Lévy measure is `stableLevyMeasure α σ` with `σ`
  its spectral measure.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

/-! ### The radial measure -/

/-- The measure `α r^(-α-1) dr` on `(0, ∞)`. -/
noncomputable def stableRadialMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r => ENNReal.ofReal (α * r ^ (-α - 1))

variable {α : ℝ}

theorem measurable_radialDensity (α : ℝ) :
    Measurable fun r : ℝ => ENNReal.ofReal (α * r ^ (-α - 1)) := by fun_prop

theorem stableRadialMeasure_Iic (α : ℝ) : stableRadialMeasure α (Iic 0) = 0 := by
  rw [stableRadialMeasure, withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict
    measurableSet_Iic, Iic_inter_Ioi, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]

theorem ae_stableRadialMeasure_pos (α : ℝ) : ∀ᵐ r ∂(stableRadialMeasure α), 0 < r := by
  rw [ae_iff]; simpa [Iic] using stableRadialMeasure_Iic α

theorem stableRadialMeasure_Ioi (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    stableRadialMeasure α (Ioi r) = ENNReal.ofReal (r ^ (-α)) := by
  rw [stableRadialMeasure, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict
    measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hr.le)]
  have hi : IntegrableOn (fun x : ℝ => α * x ^ (-α - 1)) (Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr).const_mul α
  rw [← ofReal_integral_eq_lintegral_ofReal hi, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) hr]
  · congr 1
    rw [show -α - 1 + 1 = -α by ring]; field_simp
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun x hx => ?_)
    have : 0 < x := hr.trans hx
    simp only [Pi.zero_apply]; positivity

/-- A measure on the line that charges only `(0, ∞)` and has a power tail is a multiple of the radial measure. -/
theorem eq_smul_stableRadialMeasure (hα : 0 < α) {κ : Measure ℝ} {c : ℝ≥0∞} (hc : c ≠ ∞)
    (h0 : κ (Iic 0) = 0) (h : ∀ r : ℝ, 0 < r → κ (Ioi r) = c * ENNReal.ofReal (r ^ (-α))) :
    κ = c • stableRadialMeasure α := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hU : (⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1))) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨fun ⟨n, hn⟩ => (hpos n).trans hn, fun hx => exists_nat_one_div_lt hx⟩
  have h1 : κ.restrict (Ioi 0) = (c • stableRadialMeasure α).restrict (Ioi 0) := by
    rw [← hU, Measure.restrict_iUnion_congr]
    intro n
    have hval : ∀ a, κ.restrict (Ioi (1 / ((n : ℝ) + 1))) (Ioi a) =
        (c • stableRadialMeasure α).restrict (Ioi (1 / ((n : ℝ) + 1))) (Ioi a) := fun a => by
      rw [Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
        Ioi_inter_Ioi]
      have hm : 0 < a ⊔ 1 / ((n : ℝ) + 1) := (hpos n).trans_le le_sup_right
      rw [h _ hm, smul_apply, stableRadialMeasure_Ioi hα hm, smul_eq_mul]
    have hun : κ.restrict (Ioi (1 / ((n : ℝ) + 1))) univ =
        (c • stableRadialMeasure α).restrict (Ioi (1 / ((n : ℝ) + 1))) univ := by
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, h _ (hpos n), smul_apply,
        stableRadialMeasure_Ioi hα (hpos n), smul_eq_mul]
    have hf1 : IsFiniteMeasure (κ.restrict (Ioi (1 / ((n : ℝ) + 1)))) := ⟨by
      rw [Measure.restrict_apply_univ, h _ (hpos n)]
      exact ENNReal.mul_lt_top hc.lt_top ENNReal.ofReal_lt_top⟩
    have hf2 : IsFiniteMeasure ((c • stableRadialMeasure α).restrict (Ioi (1 / ((n : ℝ) + 1)))) :=
      ⟨by rw [← hun]; exact measure_lt_top _ _⟩
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), hval, hun]
  have hr1 : κ.restrict (Ioi 0) = κ := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; simpa [Iic] using h0)
  have hr2 : (c • stableRadialMeasure α).restrict (Ioi 0) = c • stableRadialMeasure α :=
    Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff, smul_apply]
      have := stableRadialMeasure_Iic α
      simp only [Iic] at this
      simp [this])
  rw [← hr1, h1, hr2]

theorem map_mul_stableRadialMeasure (hα : 0 < α) {c : ℝ} (hc : 0 < c) :
    (stableRadialMeasure α).map (c * ·) = ENNReal.ofReal (c ^ α) • stableRadialMeasure α := by
  have hm : Measurable (fun x : ℝ => c * x) := measurable_const_mul c
  refine eq_smul_stableRadialMeasure hα ENNReal.ofReal_ne_top ?_ fun r hr => ?_
  · rw [Measure.map_apply hm measurableSet_Iic]
    convert stableRadialMeasure_Iic α using 2
    ext x; simp [mul_nonpos_iff, hc.le, hc.not_ge]
  · rw [Measure.map_apply hm measurableSet_Ioi, ← ENNReal.ofReal_mul (by positivity)]
    have h1 : (fun x : ℝ => c * x) ⁻¹' Ioi r = Ioi (r / c) := by
      ext x; simp [div_lt_iff₀ hc, mul_comm]
    rw [h1, stableRadialMeasure_Ioi hα (by positivity), Real.div_rpow hr.le hc.le, Real.rpow_neg hc.le,
      div_inv_eq_mul, mul_comm]

instance sigmaFinite_stableRadialMeasure (α : ℝ) : SigmaFinite (stableRadialMeasure α) := by
  unfold stableRadialMeasure; infer_instance

theorem integral_stableRadialMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : 0 < α)
    (g : ℝ → F) :
    ∫ r, g r ∂(stableRadialMeasure α) = ∫ r in Ioi 0, (α * r ^ (-α - 1)) • g r := by
  rw [stableRadialMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_radialDensity α)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr : 0 < r := hr
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- Integrability with respect to the radial measure: decay faster than `r^α` at zero and growth
slower than `r^α` at infinity. -/
theorem integrable_stableRadialMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (hα : 0 < α)
    {g : ℝ → F} (hg : Continuous g) {K p q : ℝ} (hp : α < p) (hq : q < α)
    (h0 : ∀ r, 0 < r → r ≤ 1 → ‖g r‖ ≤ K * r ^ p) (h1 : ∀ r, 1 ≤ r → ‖g r‖ ≤ K * r ^ q) :
    Integrable g (stableRadialMeasure α) := by
  have hmeas : Measurable fun r : ℝ => (α * r ^ (-α - 1)) := by fun_prop
  rw [stableRadialMeasure, integrable_withDensity_iff_integrable_smul' (measurable_radialDensity α)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change IntegrableOn _ (Ioi (0 : ℝ))
  have hsm : ∀ s : Set ℝ, AEStronglyMeasurable
      (fun r => (ENNReal.ofReal (α * r ^ (-α - 1))).toReal • g r) (volume.restrict s) := fun s =>
    ((measurable_radialDensity α).ennreal_toReal.aestronglyMeasurable).smul hg.aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun r : ℝ => α * K * r ^ (p - α - 1)) (Ioc 0 1) :=
      (((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (by linarith : -1 < p - α - 1)).1).const_mul (α * K))
    refine Integrable.mono' hi (hsm _) ((ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun r hr => ?_))
    have hr0 : 0 < r := hr.1
    rw [norm_smul, ENNReal.toReal_ofReal (by positivity), Real.norm_of_nonneg (by positivity)]
    calc _ ≤ α * r ^ (-α - 1) * (K * r ^ p) := by gcongr; exact h0 r hr0 hr.2
      _ = α * K * (r ^ (-α - 1) * r ^ p) := by ring
      _ = _ := by rw [← Real.rpow_add hr0]; ring_nf
  · have hi : IntegrableOn (fun r : ℝ => α * K * r ^ (q - α - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul (α * K)
    refine Integrable.mono' hi (hsm _) ((ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun r hr => ?_))
    have hr0 : 0 < r := one_pos.trans hr
    rw [norm_smul, ENNReal.toReal_ofReal (by positivity), Real.norm_of_nonneg (by positivity)]
    calc _ ≤ α * r ^ (-α - 1) * (K * r ^ q) := by gcongr; exact h1 r (le_of_lt hr)
      _ = α * K * (r ^ (-α - 1) * r ^ q) := by ring
      _ = _ := by rw [← Real.rpow_add hr0]; ring_nf

/-! ### Homogeneous measures -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The image of `σ ⊗ α r^(-α-1) dr` under `(u, r) ↦ r • u`. -/
noncomputable def stableLevyMeasure (α : ℝ) (σ : Measure E) : Measure E :=
  (σ.prod (stableRadialMeasure α)).map fun p => p.2 • p.1

/-- The image of the measure restricted to `{‖x‖ > 1}` under `x ↦ ‖x‖⁻¹ • x`. -/
noncomputable def spectralMeasure (ν : Measure E) : Measure E :=
  (ν.restrict {x | 1 < ‖x‖}).map fun x => ‖x‖⁻¹ • x

omit [FiniteDimensional ℝ E] in
theorem measurable_polar : Measurable fun p : E × ℝ => p.2 • p.1 :=
  Continuous.measurable (by fun_prop)

theorem measurable_dir : Measurable fun x : E => ‖x‖⁻¹ • x := by fun_prop

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem measurableSet_one_lt_norm : MeasurableSet {x : E | 1 < ‖x‖} :=
  measurableSet_lt measurable_const measurable_norm

variable {σ : Measure E} {ν : Measure E}

omit [FiniteDimensional ℝ E] in
theorem isHomogeneous_stableLevyMeasure (hα : 0 < α) (σ : Measure E) :
    IsHomogeneous α (stableLevyMeasure α σ) := by
  intro r hr
  have h1 : (stableLevyMeasure α σ).map (r • ·) =
      ((σ.map id).prod ((stableRadialMeasure α).map (r * ·))).map fun p => p.2 • p.1 := by
    rw [Measure.map_prod_map _ _ measurable_id (measurable_const_mul r),
      Measure.map_map measurable_polar (measurable_id.prodMap (measurable_const_mul r)),
      stableLevyMeasure, Measure.map_map (measurable_smul_const r) measurable_polar]
    congr 1; funext p; simp [mul_smul]
  rw [h1, map_mul_stableRadialMeasure hα hr, Measure.map_id, Measure.prod_smul_right,
    Measure.map_smul _ measurable_polar.aemeasurable, stableLevyMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem ae_prod_stableRadialMeasure (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    ∀ᵐ p ∂(σ.prod (stableRadialMeasure α)), ‖p.1‖ = 1 ∧ 0 < p.2 :=
  ((Measure.quasiMeasurePreserving_fst (μ := σ) (ν := stableRadialMeasure α)).ae hσ).and
    ((Measure.quasiMeasurePreserving_snd (μ := σ) (ν := stableRadialMeasure α)).ae (ae_stableRadialMeasure_pos α))

theorem stableLevyMeasure_singleton_zero (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    stableLevyMeasure α σ {0} = 0 := by
  rw [stableLevyMeasure, Measure.map_apply measurable_polar (measurableSet_singleton 0)]
  have h := ae_prod_stableRadialMeasure (α := α) hσ
  refine measure_mono_null (fun p hp => ?_) (ae_iff.1 h)
  rintro ⟨h1, h2⟩
  simp only [mem_preimage, mem_singleton_iff, smul_eq_zero, h2.ne', false_or] at hp
  rw [hp, norm_zero] at h1
  exact zero_ne_one h1

/-- Values on sets of polar type. -/
theorem stableLevyMeasure_apply_polar (hα : 0 < α) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1)
    {B : Set E} (hB : MeasurableSet B) {r : ℝ} (hr : 0 < r) :
    stableLevyMeasure α σ {x | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ B} = ENNReal.ofReal (r ^ (-α)) * σ B := by
  have hm : MeasurableSet {x : E | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ B} :=
    (measurableSet_lt measurable_const measurable_norm).inter (measurable_dir hB)
  rw [stableLevyMeasure, Measure.map_apply measurable_polar hm]
  have h1 : (fun p : E × ℝ => p.2 • p.1) ⁻¹' {x | r < ‖x‖ ∧ ‖x‖⁻¹ • x ∈ B} =ᵐ[σ.prod
      (stableRadialMeasure α)] B ×ˢ Ioi r := by
    filter_upwards [ae_prod_stableRadialMeasure (α := α) hσ] with p ⟨h1, h2⟩
    change (r < ‖p.2 • p.1‖ ∧ ‖p.2 • p.1‖⁻¹ • p.2 • p.1 ∈ B) ↔ (p.1 ∈ B ∧ r < p.2)
    rw [norm_smul, h1, mul_one, Real.norm_of_nonneg h2.le, smul_smul, inv_mul_cancel₀ h2.ne',
      one_smul, and_comm]
  rw [measure_congr h1, Measure.prod_prod, stableRadialMeasure_Ioi hα hr, mul_comm]

theorem stableLevyMeasure_norm_gt (hα : 0 < α) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1)
    {r : ℝ} (hr : 0 < r) :
    stableLevyMeasure α σ {x | r < ‖x‖} = ENNReal.ofReal (r ^ (-α)) * σ univ := by
  rw [← stableLevyMeasure_apply_polar hα hσ MeasurableSet.univ hr]; simp

theorem spectralMeasure_stableLevyMeasure (hα : 0 < α) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    spectralMeasure (stableLevyMeasure α σ) = σ := by
  ext B hB
  rw [spectralMeasure, Measure.map_apply measurable_dir hB,
    Measure.restrict_apply (measurable_dir hB), inter_comm]
  have := stableLevyMeasure_apply_polar hα hσ hB one_pos
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at this
  exact this

theorem integrable_levyWeight_radial (hα : α ∈ Ioo (0 : ℝ) 2) :
    Integrable (fun r : ℝ => min 1 (r ^ 2)) (stableRadialMeasure α) := by
  refine integrable_stableRadialMeasure (K := 1) hα.1 (by fun_prop) hα.2 hα.1 (fun r hr _ => ?_)
    fun r _ => ?_
  · rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_two]; exact min_le_right _ _
  · rw [Real.norm_of_nonneg (by positivity), one_mul, Real.rpow_zero]; exact min_le_left _ _

omit [FiniteDimensional ℝ E] in
theorem levyIntegrable_stableLevyMeasure [IsFiniteMeasure σ] (hα : α ∈ Ioo (0 : ℝ) 2)
    (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) : LevyIntegrable (stableLevyMeasure α σ) := by
  unfold LevyIntegrable
  rw [stableLevyMeasure, integrable_map_measure continuous_levyWeight.aestronglyMeasurable
    measurable_polar.aemeasurable]
  have h1 : Integrable (fun p : E × ℝ => (1 : ℝ) * min 1 (p.2 ^ 2)) (σ.prod (stableRadialMeasure α)) :=
    (integrable_const (1 : ℝ)).mul_prod (integrable_levyWeight_radial hα)
  refine h1.congr ?_
  filter_upwards [ae_prod_stableRadialMeasure (α := α) hσ] with p ⟨h1, h2⟩
  simp [levyWeight, norm_smul, h1, abs_of_pos h2]

theorem integral_stableLevyMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [IsFiniteMeasure σ] {f : E → F} (hf : Integrable f (stableLevyMeasure α σ)) :
    ∫ x, f x ∂(stableLevyMeasure α σ) = ∫ u, ∫ r, f (r • u) ∂(stableRadialMeasure α) ∂σ := by
  have h1 := hf
  rw [stableLevyMeasure] at h1 ⊢
  rw [integral_map measurable_polar.aemeasurable h1.aestronglyMeasurable]
  exact integral_prod _ ((integrable_map_measure h1.aestronglyMeasurable
    measurable_polar.aemeasurable).1 h1)

theorem ae_norm_spectralMeasure (ν : Measure E) : ∀ᵐ u ∂(spectralMeasure ν), ‖u‖ = 1 := by
  rw [spectralMeasure, ae_map_iff measurable_dir.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  refine (ae_restrict_iff' measurableSet_one_lt_norm).2 (Eventually.of_forall fun x hx => ?_)
  have : (0 : ℝ) < ‖x‖ := one_pos.trans hx
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this.ne']

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem LevyIntegrable.measure_norm_gt_lt_top (h : LevyIntegrable ν) {r : ℝ} (hr : 0 < r) :
    ν {x | r < ‖x‖} < ∞ := by
  have h1 : 0 < min 1 (r ^ 2) := lt_min one_pos (by positivity)
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_) (Integrable.measure_ge_lt_top h h1)
  have hx : r < ‖x‖ := hx
  exact min_le_min_left 1 (pow_le_pow_left₀ hr.le hx.le 2)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem LevyIntegrable.isFiniteMeasure_spectralMeasure (h : LevyIntegrable ν) :
    IsFiniteMeasure (spectralMeasure ν) := by
  have : IsFiniteMeasure (ν.restrict {x | 1 < ‖x‖}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_norm_gt_lt_top one_pos⟩
  unfold spectralMeasure; infer_instance

/-- **Polar decomposition of homogeneous Lévy measures.** -/
theorem IsHomogeneous.eq_stableLevyMeasure (hα : 0 < α) (h : IsHomogeneous α ν) (hν : LevyIntegrable ν)
    (h0 : ν {0} = 0) : ν = stableLevyMeasure α (spectralMeasure ν) := by
  have hfin := hν.isFiniteMeasure_spectralMeasure
  have hsf := hν.sigmaFinite h0
  have hΦ : Measurable fun x : E => (‖x‖⁻¹ • x, ‖x‖) := measurable_dir.prodMk measurable_norm
  have h1 : (spectralMeasure ν).prod (stableRadialMeasure α) = ν.map fun x => (‖x‖⁻¹ • x, ‖x‖) := by
    refine Measure.prod_eq fun B s hB hs => ?_
    set κ : Measure ℝ := (ν.restrict ((fun x => ‖x‖⁻¹ • x) ⁻¹' B)).map (‖·‖) with hκ
    have hκs : ∀ s, MeasurableSet s → κ s = ν ((fun x => ‖x‖⁻¹ • x) ⁻¹' B ∩ (‖·‖) ⁻¹' s) :=
      fun s hs => by
        rw [hκ, Measure.map_apply measurable_norm hs, Measure.restrict_apply (measurable_norm hs),
          inter_comm]
    have h2 : κ = spectralMeasure ν B • stableRadialMeasure α := by
      refine eq_smul_stableRadialMeasure hα (measure_ne_top _ _) ?_ fun r hr => ?_
      · rw [hκs _ measurableSet_Iic]
        refine measure_mono_null (fun x hx => ?_) h0
        simpa using hx.2
      · have hset : MeasurableSet {x : E | ‖x‖⁻¹ • x ∈ B ∧ 1 < ‖x‖} :=
          (measurable_dir hB).inter measurableSet_one_lt_norm
        have h3 := congrArg (fun ρ => ρ {x : E | ‖x‖⁻¹ • x ∈ B ∧ 1 < ‖x‖}) (h r⁻¹ (inv_pos.2 hr))
        simp only [Measure.map_apply (measurable_smul_const _) hset, smul_apply,
          smul_eq_mul] at h3
        rw [hκs _ measurableSet_Ioi, spectralMeasure, Measure.map_apply measurable_dir hB,
          Measure.restrict_apply (measurable_dir hB), mul_comm, Real.rpow_neg hr.le,
          ← Real.inv_rpow hr.le]
        refine Eq.trans ?_ h3
        congr 1
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_ofPred_eq, norm_smul, norm_inv,
          Real.norm_of_nonneg hr.le, mul_inv, inv_inv, smul_smul]
        have e1 : r * ‖x‖⁻¹ * r⁻¹ = ‖x‖⁻¹ := by field_simp
        rw [e1, ← div_eq_inv_mul, one_lt_div hr]
    rw [Measure.map_apply hΦ (hB.prod hs)]
    have h4 := hκs s hs
    rw [h2, smul_apply, smul_eq_mul] at h4
    rw [h4]; rfl
  rw [stableLevyMeasure, h1, Measure.map_map measurable_polar hΦ]
  conv_lhs => rw [← Measure.map_id (μ := ν)]
  congr 1
  funext x
  by_cases hx : x = 0
  · simp [hx]
  · simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- A pair for the Lévy–Khintchine formula without Gaussian part from a spectral measure. -/
theorem isLevyPair_stableLevyMeasure [IsFiniteMeasure σ] (hα : α ∈ Ioo (0 : ℝ) 2)
    (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) : IsLevyPair 0 (stableLevyMeasure α σ) where
  nonneg _ := le_rfl
  symm _ _ := rfl
  levyIntegrable := levyIntegrable_stableLevyMeasure hα hσ
  singleton_zero := stableLevyMeasure_singleton_zero hσ

/-- **Stable laws in terms of the spectral measure.** A nondegenerate law is stable if and only if it
is Gaussian or, for some `α ∈ (0, 2)` and some finite nonzero measure `σ` on the unit sphere, its
triplet is `(b, 0, stableLevyMeasure α σ)`. -/
theorem isStable_iff_spectral {μ : Measure E} (hμ : IsNondegenerate μ) :
    IsStable μ ↔ (∃ b C, C ≠ 0 ∧ HasLevyTriplet μ b C 0) ∨
      ∃ α ∈ Ioo (0 : ℝ) 2, ∃ σ : Measure E, IsFiniteMeasure σ ∧ σ ≠ 0 ∧ (∀ᵐ u ∂σ, ‖u‖ = 1) ∧
        ∃ b, HasLevyTriplet μ b 0 (stableLevyMeasure α σ) := by
  constructor
  · intro h
    obtain ⟨b, C, ν, hT, hC⟩ := isStable_iff.1 h
    have hne := hT.isNondegenerate_iff.1 hμ
    by_cases hν : ν = 0
    · subst hν
      exact Or.inl ⟨b, C, fun hC0 => hne ⟨hC0, rfl⟩, hT⟩
    · obtain ⟨rfl, α, hα, hhom⟩ := hC.resolve_left hν
      have hEq := hhom.eq_stableLevyMeasure hα.1 hT.levyIntegrable hT.singleton_zero
      refine Or.inr ⟨α, hα, spectralMeasure ν, hT.levyIntegrable.isFiniteMeasure_spectralMeasure,
        fun h0 => hν ?_, ae_norm_spectralMeasure ν, b, hEq ▸ hT⟩
      rw [hEq, h0]; simp [stableLevyMeasure]
  · rintro (⟨b, C, -, hT⟩ | ⟨α, hα, σ, hσf, -, hσ, b, hT⟩)
    · exact hT.isStable_gaussian
    · exact hT.isStable_of_isHomogeneous hα.1 (isHomogeneous_stableLevyMeasure hα.1 σ)

end InfinitelyDivisible
