/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.SelfDecomposable

/-!
# Unimodal laws

A law `μ` on a finite-dimensional space is `α`-unimodal about the origin if `c ^ α μ (c⁻¹ B) ≤ μ B`
for `0 < c < 1`. For `α = 1` on the line this says that the distribution function is convex on
`(-∞, 0)` and concave on `(0, ∞)` (see `UnimodalReal`), and for `α` equal to the dimension it is
star unimodality.

* `isAlphaUnimodal_iff_exists_scaleMixture`: `μ` is `α`-unimodal iff it is the law of `U ^ (1/α) • Z`
  with `U` uniform on `(0, 1)` and independent of `Z` (Khintchine for `α = 1`, Olshen and Savage in
  general);
* `IsAlphaUnimodal.of_tendsto_charFun`: weak limits of `α`-unimodal laws are `α`-unimodal.

See Gnedenko and Kolmogorov (1968), §32; Olshen and Savage (1970).
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tight sequences of laws have weakly convergent subsequences. -/
theorem exists_tendsto_subseq_of_isTight {R : ℕ → ProbabilityMeasure E}
    (h : IsTightMeasureSet (range fun n => (R n : Measure E))) :
    ∃ (Q : ProbabilityMeasure E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (R ∘ φ) atTop (𝓝 Q) := by
  have ht' : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ range R} := by
    convert! h using 1
    ext μ; simp
  obtain ⟨Q, -, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet ht').tendsto_subseq
    (x := R) fun n => subset_closure (mem_range_self n)
  exact ⟨Q, φ, hφ, hlim⟩

/-- A law is `α`-unimodal about the origin if `c ^ α μ (c⁻¹ B) ≤ μ B` for `0 < c < 1`. -/
structure IsAlphaUnimodal (α : ℝ) (μ : Measure E) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  smul_map_le : ∀ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (c ^ α) • μ.map (c • ·) ≤ μ

/-- The law of `U ^ (1/α) • Z` with `U` uniform on `(0, 1)` and independent of `Z`. -/
noncomputable def scaleMixture (α : ℝ) (ρ : Measure E) : Measure E :=
  ((volume.restrict (Ioc (0 : ℝ) 1)).prod ρ).map fun p => p.1 ^ (1 / α) • p.2

instance isProbabilityMeasure_restrict_Ioc :
    IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩

variable {α : ℝ} {μ ρ : Measure E}

omit [FiniteDimensional ℝ E] in
theorem measurable_scale [SecondCountableTopology E] (α : ℝ) :
    Measurable fun p : ℝ × E => p.1 ^ (1 / α) • p.2 := by fun_prop

instance isProbabilityMeasure_scaleMixture (α : ℝ) (ρ : Measure E) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (scaleMixture α ρ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scale α).aemeasurable).2 inferInstance

theorem scaleMixture_apply (α : ℝ) (ρ : Measure E) [IsProbabilityMeasure ρ] {B : Set E}
    (hB : MeasurableSet B) : scaleMixture α ρ B =
      ∫⁻ z, volume ({u : ℝ | u ^ (1 / α) • z ∈ B} ∩ Ioc 0 1) ∂ρ := by
  rw [scaleMixture, Measure.map_apply (measurable_scale α) hB,
    Measure.prod_apply_symm (measurable_scale α hB)]
  refine lintegral_congr fun z => ?_
  rw [Measure.restrict_apply ((measurable_scale α hB).preimage (by fun_prop))]
  rfl

theorem charFun_scaleMixture (α : ℝ) (ρ : Measure E) [IsProbabilityMeasure ρ] (t : E) :
    charFun (scaleMixture α ρ) t = ∫ u in (0 : ℝ)..1, charFun ρ (u ^ (1 / α) • t) := by
  have hi : Integrable (fun p : ℝ × E => exp (⟪p.1 ^ (1 / α) • p.2, t⟫ * I))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod ρ) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun p => by rw [Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply, scaleMixture, integral_map (measurable_scale α).aemeasurable
    (by fun_prop), integral_prod _ hi, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [charFun_apply, real_inner_smul_left, real_inner_smul_right]

/-- The law of `U ^ (1/α) • Z` is `α`-unimodal. -/
theorem isAlphaUnimodal_scaleMixture (hα : 0 < α) (ρ : Measure E) [IsProbabilityMeasure ρ] :
    IsAlphaUnimodal α (scaleMixture α ρ) := by
  refine ⟨inferInstance, fun c hc => Measure.le_iff.2 fun B hB => ?_⟩
  have hq : 0 < c ^ α := Real.rpow_pos_of_pos hc.1 _
  have hq1 : c ^ α ≤ 1 := Real.rpow_le_one hc.1.le hc.2.le hα.le
  have hcm : Measurable fun x : E => c • x := measurable_const_smul c
  rw [smul_apply, Measure.map_apply hcm hB, scaleMixture_apply α ρ (hcm hB),
    scaleMixture_apply α ρ hB, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  set S : Set ℝ := {u : ℝ | u ^ (1 / α) • z ∈ B}
  have h1 : {u : ℝ | u ^ (1 / α) • z ∈ (fun x : E => c • x) ⁻¹' B} ∩ Ioc 0 1 =
      (c ^ α * ·) ⁻¹' (S ∩ Ioc 0 (c ^ α)) := by
    ext u
    have h2 : 0 < u → (c ^ α * u) ^ (1 / α) = c * u ^ (1 / α) := fun hu => by
      rw [Real.mul_rpow hq.le hu.le, ← Real.rpow_mul hc.1.le, mul_one_div_cancel hα.ne', Real.rpow_one]
    have h3 : 0 < c ^ α * u ↔ 0 < u := mul_pos_iff_of_pos_left hq
    have h4 : c ^ α * u ≤ c ^ α ↔ u ≤ 1 := mul_le_iff_le_one_right hq
    change (c • u ^ (1 / α) • z ∈ B ∧ 0 < u ∧ u ≤ 1) ↔
      ((c ^ α * u) ^ (1 / α) • z ∈ B ∧ 0 < c ^ α * u ∧ c ^ α * u ≤ c ^ α)
    rw [h3, h4]
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    · rw [h2 h.2.1, mul_smul]; exact h.1
    · have := h.1
      rwa [h2 h.2.1, mul_smul] at this
  rw [h1, Real.volume_preimage_mul_left hq.ne', ← mul_assoc, abs_of_pos (inv_pos.2 hq),
    ← ENNReal.ofReal_mul hq.le, mul_inv_cancel₀ hq.ne', ENNReal.ofReal_one, one_mul]
  exact measure_mono (inter_subset_inter_right _ (Ioc_subset_Ioc_right hq1))

theorem charFun_add_smul {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (t : E) :
    charFun (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) t =
      p * charFun μ₁ t + q * charFun μ₂ t := by
  have hi : ∀ (μ : Measure E) [IsProbabilityMeasure μ] (a : ℝ),
      Integrable (fun x : E => exp (⟪x, t⟫ * I)) (ENNReal.ofReal a • μ) := fun μ _ a =>
    (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])).smul_measure ENNReal.ofReal_ne_top
  rw [charFun_apply, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, Complex.real_smul,
    Complex.real_smul, ← charFun_apply, ← charFun_apply]

/-- Unimodality through characteristic functions. -/
theorem isAlphaUnimodal_iff_charFun [IsProbabilityMeasure μ] (hα : 0 < α) :
    IsAlphaUnimodal α μ ↔ ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧
      ∀ t, charFun μ t = (c ^ α : ℝ) * charFun μ (c • t) + (1 - c ^ α : ℝ) * charFun ρ t := by
  have hq : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < c ^ α ∧ c ^ α < 1 := fun c hc =>
    ⟨Real.rpow_pos_of_pos hc.1 _, Real.rpow_lt_one hc.1.le hc.2 hα⟩
  have hmap : ∀ c : ℝ, IsProbabilityMeasure (μ.map (c • ·)) := fun c =>
    (Measure.isProbabilityMeasure_map_iff (measurable_const_smul c).aemeasurable).2 inferInstance
  have hcf : ∀ (c : ℝ) t, charFun (μ.map (c • ·)) t = charFun μ (c • t) := fun c t =>
    charFun_map_smul c t
  constructor
  · intro h c hc
    obtain ⟨h0, h1⟩ := hq c hc
    have := hmap c
    set ν := ENNReal.ofReal (c ^ α) • μ.map (c • ·)
    have hν : IsFiniteMeasure ν := Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hle : ν ≤ μ := h.smul_map_le c hc
    have hr : ENNReal.ofReal (1 - c ^ α) ≠ 0 := by simpa using h1
    set ρ := (ENNReal.ofReal (1 - c ^ α))⁻¹ • (μ - ν)
    have hsum : ν + ENNReal.ofReal (1 - c ^ α) • ρ = μ := by
      rw [smul_smul, ENNReal.mul_inv_cancel hr ENNReal.ofReal_ne_top, one_smul, add_comm]
      exact Measure.sub_add_cancel_of_le hle
    have hρ : IsProbabilityMeasure ρ := ⟨by
      rw [smul_apply, Measure.sub_apply MeasurableSet.univ hle, smul_apply, measure_univ,
        measure_univ, smul_eq_mul, smul_eq_mul, mul_one, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one]
      exact ENNReal.inv_mul_cancel hr ENNReal.ofReal_ne_top⟩
    refine ⟨ρ, hρ, fun t => ?_⟩
    conv_lhs => rw [← hsum]
    rw [charFun_add_smul h0.le (sub_nonneg.2 h1.le), hcf]
  · intro h
    refine ⟨inferInstance, fun c hc => ?_⟩
    obtain ⟨h0, h1⟩ := hq c hc
    have := hmap c
    obtain ⟨ρ, hρ, h2⟩ := h c hc
    have : IsFiniteMeasure (ENNReal.ofReal (c ^ α) • μ.map (c • ·)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have : IsFiniteMeasure (ENNReal.ofReal (1 - c ^ α) • ρ) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hsum : ENNReal.ofReal (c ^ α) • μ.map (c • ·) + ENNReal.ofReal (1 - c ^ α) • ρ = μ :=
      Measure.ext_of_charFun (funext fun t => by
        rw [charFun_add_smul h0.le (sub_nonneg.2 h1.le), hcf, ← h2])
    conv_rhs => rw [← hsum]
    exact Measure.le_add_right le_rfl

/-- **Weak limits of unimodal laws are unimodal.** -/
theorem IsAlphaUnimodal.of_tendsto_charFun (hα : 0 < α) {P : ℕ → Measure E} [IsProbabilityMeasure μ]
    (hP : ∀ n, IsAlphaUnimodal α (P n))
    (h : ∀ t, Tendsto (fun n => charFun (P n) t) atTop (𝓝 (charFun μ t))) : IsAlphaUnimodal α μ := by
  have := fun n => (hP n).isProbabilityMeasure
  refine (isAlphaUnimodal_iff_charFun hα).2 fun c hc => ?_
  choose ρ hρ h1 using fun n => (isAlphaUnimodal_iff_charFun hα).1 (hP n) c hc
  have hq : (0 : ℝ) < 1 - c ^ α := sub_pos.2 (Real.rpow_lt_one hc.1.le hc.2 hα)
  have hq' : ((1 - c ^ α : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have h2 : ∀ t, Tendsto (fun n => charFun (ρ n) t) atTop
      (𝓝 ((charFun μ t - (c ^ α : ℝ) * charFun μ (c • t)) / (1 - c ^ α : ℝ))) := fun t => by
    refine (((h t).sub ((h (c • t)).const_mul _)).div_const _).congr fun n => ?_
    rw [h1 n t, add_sub_cancel_left, mul_div_cancel_left₀ _ hq']
  have hcont : Continuous fun t : E =>
      (charFun μ t - (c ^ α : ℝ) * charFun μ (c • t)) / (1 - c ^ α : ℝ) := by
    have hc := continuous_charFun (μ := μ)
    exact (hc.sub (continuous_const.mul (hc.comp (continuous_const_smul c)))).div_const _
  obtain ⟨R, hR, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (P := fun n => ⟨ρ n, hρ n⟩) hcont.continuousAt h2
  refine ⟨R, inferInstance, fun t => ?_⟩
  rw [congrFun hR t, mul_div_cancel₀ _ hq', add_sub_cancel]

/-- **Khintchine's representation.** An `α`-unimodal law is the law of `U ^ (1/α) • Z`. -/
theorem IsAlphaUnimodal.exists_scaleMixture (hα : 0 < α) (h : IsAlphaUnimodal α μ) :
    ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ μ = scaleMixture α ρ := by
  have := h.isProbabilityMeasure
  set q : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hq : ∀ n, q n ∈ Ioo (0 : ℝ) 1 := fun n => by
    have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h2 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h1]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact ⟨sub_pos.2 h2, sub_lt_self _ (by positivity)⟩
  have hc : ∀ n, q n ^ (1 / α) ∈ Ioo (0 : ℝ) 1 := fun n =>
    ⟨Real.rpow_pos_of_pos (hq n).1 _, Real.rpow_lt_one (hq n).1.le (hq n).2 (by positivity)⟩
  have hcα : ∀ n, (q n ^ (1 / α)) ^ α = q n := fun n => by
    rw [← Real.rpow_mul (hq n).1.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  choose ρ hρ h1 using fun n => (isAlphaUnimodal_iff_charFun hα).1 h _ (hc n)
  simp only [hcα] at h1
  have hpow : Continuous fun s : ℝ => s ^ (1 / α) := Real.continuous_rpow_const (by positivity)
  -- the mixtures of the residual laws converge to `μ`
  have h2 : ∀ t, Tendsto (fun n => charFun (scaleMixture α (ρ n)) t) atTop (𝓝 (charFun μ t)) := by
    intro t
    set B : ℝ → ℂ := fun s => charFun μ (s ^ (1 / α) • t)
    have hB : Continuous B := (continuous_charFun (μ := μ)).comp (hpow.smul continuous_const)
    have h3 : ∀ n, charFun (scaleMixture α (ρ n)) t =
        ((1 - q n : ℝ) : ℂ)⁻¹ * ∫ s in (q n)..1, B s := fun n => by
      have hne : ((1 - q n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sub_pos.2 (hq n).2).ne'
      have h4 : ∀ s ∈ uIcc (0 : ℝ) 1, charFun (ρ n) (s ^ (1 / α) • t) =
          ((1 - q n : ℝ) : ℂ)⁻¹ * (B s - (q n : ℝ) • B (q n * s)) := fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        have h5 : B (q n * s) = charFun μ (q n ^ (1 / α) • s ^ (1 / α) • t) := by
          simp only [B]; rw [Real.mul_rpow (hq n).1.le hs.1, mul_smul]
        rw [h5, Complex.real_smul]
        simp only [B]
        rw [h1 n (s ^ (1 / α) • t), add_sub_cancel_left, inv_mul_cancel_left₀ hne]
      rw [charFun_scaleMixture, intervalIntegral.integral_congr h4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
          (hB.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_left, mul_zero,
        mul_one, intervalIntegral.integral_interval_sub_left (hB.intervalIntegrable _ _)
          (hB.intervalIntegrable _ _)]
    have h4 : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, B u) (B 1) 1 :=
      intervalIntegral.integral_hasDerivAt_right (hB.intervalIntegrable _ _)
        (hB.stronglyMeasurableAtFilter _ _) hB.continuousAt
    have h5 : Tendsto (fun n : ℕ => q n - 1) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (sub_neg.2 (hq n).2).ne⟩
      have h6 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      have h7 := (h6.const_div_atTop 1).neg
      simpa [q] using h7
    have h6 := h4.tendsto_slope_zero.comp h5
    have h7 : B 1 = charFun μ t := by simp [B]
    rw [h7] at h6
    refine h6.congr fun n => ?_
    rw [h3, Function.comp_apply, add_sub_cancel, intervalIntegral.integral_interval_sub_left
      (hB.intervalIntegrable _ _) (hB.intervalIntegrable _ _), intervalIntegral.integral_symm,
      Complex.real_smul]
    have : (((q n - 1)⁻¹ : ℝ) : ℂ) = -((1 - q n : ℝ) : ℂ)⁻¹ := by
      rw [← neg_sub, inv_neg]; push_cast; rfl
    rw [this]; ring
  -- the residual laws are tight
  have ht : IsTightMeasureSet (range fun n => scaleMixture α (ρ n)) :=
    isTightMeasureSet_of_tendsto_charFun (continuous_charFun (μ := μ)).continuousAt h2
  set κ : ℝ := (1 / 2) ^ (1 / α)
  have hκ : 0 < κ := by positivity
  have htail : ∀ n (R : ℝ), 0 ≤ R → ρ n {x | R / κ < ‖x‖} ≤ 2 * scaleMixture α (ρ n) {x | R < ‖x‖} := by
    intro n R hR
    have hm : ∀ a : ℝ, MeasurableSet {x : E | a < ‖x‖} := fun a =>
      (isOpen_lt continuous_const continuous_norm).measurableSet
    rw [scaleMixture_apply α _ (hm R), ← lintegral_const_mul' _ _ (by simp), ← lintegral_indicator_one (hm _)]
    refine lintegral_mono fun z => ?_
    by_cases hz : R / κ < ‖z‖
    · rw [indicator_of_mem (show z ∈ {x : E | R / κ < ‖x‖} from hz)]
      have h3 : Ioc (1 / 2 : ℝ) 1 ⊆ {u : ℝ | u ^ (1 / α) • z ∈ {x : E | R < ‖x‖}} ∩ Ioc 0 1 := by
        intro u hu
        have hu0 : 0 < u := by linarith [hu.1]
        refine ⟨?_, hu0, hu.2⟩
        change R < ‖u ^ (1 / α) • z‖
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        have h4 : κ ≤ u ^ (1 / α) := Real.rpow_le_rpow (by norm_num) hu.1.le (by positivity)
        rw [div_lt_iff₀ hκ, mul_comm] at hz
        exact hz.trans_le (by gcongr)
      calc (1 : ℝ≥0∞) = 2 * volume (Ioc (1 / 2 : ℝ) 1) := by
            rw [Real.volume_Ioc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
              ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
        _ ≤ _ := by gcongr
    · rw [indicator_of_notMem (show z ∉ {x : E | R / κ < ‖x‖} from hz)]
      exact zero_le
  have ht' : IsTightMeasureSet (range ρ) := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have h3 := tendsto_measure_norm_gt_of_isTightMeasureSet ht
    have h4 : Tendsto (fun R : ℝ => R * κ) atTop atTop := tendsto_id.atTop_mul_const hκ
    have h5 := ENNReal.Tendsto.const_mul (h3.comp h4) (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    rw [mul_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_ge_atTop 0] with R hR
    refine iSup₂_le fun σ hσ => ?_
    obtain ⟨n, rfl⟩ := hσ
    have h6 := htail n (R * κ) (by positivity)
    rw [mul_div_cancel_right₀ _ hκ.ne'] at h6
    refine h6.trans ?_
    gcongr
    exact le_iSup₂_of_le (scaleMixture α (ρ n)) ⟨n, rfl⟩ le_rfl
  obtain ⟨Q, φ, hφ, hlim⟩ := exists_tendsto_subseq_of_isTight (R := fun n => ⟨ρ n, hρ n⟩) ht'
  refine ⟨Q, inferInstance, Measure.ext_of_charFun (funext fun t => ?_)⟩
  refine tendsto_nhds_unique ((h2 t).comp hφ.tendsto_atTop) ?_
  simp only [Function.comp_def, charFun_scaleMixture]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun s _ =>
      norm_charFun_le_one _) intervalIntegrable_const (ae_of_all _ fun s _ => ?_)
  · exact ((continuous_charFun (μ := ρ (φ n))).comp (hpow.smul continuous_const)).aestronglyMeasurable
  · exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim _

/-- **Khintchine's theorem on unimodal laws**, for general `α`. -/
theorem isAlphaUnimodal_iff_exists_scaleMixture (hα : 0 < α) :
    IsAlphaUnimodal α μ ↔ ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ μ = scaleMixture α ρ :=
  ⟨fun h => h.exists_scaleMixture hα, fun ⟨ρ, _, h⟩ => h ▸ isAlphaUnimodal_scaleMixture hα ρ⟩

end InfinitelyDivisible
