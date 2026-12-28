/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Tail quantile functions

For a nonnegative function `f`, the tail quantile function `tailQuantile μ f` is the generalized inverse
of the tail function `t ↦ μ {t < f}`. It is also called the decreasing rearrangement of `f`. For a random
variable `X`, the function `tailQuantile μ (‖X ·‖ₑ)` is the quantile function `Q_X` of `|X|` in Rio's book.

All integrals are Lebesgue integrals of functions with values in `[0, ∞]`, so that no integrability
conditions are needed.

## Main results

* `lt_tailQuantile_iff`: `t < Q u` if and only if `u < μ {t < f}`.
* `lintegral_mul_le_tailQuantile`: `∫ f g dν ≤ ∫₀ᵃ Q_f Q_g` for each measure `ν ≤ μ` of total mass at most
  `a` (Hardy and Littlewood).
* `exists_lintegral_tailQuantile_eq`: `∫₀ᵃ Q_f = ∫ f dν` for some such `ν`, whose density is a function
  of `f`.
* `lintegral_tailQuantile_mul_mul_le`: `∫₀ᵃ Q_{fg} w ≤ ∫₀ᵃ Q_f Q_g w` for each nonincreasing weight `w`.
* `lintegral_tailQuantile_add_mul_le`: `∫₀ᵃ Q_{f+g} w ≤ ∫₀ᵃ (Q_f + Q_g) w`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace StrongMixing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ ν : Measure Ω}

/-- The tail quantile function: the generalized inverse of `t ↦ μ {t < f}`. -/
noncomputable def tailQuantile (μ : Measure Ω) (f : Ω → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ :=
  sInf {t | μ {ω | t < f ω} ≤ ENNReal.ofReal u}

theorem lt_tailQuantile_iff {f : Ω → ℝ≥0∞} {u : ℝ} {t : ℝ≥0∞} :
    t < tailQuantile μ f u ↔ ENNReal.ofReal u < μ {ω | t < f ω} := by
  rw [← not_iff_not, not_lt, not_lt]
  refine ⟨fun h => ?_, fun h => sInf_le h⟩
  set S := {t | μ {ω | t < f ω} ≤ ENNReal.ofReal u}
  have hS : S.Nonempty := ⟨⊤, by simp [S]⟩
  obtain ⟨s, hs, hsl, hsS⟩ := exists_seq_tendsto_sInf hS (OrderBot.bddBelow S)
  have hsub : {ω | t < f ω} ⊆ ⋃ n, {ω | s n < f ω} := fun ω hω => by
    obtain ⟨n, hn⟩ := (hsl.eventually (gt_mem_nhds (lt_of_le_of_lt h hω))).exists
    exact mem_iUnion.2 ⟨n, hn⟩
  have hmono : Monotone fun n => {ω | s n < f ω} := fun m n hmn ω hω =>
    lt_of_le_of_lt (hs hmn) hω
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le hsS

theorem tailQuantile_le_iff {f : Ω → ℝ≥0∞} {u : ℝ} {t : ℝ≥0∞} :
    tailQuantile μ f u ≤ t ↔ μ {ω | t < f ω} ≤ ENNReal.ofReal u := by
  rw [← not_lt, lt_tailQuantile_iff, not_lt]

theorem tailQuantile_antitone (μ : Measure Ω) (f : Ω → ℝ≥0∞) : Antitone (tailQuantile μ f) :=
  fun _ _ h => sInf_le_sInf fun _ ht => le_trans ht (ENNReal.ofReal_le_ofReal h)

@[fun_prop]
theorem measurable_tailQuantile (μ : Measure Ω) (f : Ω → ℝ≥0∞) : Measurable (tailQuantile μ f) :=
  (tailQuantile_antitone μ f).measurable

theorem tailQuantile_mono_measure (h : ν ≤ μ) (f : Ω → ℝ≥0∞) (u : ℝ) :
    tailQuantile ν f u ≤ tailQuantile μ f u := sInf_le_sInf fun _ ht => le_trans (h _) ht

theorem tailQuantile_mono_ae {f g : Ω → ℝ≥0∞} (h : f ≤ᵐ[μ] g) (u : ℝ) :
    tailQuantile μ f u ≤ tailQuantile μ g u :=
  sInf_le_sInf fun _ ht => le_trans (measure_mono_ae (h.mono fun _ hω h' => lt_of_lt_of_le h' hω)) ht

theorem tailQuantile_congr_ae {f g : Ω → ℝ≥0∞} (h : f =ᵐ[μ] g) : tailQuantile μ f = tailQuantile μ g :=
  funext fun u => le_antisymm (tailQuantile_mono_ae h.le u) (tailQuantile_mono_ae h.symm.le u)

theorem tailQuantile_le_of_ae_le {f : Ω → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ᵐ ω ∂μ, f ω ≤ c) (u : ℝ) :
    tailQuantile μ f u ≤ c := by
  rw [tailQuantile_le_iff]
  have : μ {ω | c < f ω} = 0 := by simpa only [not_le] using ae_iff.1 h
  simp [this]

/-- Only the distribution of `f` matters. -/
theorem tailQuantile_eq_of_tail_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    {f : Ω → ℝ≥0∞} {g : Ω' → ℝ≥0∞} (h : ∀ t, μ {ω | t < f ω} = μ' {ω | t < g ω}) :
    tailQuantile μ f = tailQuantile μ' g := by
  ext1 u; simp only [tailQuantile, h]

theorem tailQuantile_rpow (f : Ω → ℝ≥0∞) {p : ℝ} (hp : 0 < p) (u : ℝ) :
    tailQuantile μ (fun ω => f ω ^ p) u = tailQuantile μ f u ^ p := by
  refine eq_of_forall_lt_iff fun t => ?_
  have h1 : ∀ x : ℝ≥0∞, t < x ^ p ↔ t ^ p⁻¹ < x := fun x => by
    rw [← ENNReal.rpow_lt_rpow_iff (z := p) hp (x := t ^ p⁻¹), ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
      ENNReal.rpow_one]
  rw [h1, lt_tailQuantile_iff, lt_tailQuantile_iff]
  simp only [h1]

theorem tailQuantile_const_mul (f : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ⊤) (u : ℝ) :
    tailQuantile μ (fun ω => c * f ω) u = c * tailQuantile μ f u := by
  refine eq_of_forall_lt_iff fun t => ?_
  have h1 : ∀ x : ℝ≥0∞, t < c * x ↔ t / c < x := fun x => by
    rw [ENNReal.div_lt_iff (.inl hc) (.inl hc'), mul_comm]
  rw [h1, lt_tailQuantile_iff, lt_tailQuantile_iff]
  simp only [h1]

/-! ### Layer cake formulas -/

theorem lintegral_indicator_lt_eq (y : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal t < y}.indicator 1 t = y := by
  have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < y} := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
  rcases eq_or_ne y ⊤ with rfl | hy
  · simp
  · have : {t : ℝ | ENNReal.ofReal t < y} ∩ Ioi 0 = Ioo 0 y.toReal := by
      ext t
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo]
      rw [and_comm]
      exact and_congr_right fun ht => ENNReal.ofReal_lt_iff_lt_toReal ht.le hy
    rw [this, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hy]

theorem lintegral_eq_lintegral_tail {f : Ω → ℝ≥0∞} [SFinite μ] (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {ω | ENNReal.ofReal t < f ω} := by
  wlog hf' : Measurable f generalizing f
  · rw [lintegral_congr_ae hf.ae_eq_mk, this hf.measurable_mk.aemeasurable hf.measurable_mk]
    refine lintegral_congr fun t => measure_congr ?_
    filter_upwards [hf.ae_eq_mk] with ω hω
    rw [hω]
  have hm : MeasurableSet {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  calc ∫⁻ ω, f ω ∂μ = ∫⁻ ω, (∫⁻ t in Ioi (0 : ℝ),
          {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, t)) ∂μ :=
        lintegral_congr fun ω => (lintegral_indicator_lt_eq (f ω)).symm
    _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ ω,
          {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, t) ∂μ :=
        lintegral_lintegral_swap ((measurable_one.indicator hm).aemeasurable)
    _ = _ := lintegral_congr fun t => by
        rw [← lintegral_indicator_one (measurableSet_lt measurable_const hf')]; rfl

theorem lintegral_mul_eq_lintegral_tail {f g : Ω → ℝ≥0∞} [SFinite μ] (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) :
    ∫⁻ ω, f ω * g ω ∂μ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      μ ({ω | ENNReal.ofReal s < f ω} ∩ {ω | ENNReal.ofReal t < g ω}) := by
  wlog h : Measurable f ∧ Measurable g generalizing f g
  · rw [lintegral_congr_ae (f := fun ω => f ω * g ω)
      (g := fun ω => hf.mk f ω * hg.mk g ω) (hf.ae_eq_mk.mul hg.ae_eq_mk), this hf.measurable_mk.aemeasurable
      hg.measurable_mk.aemeasurable ⟨hf.measurable_mk, hg.measurable_mk⟩]
    refine lintegral_congr fun s => lintegral_congr fun t => measure_congr ?_
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with ω h1 h2
    change (ENNReal.ofReal s < hf.mk f ω ∧ ENNReal.ofReal t < hg.mk g ω) ↔
      (ENNReal.ofReal s < f ω ∧ ENNReal.ofReal t < g ω)
    rw [h1, h2]
  obtain ⟨hf', hg'⟩ := h
  have h1 : ∀ s : ℝ, MeasurableSet {ω | ENNReal.ofReal s < f ω} := fun s => measurableSet_lt measurable_const hf'
  have hm : MeasurableSet {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  calc ∫⁻ ω, f ω * g ω ∂μ
      = ∫⁻ ω, (∫⁻ s in Ioi (0 : ℝ),
          {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, s) * g ω) ∂μ :=
        lintegral_congr fun ω => by
          rw [lintegral_mul_const (f := fun s => {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator
            (1 : Ω × ℝ → ℝ≥0∞) (ω, s)) _ ((measurable_one.indicator hm).comp measurable_prodMk_left)]
          exact congrArg (· * g ω) (lintegral_indicator_lt_eq (f ω)).symm
    _ = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ ω,
          {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, s) * g ω ∂μ :=
        lintegral_lintegral_swap (((measurable_one.indicator hm).mul (by fun_prop)).aemeasurable)
    _ = _ := lintegral_congr fun s => by
        have e : ∀ ω, {p : Ω × ℝ | ENNReal.ofReal p.2 < f p.1}.indicator (1 : Ω × ℝ → ℝ≥0∞) (ω, s) * g ω =
            {ω | ENNReal.ofReal s < f ω}.indicator g ω := fun ω => by
          by_cases hω : ENNReal.ofReal s < f ω
          · rw [indicator_of_mem (show (ω, s) ∈ _ from hω), indicator_of_mem (show ω ∈ _ from hω)]; simp
          · rw [indicator_of_notMem (show (ω, s) ∉ _ from hω), indicator_of_notMem (show ω ∉ _ from hω)]; simp
        simp_rw [e]
        rw [lintegral_indicator (h1 s), lintegral_eq_lintegral_tail hg'.aemeasurable]
        exact lintegral_congr fun t => by
          rw [Measure.restrict_apply (measurableSet_lt measurable_const hg'), inter_comm]

theorem volume_restrict_tailQuantile (f : Ω → ℝ≥0∞) (a : ℝ) (t : ℝ≥0∞) :
    (volume.restrict (Ioo 0 a)) {u | t < tailQuantile μ f u} = min (ENNReal.ofReal a) (μ {ω | t < f ω}) := by
  rw [Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop))]
  have e : {u | t < tailQuantile μ f u} ∩ Ioo 0 a =
      {u : ℝ | ENNReal.ofReal u < min (ENNReal.ofReal a) (μ {ω | t < f ω})} ∩ Ioi 0 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo, mem_Ioi, lt_tailQuantile_iff, lt_min_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨(ENNReal.ofReal_lt_ofReal_iff (h2.trans h3)).2 h3, h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h2, h3, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h3.le).1 h1⟩
  have h2 := lintegral_indicator_lt_eq (min (ENNReal.ofReal a) (μ {ω | t < f ω}))
  have hm : MeasurableSet {u : ℝ | ENNReal.ofReal u < min (ENNReal.ofReal a) (μ {ω | t < f ω})} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rwa [lintegral_indicator_one hm, Measure.restrict_apply hm, ← e] at h2

theorem lintegral_tailQuantile_eq (f : Ω → ℝ≥0∞) (a : ℝ) :
    ∫⁻ u in Ioo 0 a, tailQuantile μ f u =
      ∫⁻ t in Ioi (0 : ℝ), min (ENNReal.ofReal a) (μ {ω | ENNReal.ofReal t < f ω}) := by
  rw [lintegral_eq_lintegral_tail (by fun_prop)]
  exact lintegral_congr fun t => volume_restrict_tailQuantile f a _

theorem lintegral_tailQuantile_mul_eq {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'}
    (f : Ω → ℝ≥0∞) (g : Ω' → ℝ≥0∞) (a : ℝ) :
    ∫⁻ u in Ioo 0 a, tailQuantile μ f u * tailQuantile μ' g u =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), min (ENNReal.ofReal a)
        (min (μ {ω | ENNReal.ofReal s < f ω}) (μ' {ω | ENNReal.ofReal t < g ω})) := by
  rw [lintegral_mul_eq_lintegral_tail (by fun_prop) (by fun_prop)]
  refine lintegral_congr fun s => lintegral_congr fun t => ?_
  have h1 := volume_restrict_tailQuantile (μ := μ) f a (ENNReal.ofReal s)
  have h2 := volume_restrict_tailQuantile (μ := μ') g a (ENNReal.ofReal t)
  -- the two sets are nested
  have hlow : ∀ {A B : Set ℝ}, IsLowerSet A → IsLowerSet B → A ⊆ B ∨ B ⊆ A := fun hA hB => hA.total hB
  have hA : IsLowerSet {u | ENNReal.ofReal s < tailQuantile μ f u} := fun x y hyx hx =>
    lt_of_lt_of_le hx (tailQuantile_antitone μ f hyx)
  have hB : IsLowerSet {u | ENNReal.ofReal t < tailQuantile μ' g u} := fun x y hyx hx =>
    lt_of_lt_of_le hx (tailQuantile_antitone μ' g hyx)
  have h3 : min (ENNReal.ofReal a) (min (μ {ω | ENNReal.ofReal s < f ω}) (μ' {ω | ENNReal.ofReal t < g ω})) =
      min ((volume.restrict (Ioo 0 a)) {u | ENNReal.ofReal s < tailQuantile μ f u})
        ((volume.restrict (Ioo 0 a)) {u | ENNReal.ofReal t < tailQuantile μ' g u}) := by
    rw [h1, h2, ← inf_inf_distrib_left]
  rw [h3]
  rcases hlow hA hB with h | h
  · rw [inter_eq_left.2 h, min_eq_left (measure_mono h)]
  · rw [inter_eq_right.2 h, min_eq_right (measure_mono h)]

/-! ### The inequality of Hardy and Littlewood -/

/-- **The inequality of Hardy and Littlewood**, for a measure `ν ≤ μ` of total mass at most `a`. -/
theorem lintegral_mul_le_tailQuantile [SFinite ν] (hν : ν ≤ μ) {a : ℝ} (ha : ν univ ≤ ENNReal.ofReal a)
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ ω, f ω * g ω ∂ν ≤ ∫⁻ u in Ioo 0 a, tailQuantile μ f u * tailQuantile μ g u := by
  rw [lintegral_mul_eq_lintegral_tail (hf.mono_measure hν) (hg.mono_measure hν), lintegral_tailQuantile_mul_eq]
  exact lintegral_mono fun s => lintegral_mono fun t => le_min ((measure_mono (subset_univ _)).trans ha)
    (le_min ((measure_mono inter_subset_left).trans (hν _)) ((measure_mono inter_subset_right).trans (hν _)))

theorem lintegral_le_tailQuantile [SFinite ν] (hν : ν ≤ μ) {a : ℝ} (ha : ν univ ≤ ENNReal.ofReal a)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) : ∫⁻ ω, f ω ∂ν ≤ ∫⁻ u in Ioo 0 a, tailQuantile μ f u := by
  rw [lintegral_eq_lintegral_tail (hf.mono_measure hν), lintegral_tailQuantile_eq]
  exact lintegral_mono fun s => le_min ((measure_mono (subset_univ _)).trans ha) (hν _)

/-- The integral over a set is at most the integral of the quantile function up to its measure. -/
theorem setLIntegral_le_tailQuantile [SFinite μ] {A : Set Ω} {a : ℝ} (ha : μ A ≤ ENNReal.ofReal a)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ ω in A, f ω ∂μ ≤ ∫⁻ u in Ioo 0 a, tailQuantile μ f u :=
  lintegral_le_tailQuantile Measure.restrict_le_self (by simpa using ha) hf

theorem setLIntegral_mul_le_tailQuantile [SFinite μ] {A : Set Ω} {a : ℝ} (ha : μ A ≤ ENNReal.ofReal a)
    {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ ω in A, f ω * g ω ∂μ ≤ ∫⁻ u in Ioo 0 a, tailQuantile μ f u * tailQuantile μ g u :=
  lintegral_mul_le_tailQuantile Measure.restrict_le_self (by simpa using ha) hf hg

/-- The integral of the quantile function up to the total mass is the integral of the function. -/
theorem lintegral_tailQuantile_of_measure_univ_le [SFinite μ] {a : ℝ} (ha : μ univ ≤ ENNReal.ofReal a)
    {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) : ∫⁻ u in Ioo 0 a, tailQuantile μ f u = ∫⁻ ω, f ω ∂μ := by
  rw [lintegral_tailQuantile_eq, lintegral_eq_lintegral_tail hf]
  exact lintegral_congr fun t => min_eq_right ((measure_mono (subset_univ _)).trans ha)

theorem lintegral_tailQuantile_le [SFinite μ] (a : ℝ) {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ u in Ioo 0 a, tailQuantile μ f u ≤ ∫⁻ ω, f ω ∂μ := by
  rw [lintegral_tailQuantile_eq, lintegral_eq_lintegral_tail hf]
  exact lintegral_mono fun t => min_le_right _ _

/-- **The inequality of Hardy and Littlewood is attained** for one function: the measure `ν` keeps the
largest values of `f`. Its density is a function of `f`. -/
theorem exists_lintegral_tailQuantile_eq [IsFiniteMeasure μ] {f : Ω → ℝ≥0∞} (hf : Measurable f) (a : ℝ) :
    ∃ h : ℝ≥0∞ → ℝ≥0∞, Measurable h ∧ (∀ x, h x ≤ 1) ∧ ∫⁻ ω, h (f ω) ∂μ ≤ ENNReal.ofReal a ∧
      ∫⁻ u in Ioo 0 a, tailQuantile μ f u = ∫⁻ ω, h (f ω) * f ω ∂μ := by
  rcases le_or_gt (μ univ) (ENNReal.ofReal a) with ha | ha
  · exact ⟨1, measurable_const, fun _ => le_rfl, by simpa using ha, by
      simpa using lintegral_tailQuantile_of_measure_univ_le ha hf.aemeasurable⟩
  set A := ENNReal.ofReal a
  set c := tailQuantile μ f a
  have hAc : μ {ω | c < f ω} ≤ A := tailQuantile_le_iff.1 le_rfl
  have hA' : A ≤ μ {ω | c ≤ f ω} := by
    rcases eq_or_ne c 0 with h0 | h0
    · simpa [h0] using ha.le
    obtain ⟨s, hs, hsl, hsc⟩ := exists_seq_strictMono_tendsto' (bot_lt_iff_ne_bot.2 h0)
    have e : {ω | c ≤ f ω} = ⋂ n, {ω | s n < f ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h n => (hsl n).2.trans_le h, fun h => le_of_tendsto' hsc fun n => (h n).le⟩
    rw [e, Antitone.measure_iInter (fun m n hmn ω hω => lt_of_le_of_lt (hs.monotone hmn) hω)
      (fun n => (measurableSet_lt measurable_const hf).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact le_iInf fun n => (lt_tailQuantile_iff.1 (hsl n).2).le
  set p := μ {ω | f ω = c}
  have hp : μ {ω | c ≤ f ω} = μ {ω | c < f ω} + p := by
    rw [← measure_union (s₂ := {ω | f ω = c}) _ (hf (measurableSet_singleton c))]
    · congr 1; ext ω; simp only [mem_ofPred_eq, mem_union, le_iff_lt_or_eq, eq_comm]
    · exact disjoint_left.2 fun ω h1 h2 => (ne_of_gt h1) h2
  have hpt : p ≠ ⊤ := measure_ne_top _ _
  set θ := (A - μ {ω | c < f ω}) / p
  have hθ : θ * p = A - μ {ω | c < f ω} := by
    rcases eq_or_ne p 0 with h0 | h0
    · rw [h0, mul_zero, eq_comm, tsub_eq_zero_iff_le]
      rwa [hp, h0, add_zero] at hA'
    · exact ENNReal.div_mul_cancel h0 hpt
  have hθ1 : θ ≤ 1 := by
    refine ENNReal.div_le_of_le_mul ?_
    rw [one_mul, tsub_le_iff_left, ← hp]; exact hA'
  let h : ℝ≥0∞ → ℝ≥0∞ := fun x => (Ioi c).indicator 1 x + ({c} : Set ℝ≥0∞).indicator (fun _ => θ) x
  have hh : Measurable h := (measurable_const.indicator measurableSet_Ioi).add
    (measurable_const.indicator (measurableSet_singleton c))
  have hv1 : ∀ x, c < x → h x = 1 := fun x hx => by simp [h, hx, hx.ne']
  have hv2 : h c = θ := by simp [h]
  have hv3 : ∀ x, x < c → h x = 0 := fun x hx => by simp [h, hx.not_gt, hx.ne]
  have hh1 : ∀ x, h x ≤ 1 := fun x => by
    rcases lt_trichotomy x c with hx | rfl | hx
    · rw [hv3 x hx]; exact zero_le
    · rw [hv2]; exact hθ1
    · rw [hv1 x hx]
  have htot : ∫⁻ ω, h (f ω) ∂μ = A := by
    have m1 : MeasurableSet {ω | c < f ω} := measurableSet_lt measurable_const hf
    have m2 : MeasurableSet {ω | f ω = c} := hf (measurableSet_singleton c)
    have e : ∀ ω, h (f ω) = {ω | c < f ω}.indicator 1 ω + {ω | f ω = c}.indicator (fun _ => θ) ω := fun ω => rfl
    simp_rw [e]
    rw [lintegral_add_left (measurable_one.indicator m1), lintegral_indicator_one m1,
      lintegral_indicator_const m2, hθ, add_tsub_cancel_of_le hAc]
  refine ⟨h, hh, hh1, htot.le, ?_⟩
  have hhm : Measurable fun ω => h (f ω) := hh.comp hf
  rw [lintegral_tailQuantile_eq]
  have e1 : ∫⁻ ω, h (f ω) * f ω ∂μ = ∫⁻ ω, f ω ∂(μ.withDensity fun ω => h (f ω)) := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hhm hf]; rfl
  have : IsFiniteMeasure (μ.withDensity fun ω => h (f ω)) :=
    isFiniteMeasure_withDensity (by rw [htot]; exact ENNReal.ofReal_ne_top)
  rw [e1, lintegral_eq_lintegral_tail hf.aemeasurable]
  refine lintegral_congr fun t => ?_
  have mt : MeasurableSet {ω | ENNReal.ofReal t < f ω} := measurableSet_lt measurable_const hf
  rw [withDensity_apply _ mt]
  rcases lt_or_ge (ENNReal.ofReal t) c with ht | ht
  · rw [min_eq_left (lt_tailQuantile_iff.1 ht).le, ← lintegral_indicator mt]
    refine htot.symm.trans ?_
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ {ω | ENNReal.ofReal t < f ω}
    · rw [indicator_of_mem hω]
    · rw [indicator_of_notMem hω]; exact hv3 _ ((not_lt.1 hω).trans_lt ht)
  · have hsub : {ω | ENNReal.ofReal t < f ω} ⊆ {ω | c < f ω} := fun ω hω => ht.trans_lt hω
    rw [min_eq_right ((measure_mono hsub).trans hAc), setLIntegral_congr_fun mt fun ω hω => hv1 _ (hsub hω)]
    simp

/-! ### Weights -/

/-- Hardy's lemma: a comparison of the integrals over all `(0, b)` extends to nonincreasing weights. -/
theorem lintegral_mul_le_of_forall_lintegral_le {F G w : ℝ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (h : ∀ b, ∫⁻ u in Ioo 0 b, F u ≤ ∫⁻ u in Ioo 0 b, G u) (hw : Antitone w) (a : ℝ) :
    ∫⁻ u in Ioo 0 a, F u * w u ≤ ∫⁻ u in Ioo 0 a, G u * w u := by
  have key : ∀ {H : ℝ → ℝ≥0∞}, Measurable H → ∫⁻ u in Ioo 0 a, H u * w u =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in {u | ENNReal.ofReal t < w u} ∩ Ioo 0 a, H u := by
    intro H hH
    have h1 : ∫⁻ u in Ioo 0 a, H u * w u = ∫⁻ u, w u ∂((volume.restrict (Ioo 0 a)).withDensity H) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hH hw.measurable]; rfl
    rw [h1, lintegral_eq_lintegral_tail hw.measurable.aemeasurable]
    refine lintegral_congr fun t => ?_
    have mt : MeasurableSet {u | ENNReal.ofReal t < w u} := measurableSet_lt measurable_const hw.measurable
    rw [withDensity_apply _ mt, Measure.restrict_restrict mt]
  rw [key hF, key hG]
  refine lintegral_mono fun t => ?_
  have hlow : IsLowerSet {u | ENNReal.ofReal t < w u} := fun x y hyx hx => lt_of_lt_of_le hx (hw hyx)
  -- the set is an interval up to one point
  obtain ⟨b, hb⟩ : ∃ b, ({u | ENNReal.ofReal t < w u} ∩ Ioo 0 a : Set ℝ) =ᵐ[volume] Ioo 0 b := by
    set S := {u | ENNReal.ofReal t < w u} ∩ Ioo 0 a
    rcases S.eq_empty_or_nonempty with h0 | h0
    · exact ⟨0, by rw [h0]; simp⟩
    have hbdd : BddAbove S := ⟨a, fun x hx => hx.2.2.le⟩
    refine ⟨sSup S, ?_⟩
    have h1 : Ioo 0 (sSup S) ⊆ S := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup h0 hx.2
      exact ⟨hlow hxy.le hy.1, hx.1, hxy.trans hy.2.2⟩
    have h2 : S ⊆ Ioc 0 (sSup S) := fun x hx => ⟨hx.2.1, le_csSup hbdd hx⟩
    have h3 : (S : Set ℝ) ≤ᵐ[volume] Ioc 0 (sSup S) := .of_forall h2
    have h4 : (Ioo 0 (sSup S) : Set ℝ) ≤ᵐ[volume] S := .of_forall h1
    exact (h3.trans Ioo_ae_eq_Ioc.symm.subset).antisymm h4
  rw [setLIntegral_congr hb, setLIntegral_congr hb]
  exact h b

variable [IsFiniteMeasure μ]

theorem lintegral_tailQuantile_le_of_forall {f : Ω → ℝ≥0∞}
    (hf : AEMeasurable f μ) {C : ℝ≥0∞} {a : ℝ} (h : ∀ ν : Measure Ω, IsFiniteMeasure ν → ν ≤ μ →
      ν univ ≤ ENNReal.ofReal a → ∫⁻ ω, f ω ∂ν ≤ C) : ∫⁻ u in Ioo 0 a, tailQuantile μ f u ≤ C := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := exists_lintegral_tailQuantile_eq (μ := μ) hf.measurable_mk a
  rw [tailQuantile_congr_ae hf.ae_eq_mk, h4]
  have hm : Measurable fun ω => φ (hf.mk f ω) := h1.comp hf.measurable_mk
  have hle : μ.withDensity (fun ω => φ (hf.mk f ω)) ≤ μ := by
    conv_rhs => rw [← withDensity_one (μ := μ)]
    exact withDensity_mono (.of_forall fun ω => h2 _)
  have h5 := h (μ.withDensity fun ω => φ (hf.mk f ω))
    (isFiniteMeasure_withDensity (h3.trans_lt ENNReal.ofReal_lt_top).ne) hle (by simpa using h3)
  rw [lintegral_congr_ae (ae_mono hle hf.ae_eq_mk), lintegral_withDensity_eq_lintegral_mul _ hm hf.measurable_mk] at h5
  exact h5

theorem lintegral_tailQuantile_mul_le {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (a : ℝ) :
    ∫⁻ u in Ioo 0 a, tailQuantile μ (fun ω => f ω * g ω) u ≤
      ∫⁻ u in Ioo 0 a, tailQuantile μ f u * tailQuantile μ g u :=
  lintegral_tailQuantile_le_of_forall (hf.mul hg) fun _ _ h1 h2 => lintegral_mul_le_tailQuantile h1 h2 hf hg

/-- The quantile function of a product, under a nonincreasing weight. -/
theorem lintegral_tailQuantile_mul_mul_le {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {w : ℝ → ℝ≥0∞} (hw : Antitone w) (a : ℝ) :
    ∫⁻ u in Ioo 0 a, tailQuantile μ (fun ω => f ω * g ω) u * w u ≤
      ∫⁻ u in Ioo 0 a, tailQuantile μ f u * tailQuantile μ g u * w u :=
  lintegral_mul_le_of_forall_lintegral_le (by fun_prop) (by fun_prop)
    (lintegral_tailQuantile_mul_le hf hg) hw a

/-- The quantile function of a sum, under a nonincreasing weight. -/
theorem lintegral_tailQuantile_add_mul_le {f g : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {w : ℝ → ℝ≥0∞} (hw : Antitone w) (a : ℝ) :
    ∫⁻ u in Ioo 0 a, tailQuantile μ (fun ω => f ω + g ω) u * w u ≤
      ∫⁻ u in Ioo 0 a, (tailQuantile μ f u + tailQuantile μ g u) * w u := by
  refine lintegral_mul_le_of_forall_lintegral_le (by fun_prop) (by fun_prop) (fun b => ?_) hw a
  refine lintegral_tailQuantile_le_of_forall (hf.add hg) fun ν _ h1 h2 => ?_
  simp only [Pi.add_apply]
  rw [lintegral_add_left' (hf.mono_measure h1), lintegral_add_left (by fun_prop)]
  exact add_le_add (lintegral_le_tailQuantile h1 h2 hf) (lintegral_le_tailQuantile h1 h2 hg)

end StrongMixing
