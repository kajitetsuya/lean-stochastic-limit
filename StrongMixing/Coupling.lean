/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Covariance
import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation

/-!
# Coupling under strong mixing

Let `X` be an integrable variable whose dependence on `T` is measured by a strong mixing coefficient `a`.
With the help of a uniform variable, one can construct a variable `Y` that is independent of `T`, has the
distribution of `X`, and is close to `X` in `L¹`: `E |X - Y| ≤ 2 ∫_{(0, 2 a)} Q_X`, where `Q_X` is the
quantile function of `|X|` (Rio 1995 for bounded variables, Peligrad 2002).

`Y` is the quantile function of `X` at the point where the conditional quantile function of `X` given `T` is
`X`. The construction here starts from the joint distribution, which makes these properties immediate, and
transfers it to the given variables with the uniform variable.

## Main definitions

* `quantileFn ν`: the quantile function of a probability measure on the line.

## Main results

* `exists_transfer`: a joint distribution with a given first marginal is realized on the same space by a
  function of the first variable and an independent uniform variable.
* `lintegral_quantileFn_sub_le`: the `L¹` distance of two quantile functions.
* `exists_coupling_of_levelMixing`: the coupling.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace StrongMixing

/-- **Transfer.** Let `U` be uniform and independent of `ξ`. A distribution `ρ` on the product whose first
marginal is the law of `ξ` is the law of `(ξ, g (ξ, U))` for some measurable `g`. -/
theorem exists_transfer {Ω S E : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S}
    [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : Ω → S} {U : Ω → I} (hξ : Measurable ξ) (hU : Measurable U)
    (hind : μ.map (fun ω => (ξ ω, U ω)) = (μ.map ξ).prod volume) {ρ : Measure (S × E)}
    [IsProbabilityMeasure ρ] (hρ : ρ.fst = μ.map ξ) :
    ∃ g : S × I → E, Measurable g ∧ μ.map (fun ω => (ξ ω, g (ξ ω, U ω))) = ρ := by
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval ρ.condKernel
  refine ⟨Function.uncurry f, hf, ?_⟩
  have hF : Measurable fun p : S × I => (p.1, Function.uncurry f p) := measurable_fst.prodMk hf
  have h1 : μ.map (fun ω => (ξ ω, Function.uncurry f (ξ ω, U ω))) =
      ((μ.map ξ).prod volume).map fun p => (p.1, Function.uncurry f p) := by
    rw [← hind, Measure.map_map hF (hξ.prodMk hU)]; rfl
  rw [h1, ← hρ]
  conv_rhs => rw [← ρ.disintegrate ρ.condKernel]
  ext A hA
  rw [Measure.map_apply hF hA, Measure.prod_apply (hF hA), Measure.compProd_apply hA]
  refine lintegral_congr fun s => ?_
  rw [← hfκ, Measure.map_apply (show Measurable (f s) from hf.comp measurable_prodMk_left)
    (measurable_prodMk_left hA)]
  rfl

/-! ### Quantile functions -/

/-- The quantile function of a probability measure on the line, set to zero outside `(0, 1)`. -/
noncomputable def quantileFn (ν : Measure ℝ) (v : ℝ) : ℝ :=
  open scoped Classical in if v ∈ Ioo (0 : ℝ) 1 then sInf {t | v ≤ cdf ν t} else 0

theorem quantileFn_le_iff (ν : Measure ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) {t : ℝ} :
    quantileFn ν v ≤ t ↔ v ≤ cdf ν t := by
  rw [quantileFn, ite_eq_left hv]
  set A := {t | v ≤ cdf ν t} with hA
  have hne : A.Nonempty := ((tendsto_cdf_atTop ν).eventually_const_le hv.2).exists
  have hbdd : BddBelow A := by
    obtain ⟨s, hs⟩ := ((tendsto_cdf_atBot ν).eventually_lt_const hv.1).exists
    refine ⟨s, fun t ht => ?_⟩
    by_contra h
    exact absurd (ht.trans ((monotone_cdf ν) (not_le.1 h).le)) (not_le.2 hs)
  have hmem : v ≤ cdf ν (sInf A) := by
    have h1 : Tendsto (cdf ν) (𝓝[>] (sInf A)) (𝓝 (cdf ν (sInf A))) :=
      ((cdf ν).right_continuous (sInf A)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne ht
    exact le_trans hs ((monotone_cdf ν) hst.le)
  exact ⟨fun h => hmem.trans ((monotone_cdf ν) h), fun h => csInf_le hbdd h⟩

theorem measurable_quantileFn_kernel {S : Type*} {mS : MeasurableSpace S} (κ : Kernel S ℝ) [IsMarkovKernel κ] :
    Measurable fun p : S × ℝ => quantileFn (κ p.1) p.2 := by
  refine measurable_of_Iic fun t => ?_
  have hD : MeasurableSet {p : S × ℝ | p.2 ∈ Ioo (0 : ℝ) 1} := measurable_snd measurableSet_Ioo
  have hF : Measurable fun s => cdf (κ s) t := by
    simp_rw [cdf_eq_real]
    exact (κ.measurable_coe measurableSet_Iic).ennreal_toReal
  have e : (fun p : S × ℝ => quantileFn (κ p.1) p.2) ⁻¹' Iic t =
      ({p | p.2 ∈ Ioo (0 : ℝ) 1} ∩ {p | p.2 ≤ cdf (κ p.1) t}) ∪ ({p | p.2 ∈ Ioo (0 : ℝ) 1}ᶜ ∩ {_p | 0 ≤ t}) := by
    ext p
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
    by_cases hp : p.2 ∈ Ioo (0 : ℝ) 1
    · simp only [hp, true_and, not_true, false_and, or_false]; exact quantileFn_le_iff _ hp
    · simp only [hp, false_and, not_false_eq_true, true_and, false_or]
      rw [quantileFn, ite_eq_right hp]
  rw [e]
  exact (hD.inter (measurableSet_le measurable_snd (hF.comp measurable_fst))).union
    (hD.compl.inter (MeasurableSet.const _))

theorem measurable_quantileFn (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measurable (quantileFn ν) :=
  (measurable_quantileFn_kernel (Kernel.const Unit ν)).comp (measurable_prodMk_left (x := ()))

/-- The quantile function has the distribution `ν` under the uniform distribution. -/
theorem map_quantileFn (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (quantileFn ν) = ν := by
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (measurable_quantileFn ν) measurableSet_Iic,
    Measure.restrict_apply (measurable_quantileFn ν measurableSet_Iic), ← ofReal_cdf]
  have e : quantileFn ν ⁻¹' Iic t ∩ Ioo 0 1 = Ioo 0 1 ∩ Iic (cdf ν t) := by
    ext v
    simp only [mem_inter_iff, mem_preimage, mem_Iic]
    exact ⟨fun h => ⟨h.2, (quantileFn_le_iff ν h.2).1 h.1⟩, fun h => ⟨(quantileFn_le_iff ν h.1).2 h.2, h.1⟩⟩
  rw [e]
  refine le_antisymm ?_ ?_
  · have h : Ioo 0 1 ∩ Iic (cdf ν t) ⊆ Ioc 0 (cdf ν t) := fun v hv => ⟨hv.1.1, hv.2⟩
    refine (measure_mono h).trans (le_of_eq ?_)
    rw [Real.volume_Ioc, sub_zero]
  · have h : Ioo 0 (cdf ν t) ⊆ Ioo 0 1 ∩ Iic (cdf ν t) := fun v hv =>
      ⟨⟨hv.1, hv.2.trans_le (cdf_le_one ν t)⟩, hv.2.le⟩
    refine le_trans (le_of_eq ?_) (measure_mono h)
    rw [Real.volume_Ioo, sub_zero]

/-- **The `L¹` distance of two quantile functions** is at most the one of the distribution functions. -/
theorem lintegral_quantileFn_sub_le (ν ν' : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] :
    ∫⁻ v in Ioo (0 : ℝ) 1, ‖quantileFn ν v - quantileFn ν' v‖ₑ ≤
      ∫⁻ t, ENNReal.ofReal |cdf ν t - cdf ν' t| := by
  have hQ := measurable_quantileFn ν
  have hQ' := measurable_quantileFn ν'
  set D : Set (ℝ × ℝ) := {p | (quantileFn ν p.1 ≤ p.2 ∧ p.2 < quantileFn ν' p.1) ∨
    (quantileFn ν' p.1 ≤ p.2 ∧ p.2 < quantileFn ν p.1)} with hD
  have hDm : MeasurableSet D :=
    ((measurableSet_le (hQ.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hQ'.comp measurable_fst))).union
    ((measurableSet_le (hQ'.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hQ.comp measurable_fst)))
  have h1 : ∀ v, ‖quantileFn ν v - quantileFn ν' v‖ₑ ≤ ∫⁻ t, D.indicator 1 (v, t) := fun v => by
    have h2 : ∫⁻ t, D.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v, t) = volume {t | (v, t) ∈ D} :=
      lintegral_indicator_one (measurable_prodMk_left hDm)
    rw [h2, ← ofReal_norm, Real.norm_eq_abs]
    rcases le_total (quantileFn ν v) (quantileFn ν' v) with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), ← Real.volume_Ico]
      exact measure_mono fun t ht => .inl ⟨ht.1, ht.2⟩
    · rw [abs_of_nonneg (sub_nonneg.2 h), ← Real.volume_Ico]
      exact measure_mono fun t ht => .inr ⟨ht.1, ht.2⟩
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_lintegral_swap (f := fun v t => D.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v, t))
    (measurable_one.indicator hDm).aemeasurable]
  refine lintegral_mono fun t => ?_
  have h2 : ∫⁻ v in Ioo (0 : ℝ) 1, D.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v, t) =
      volume.restrict (Ioo (0 : ℝ) 1) {v | (v, t) ∈ D} :=
    lintegral_indicator_one (measurable_prodMk_right hDm)
  rw [h2, Measure.restrict_apply (show MeasurableSet {v | (v, t) ∈ D} from measurable_prodMk_right hDm)]
  have h3 : {v | (v, t) ∈ D} ∩ Ioo 0 1 ⊆ Ioc (min (cdf ν t) (cdf ν' t)) (max (cdf ν t) (cdf ν' t)) := by
    rintro v ⟨h4, hv⟩
    simp only [hD, mem_ofPred_eq, ← not_le (b := t), quantileFn_le_iff _ hv] at h4
    rcases h4 with h4 | h4
    · exact ⟨min_lt_of_right_lt (not_le.1 h4.2), le_max_of_le_left h4.1⟩
    · exact ⟨min_lt_of_left_lt (not_le.1 h4.2), le_max_of_le_right h4.1⟩
  refine (measure_mono h3).trans (le_of_eq ?_)
  rw [Real.volume_Ioc, max_sub_min_eq_abs, abs_sub_comm]

/-! ### The coupling -/

section Coupling

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} {mS : MeasurableSpace S} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : Ω → S} {X : Ω → ℝ} {a : ℝ}

/-- The conditional distribution function is on average as close to the unconditional one as mixing gives,
and the bounds by the tails hold without mixing. -/
theorem lintegral_cdf_condDistrib_sub_le (hT : Measurable T) (hX : Measurable X)
    (h : LevelMixingLE μ (mS.comap T) X a) (t : ℝ) :
    ∫⁻ s, ENNReal.ofReal |cdf (condDistrib X T μ s) t - cdf (μ.map X) t| ∂(μ.map T) ≤
      2 * min (ENNReal.ofReal a) (min (μ {ω | X ω ≤ t}) (μ {ω | t < X ω})) := by
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  set F : S → ℝ := fun s => cdf (condDistrib X T μ s) t with hF
  set c := cdf (μ.map X) t with hc
  have hFm : Measurable F := by
    simp_rw [hF, cdf_eq_real]
    exact ((condDistrib X T μ).measurable_coe measurableSet_Iic).ennreal_toReal
  have hF0 : ∀ s, 0 ≤ F s := fun s => cdf_nonneg _ _
  have hF1 : ∀ s, F s ≤ 1 := fun s => cdf_le_one _ _
  have hFi : Integrable F (μ.map T) := Integrable.of_bound hFm.aestronglyMeasurable 1
    (Eventually.of_forall fun s => by rw [Real.norm_eq_abs, abs_of_nonneg (hF0 s)]; exact hF1 s)
  have hc' : c = μ.real {ω | X ω ≤ t} := by
    rw [hc, cdf_eq_real, map_measureReal_apply hX measurableSet_Iic]; rfl
  have hset : ∀ B, MeasurableSet B → ∫ s in B, F s ∂(μ.map T) = μ.real (T ⁻¹' B ∩ {ω | X ω ≤ t}) := fun B hB => by
    have h1 : ∫⁻ s in B, condDistrib X T μ s (Iic t) ∂(μ.map T) = μ (T ⁻¹' B ∩ {ω | X ω ≤ t}) := by
      rw [← Measure.compProd_apply_prod hB measurableSet_Iic, compProd_map_condDistrib hT.aemeasurable hX.aemeasurable,
        Measure.map_apply (hT.prodMk hX) (hB.prod measurableSet_Iic)]
      rfl
    have h2 : ∀ s, F s = (condDistrib X T μ s (Iic t)).toReal := fun s => by rw [hF]; exact cdf_eq_real _ _
    simp_rw [h2]
    rw [integral_toReal ((condDistrib X T μ).measurable_coe measurableSet_Iic).aemeasurable
      (Eventually.of_forall fun s => measure_lt_top _ _), h1]
    rfl
  have hset' : ∀ B, MeasurableSet B → ∫ s in B, (F s - c) ∂(μ.map T) =
      μ.real (T ⁻¹' B ∩ {ω | X ω ≤ t}) - μ.real (T ⁻¹' B) * μ.real {ω | X ω ≤ t} := fun B hB => by
    rw [integral_sub hFi.integrableOn (integrable_const c), hset B hB, setIntegral_const, smul_eq_mul, hc',
      map_measureReal_apply hT hB]
  set B : Set S := {s | c ≤ F s} with hB
  have hBm : MeasurableSet B := measurableSet_le measurable_const hFm
  have hi : Integrable (fun s => F s - c) (μ.map T) := hFi.sub (integrable_const c)
  have hzero : ∫ s in B, (F s - c) ∂(μ.map T) + ∫ s in Bᶜ, (F s - c) ∂(μ.map T) = 0 := by
    rw [integral_add_compl hBm hi, ← setIntegral_univ, hset' _ MeasurableSet.univ]
    simp
  have habs : ∫ s, |F s - c| ∂(μ.map T) = 2 * ∫ s in B, (F s - c) ∂(μ.map T) := by
    rw [← integral_add_compl hBm hi.abs]
    have h1 : ∫ s in B, |F s - c| ∂(μ.map T) = ∫ s in B, (F s - c) ∂(μ.map T) :=
      setIntegral_congr_fun hBm fun s hs => abs_of_nonneg (sub_nonneg.2 hs)
    have h2 : ∫ s in Bᶜ, |F s - c| ∂(μ.map T) = -∫ s in Bᶜ, (F s - c) ∂(μ.map T) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun hBm.compl fun s hs => abs_of_nonpos (sub_nonpos.2 (not_le.1 hs).le)
    rw [h1, h2]; linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi.abs (Eventually.of_forall fun _ => abs_nonneg _), habs,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, hset' B hBm]
  gcongr
  set A := T ⁻¹' B with hA
  have hAm : MeasurableSet A := hT hBm
  have hXm : MeasurableSet {ω | X ω ≤ t} := measurableSet_le hX measurable_const
  have hcompl : {ω | X ω ≤ t}ᶜ = {ω | t < X ω} := by ext; simp
  have hr : μ.real {ω | t < X ω} = 1 - μ.real {ω | X ω ≤ t} := by
    rw [← hcompl, probReal_compl_eq_one_sub hXm]
  have hsplit : μ.real (A ∩ {ω | X ω ≤ t}) + μ.real (A ∩ {ω | t < X ω}) = μ.real A := by
    rw [← hcompl, ← Set.sdiff_eq]; exact measureReal_inter_add_sdiff hXm
  have hA1 : μ.real A ≤ 1 := measureReal_le_one
  have h01 : 0 ≤ μ.real {ω | X ω ≤ t} := measureReal_nonneg
  have h02 : 0 ≤ μ.real {ω | t < X ω} := measureReal_nonneg
  refine le_min ?_ (le_min ?_ ?_)
  · have h1 := h A ⟨B, hBm, rfl⟩ t
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hr] at h1
    have h2 := (abs_le.1 h1).1
    nlinarith
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have : μ.real (A ∩ {ω | X ω ≤ t}) ≤ μ.real {ω | X ω ≤ t} := measureReal_mono inter_subset_right
    have h3 : 0 ≤ μ.real A * μ.real {ω | X ω ≤ t} := by positivity
    linarith
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 0 ≤ μ.real (A ∩ {ω | t < X ω}) := measureReal_nonneg
    have h4 : μ.real A * μ.real {ω | t < X ω} ≤ μ.real {ω | t < X ω} := mul_le_of_le_one_left h02 hA1
    rw [hr] at h4 ⊢
    linarith

omit [IsProbabilityMeasure μ] in
theorem lintegral_min_tail_le (hX : Measurable X) (ha : 0 ≤ a) :
    ∫⁻ t, min (ENNReal.ofReal a) (min (μ {ω | X ω ≤ t}) (μ {ω | t < X ω})) ≤
      ∫⁻ u in Ioo 0 (2 * a), normQuantile μ X u := by
  set f : ℝ → ℝ≥0∞ := fun t => min (ENNReal.ofReal a) (min (μ {ω | X ω ≤ t}) (μ {ω | t < X ω})) with hf
  have hm1 : Monotone fun t => μ {ω | X ω ≤ t} := fun s t hst => measure_mono fun ω h => le_trans h hst
  have hm2 : Antitone fun t => μ {ω | t < X ω} := fun s t hst => measure_mono fun ω h => lt_of_le_of_lt hst h
  have hfm : Measurable f := measurable_const.min (hm1.measurable.min hm2.measurable)
  have hneg : ∫⁻ t in Iio (0 : ℝ), f t = ∫⁻ t in Ioi (0 : ℝ), f (-t) := by
    have h1 := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
      (measurableSet_Iio (a := (0 : ℝ))) hfm
    rw [← h1]
    congr 2
    ext t; simp
  have hsplit : ∫⁻ t, f t = ∫⁻ t in Ioi (0 : ℝ), (f t + f (-t)) := by
    rw [lintegral_add_left hfm, ← hneg, ← lintegral_add_compl f (measurableSet_Ioi (a := (0 : ℝ))), compl_Ioi,
      setLIntegral_congr Iio_ae_eq_Iic.symm]
  rw [hsplit, normQuantile, lintegral_tailQuantile_eq]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae (meas_le_ae_eq_meas_lt μ volume fun ω => |X ω|),
    self_mem_ae_restrict measurableSet_Ioi] with t ht ht0
  have e : {ω | ENNReal.ofReal t < ‖X ω‖ₑ} = {ω | t < |X ω|} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (le_of_lt ht0)]
  rw [e, two_mul, ENNReal.ofReal_add ha ha]
  refine le_min (add_le_add (min_le_left _ _) (min_le_left _ _)) ?_
  have ht' : μ {ω | t ≤ |X ω|} = μ {ω | t < |X ω|} := ht
  rw [← ht']
  have hdisj : Disjoint {ω | t < X ω} {ω | X ω ≤ -t} := Set.disjoint_left.2 fun ω h1 h2 => by
    have h1' : t < X ω := h1
    have h2' : X ω ≤ -t := h2
    have : 0 < t := ht0
    linarith
  calc f t + f (-t) ≤ μ {ω | t < X ω} + μ {ω | X ω ≤ -t} :=
        add_le_add ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_left _ _))
    _ = μ ({ω | t < X ω} ∪ {ω | X ω ≤ -t}) :=
        (measure_union hdisj (measurableSet_le hX measurable_const)).symm
    _ ≤ μ {ω | t ≤ |X ω|} := measure_mono fun ω hω => by
        rcases hω with hω | hω
        · have h1 : t < X ω := hω
          exact h1.le.trans (le_abs_self _)
        · have h1 : X ω ≤ -t := hω
          exact (le_neg_of_le_neg h1).trans (neg_le_abs _)

/-- **Coupling under strong mixing**: with a uniform variable `U` independent of `(T, X)`, there is a
function `Y` of `(T, X, U)` that is independent of `T`, has the distribution of `X`, and satisfies
`E |X - Y| ≤ 2 ∫_{(0, 2 a)} Q_X`. The integral may be infinite if `X` is not integrable. -/
theorem exists_coupling_of_levelMixing {U : Ω → I} (hT : Measurable T) (hX : Measurable X) (hU : Measurable U)
    (hUd : μ.map U = volume) (hind : IndepFun (fun ω => (T ω, X ω)) U μ)
    (h : LevelMixingLE μ (mS.comap T) X a) :
    ∃ g : (S × ℝ) × I → ℝ, Measurable g ∧
      μ.map (fun ω => (T ω, g ((T ω, X ω), U ω))) = (μ.map T).prod (μ.map X) ∧
      ∫⁻ ω, ‖X ω - g ((T ω, X ω), U ω)‖ₑ ∂μ ≤ 2 * ∫⁻ u in Ioo 0 (2 * a), normQuantile μ X u := by
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μ.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  set κ := condDistrib X T μ with hκ
  set ν := μ.map X with hν
  set P := (μ.map T).prod (volume.restrict (Ioo (0 : ℝ) 1)) with hP
  have hq := measurable_quantileFn_kernel κ
  have hq' := measurable_quantileFn ν
  have hΦ1 : Measurable fun p : S × ℝ => (p.1, quantileFn (κ p.1) p.2) := measurable_fst.prodMk hq
  have hΦ2 : Measurable fun p : S × ℝ => quantileFn ν p.2 := hq'.comp measurable_snd
  have hΦ := hΦ1.prodMk hΦ2
  set ρ := P.map (fun p : S × ℝ => ((p.1, quantileFn (κ p.1) p.2), quantileFn ν p.2)) with hρ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hfst : ρ.fst = μ.map fun ω => (T ω, X ω) := by
    have h0 : ρ.fst = P.map fun p : S × ℝ => (p.1, quantileFn (κ p.1) p.2) := by
      rw [hρ, Measure.fst, Measure.map_map measurable_fst hΦ]; rfl
    rw [h0, ← compProd_map_condDistrib hT.aemeasurable hX.aemeasurable]
    ext A hA
    rw [Measure.map_apply hΦ1 hA, hP, Measure.prod_apply (hΦ1 hA), Measure.compProd_apply hA]
    refine lintegral_congr fun s => ?_
    conv_rhs => rw [← hκ, ← map_quantileFn (κ s), Measure.map_apply (measurable_quantileFn _)
      (measurable_prodMk_left hA)]
    rfl
  obtain ⟨g, hg, hgρ⟩ := exists_transfer (hT.prodMk hX) hU
    (by rw [(indepFun_iff_map_prod_eq_prod_map_map (hT.prodMk hX).aemeasurable hU.aemeasurable).1 hind, hUd])
    hfst
  have hg' : Measurable fun ω => g ((T ω, X ω), U ω) := hg.comp ((hT.prodMk hX).prodMk hU)
  refine ⟨g, hg, ?_, ?_⟩
  · have hm : Measurable fun r : (S × ℝ) × ℝ => (r.1.1, r.2) := by fun_prop
    have h1 : μ.map (fun ω => (T ω, g ((T ω, X ω), U ω))) = ρ.map fun r => (r.1.1, r.2) := by
      rw [← hgρ, Measure.map_map hm ((hT.prodMk hX).prodMk hg')]; rfl
    rw [h1, hρ, Measure.map_map hm hΦ, hP]
    have h2 := Measure.map_prod_map (μ.map T) (volume.restrict (Ioo (0 : ℝ) 1)) measurable_id hq'
    rw [Measure.map_id, map_quantileFn] at h2
    rw [h2]; rfl
  · have hm : Measurable fun r : (S × ℝ) × ℝ => ‖r.1.2 - r.2‖ₑ := by fun_prop
    have h1 : ∫⁻ ω, ‖X ω - g ((T ω, X ω), U ω)‖ₑ ∂μ = ∫⁻ r, ‖r.1.2 - r.2‖ₑ ∂ρ := by
      rw [← hgρ, lintegral_map hm ((hT.prodMk hX).prodMk hg')]
    have hk : ∀ t, Measurable fun s => cdf (κ s) t := fun t => by
      simp_rw [cdf_eq_real]
      exact (κ.measurable_coe measurableSet_Iic).ennreal_toReal
    have hjoint : Measurable fun p : S × ℝ => ENNReal.ofReal |cdf (κ p.1) p.2 - cdf ν p.2| := by
      have : Measurable fun p : S × ℝ => cdf (κ p.1) p.2 := by
        have h3 : MeasurableSet {q : (S × ℝ) × ℝ | q.2 ≤ q.1.2} :=
          measurableSet_le measurable_snd (measurable_snd.comp measurable_fst)
        have h2 := (Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) h3).ennreal_toReal
        simp_rw [cdf_eq_real]
        exact h2
      have h4 : Measurable fun p : S × ℝ => cdf (κ p.1) p.2 - cdf ν p.2 :=
        this.sub ((monotone_cdf ν).measurable.comp measurable_snd)
      exact (continuous_abs.measurable.comp h4).ennreal_ofReal
    have hXm : ∀ t, MeasurableSet {ω | t < ‖X ω‖ₑ} := fun t => measurableSet_lt measurable_const hX.eNorm
    calc ∫⁻ ω, ‖X ω - g ((T ω, X ω), U ω)‖ₑ ∂μ
        = ∫⁻ s, (∫⁻ v in Ioo (0 : ℝ) 1, ‖quantileFn (κ s) v - quantileFn ν v‖ₑ) ∂(μ.map T) := by
          rw [h1, hρ, lintegral_map hm hΦ, hP]
          exact lintegral_prod _ (hm.comp hΦ).aemeasurable
      _ ≤ ∫⁻ s, (∫⁻ t, ENNReal.ofReal |cdf (κ s) t - cdf ν t|) ∂(μ.map T) :=
          lintegral_mono fun s => lintegral_quantileFn_sub_le _ _
      _ = ∫⁻ t, (∫⁻ s, ENNReal.ofReal |cdf (κ s) t - cdf ν t| ∂(μ.map T)) :=
          lintegral_lintegral_swap hjoint.aemeasurable
      _ ≤ ∫⁻ t, 2 * min (ENNReal.ofReal a) (min (μ {ω | X ω ≤ t}) (μ {ω | t < X ω})) :=
          lintegral_mono fun t => lintegral_cdf_condDistrib_sub_le hT hX h t
      _ = 2 * ∫⁻ t, min (ENNReal.ofReal a) (min (μ {ω | X ω ≤ t}) (μ {ω | t < X ω})) :=
          lintegral_const_mul' _ _ (by simp)
      _ ≤ 2 * ∫⁻ u in Ioo 0 (2 * a), normQuantile μ X u := by
          exact mul_le_mul' le_rfl (lintegral_min_tail_le hX h.nonneg)

omit [IsProbabilityMeasure μ] in
/-- For a variable bounded by `M`, the coupling is within `4 a M` in `L¹`. -/
theorem lintegral_normQuantile_le_of_bounded {M : ℝ} (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    ∫⁻ u in Ioo 0 (2 * a), normQuantile μ X u ≤ ENNReal.ofReal (2 * a) * ENNReal.ofReal M := by
  have h1 : ∀ u, normQuantile μ X u ≤ ENNReal.ofReal M := fun u =>
    tailQuantile_le_of_ae_le (hM.mono fun ω h => by
      rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal h) u
  refine (lintegral_mono h1).trans (le_of_eq ?_)
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]

end Coupling

end StrongMixing
