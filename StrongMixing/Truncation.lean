/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Conditions
import StrongMixing.WeakMaximal
import Mathlib.Probability.Moments.Variance

/-!
# Maximal inequalities under mixing, for variables without second moments

Let `q` dominate the quantile functions of the variables, and let `mixingLength a u` be one plus the number
of lags `k` with `u < 2 a k`. The product `mixingLength a u * q u` plays the role that the quantile function
has for independent variables (Rio 2017, Section 3.3). Truncating where it crosses the level `x` bounds the
probability that the maximum of the centered partial sums exceeds a multiple of `x`.

The mixing condition is on the past and a single later variable, `LevelMixingLE μ (𝒢 j) (X (j + i)) (a i)`.

## Main results

* `lintegral_mul_lintegral_le`: the integral of a product of two nonincreasing functions.
* `sq_mul_measure_le_runningMaxSum_le`: the maximal inequality.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace StrongMixing

/-- **Chebyshev's association inequality** for nonincreasing functions on a probability space. -/
theorem lintegral_mul_lintegral_le {ν : Measure ℝ} [IsProbabilityMeasure ν] {f g : ℝ → ℝ≥0∞}
    (hf : Antitone f) (hg : Antitone g) : (∫⁻ u, f u ∂ν) * ∫⁻ u, g u ∂ν ≤ ∫⁻ u, f u * g u ∂ν := by
  have hfm := hf.measurable
  have hgm := hg.measurable
  have h0 : ∀ {u v : ℝ}, v ≤ u → f u * g v + f v * g u ≤ f u * g u + f v * g v := fun {u v} h => by
    obtain ⟨c, hc⟩ := exists_add_of_le (hf h)
    obtain ⟨d, hd⟩ := exists_add_of_le (hg h)
    rw [hc, hd]
    calc _ ≤ f u * (g u + d) + (f u + c) * g u + c * d := le_self_add
      _ = _ := by ring
  have h1 : ∀ u v, f u * g v + f v * g u ≤ f u * g u + f v * g v := fun u v => by
    rcases le_total u v with h | h
    · simpa only [add_comm] using h0 h
    · exact h0 h
  have h2 : ∫⁻ u, ∫⁻ v, (f u * g v + f v * g u) ∂ν ∂ν ≤ ∫⁻ u, ∫⁻ v, (f u * g u + f v * g v) ∂ν ∂ν :=
    lintegral_mono fun u => lintegral_mono fun v => h1 u v
  have h3 : ∀ u, ∫⁻ v, (f u * g v + f v * g u) ∂ν = f u * ∫⁻ v, g v ∂ν + (∫⁻ v, f v ∂ν) * g u := fun u => by
    rw [lintegral_add_left (hgm.const_mul _), lintegral_const_mul _ hgm, lintegral_mul_const _ hfm]
  have h4 : ∀ u, ∫⁻ v, (f u * g u + f v * g v) ∂ν = f u * g u + ∫⁻ v, f v * g v ∂ν := fun u => by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  simp_rw [h3, h4] at h2
  rw [lintegral_add_left (hfm.mul_const _), lintegral_mul_const _ hfm, lintegral_const_mul _ hgm,
    lintegral_add_left (f := fun u => f u * g u) (hfm.mul hgm), lintegral_const, measure_univ, mul_one, ← two_mul, ← two_mul] at h2
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

/-- One plus the number of lags at which the mixing coefficient, doubled, exceeds `u`. It takes the place
of the function `α⁻¹` of Rio (2017). -/
noncomputable def mixingLength (a : ℕ → ℝ) (u : ℝ) : ℝ≥0∞ := 1 + ∑' k, (Iio (2 * a k)).indicator 1 u

theorem lowerSemicontinuous_indicator_Iio (b : ℝ) :
    LowerSemicontinuous ((Iio b).indicator (1 : ℝ → ℝ≥0∞)) :=
  isOpen_Iio.lowerSemicontinuous_indicator zero_le

theorem lowerSemicontinuous_mixingLength (a : ℕ → ℝ) : LowerSemicontinuous (mixingLength a) :=
  lowerSemicontinuous_const.add (lowerSemicontinuous_tsum fun _ => lowerSemicontinuous_indicator_Iio _)

theorem antitone_indicator_Iio (b : ℝ) : Antitone ((Iio b).indicator (1 : ℝ → ℝ≥0∞)) := fun u v h => by
  by_cases hv : v ∈ Iio b
  · rw [indicator_of_mem hv, indicator_of_mem (lt_of_le_of_lt h hv)]; simp
  · rw [indicator_of_notMem hv]; exact zero_le

theorem antitone_mixingLength (a : ℕ → ℝ) : Antitone (mixingLength a) := fun _ _ h =>
  add_le_add le_rfl (tsum_le_tsum fun _ => antitone_indicator_Iio _ h)

theorem one_le_mixingLength (a : ℕ → ℝ) (u : ℝ) : 1 ≤ mixingLength a u := le_self_add

/-- A bound for the quantile functions of a sequence of variables. -/
structure IsQuantileBound (q : ℝ → ℝ≥0∞) : Prop where
  antitone : Antitone q
  lowerSemicontinuous : LowerSemicontinuous q
  eq_zero : ∀ u, 1 ≤ u → q u = 0

theorem isQuantileBound_tailQuantile {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ≥0∞) : IsQuantileBound (tailQuantile μ f) := by
  refine ⟨tailQuantile_antitone μ f, lowerSemicontinuous_iff_isOpen_preimage.2 fun t => ?_, fun u hu => ?_⟩
  · have : tailQuantile μ f ⁻¹' Ioi t = {u | ENNReal.ofReal u < μ {ω | t < f ω}} := by
      ext u; exact lt_tailQuantile_iff
    rw [this]
    exact isOpen_lt ENNReal.continuous_ofReal continuous_const
  · rw [← nonpos_iff_eq_zero, tailQuantile_le_iff]
    exact prob_le_one.trans (by simpa using ENNReal.ofReal_le_ofReal hu)

/-- The supremum of tail bounds is a tail bound. -/
theorem isQuantileBound_iSup {ι : Sort*} {q : ι → ℝ → ℝ≥0∞} (hq : ∀ i, IsQuantileBound (q i)) :
    IsQuantileBound fun u => ⨆ i, q i u :=
  ⟨fun _ _ h => iSup_mono fun i => (hq i).antitone h, lowerSemicontinuous_iSup fun i => (hq i).lowerSemicontinuous,
    fun u hu => by simp [(hq _).eq_zero u hu]⟩

theorem IsQuantileBound.min_const {q : ℝ → ℝ≥0∞} (hq : IsQuantileBound q) (c : ℝ≥0∞) :
    IsQuantileBound fun u => min (q u) c :=
  ⟨fun _ _ h => min_le_min (hq.antitone h) le_rfl, hq.lowerSemicontinuous.inf lowerSemicontinuous_const,
    fun u hu => by simp [hq.eq_zero u hu]⟩

/-- **The level at which the variables are truncated.** -/
theorem IsQuantileBound.exists_level {q : ℝ → ℝ≥0∞} (hq : IsQuantileBound q) {a : ℕ → ℝ} (ha : Antitone a) {x : ℝ} :
    ∃ (v : ℝ) (p : ℕ), 0 ≤ v ∧ v ≤ 1 ∧ 1 ≤ p ∧ (p : ℝ≥0∞) ≤ mixingLength a v ∧ p * q v ≤ ENNReal.ofReal x ∧
      (q v = 0 ∨ 2 * a p ≤ v) ∧
        ∀ u, 0 < u → (u < v ↔ ENNReal.ofReal x < mixingLength a u * q u) := by
  set B : Set ℝ := {u | 0 < u ∧ ENNReal.ofReal x < mixingLength a u * q u} with hB
  have hB1 : ∀ u ∈ B, u < 1 := fun u hu => by
    by_contra h
    have := hu.2
    rw [hq.eq_zero u (not_lt.1 h), mul_zero] at this
    exact not_lt_zero this
  have hBb : BddAbove (insert 0 B) := ⟨1, fun u hu => by
    rcases hu with rfl | hu
    · exact zero_le_one
    · exact (hB1 u hu).le⟩
  set v := sSup (insert 0 B) with hv
  have hv0 : 0 ≤ v := le_csSup hBb (mem_insert _ _)
  have hv1 : v ≤ 1 := csSup_le (insert_nonempty _ _) fun u hu => by
    rcases hu with rfl | hu
    · exact zero_le_one
    · exact (hB1 u hu).le
  have hanti : ∀ {u w : ℝ}, u ≤ w → mixingLength a w * q w ≤ mixingLength a u * q u := fun h =>
    mul_le_mul' (antitone_mixingLength a h) (hq.antitone h)
  -- the product is at most `x` at the level itself, by lower semicontinuity
  have hvx : mixingLength a v * q v ≤ ENNReal.ofReal x := by
    refine ENNReal.mul_le_of_forall_lt fun b hb c hc => ?_
    have h1 := (lowerSemicontinuous_mixingLength a v b hb).and (hq.lowerSemicontinuous v c hc)
    obtain ⟨u, ⟨h2, h3⟩, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi v ∈ 𝓝[>] v)).exists
    by_contra h
    have h5 : u ∈ B := ⟨hv0.trans_lt h4, (not_le.1 h).trans_le (mul_le_mul' h2.le h3.le)⟩
    exact absurd (le_csSup hBb (mem_insert_of_mem _ h5)) (not_le.2 h4)
  have hiff : ∀ u, 0 < u → (u < v ↔ ENNReal.ofReal x < mixingLength a u * q u) := fun u hu => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨w, hw, huw⟩ := exists_lt_of_lt_csSup (insert_nonempty _ _) h
      rcases hw with rfl | hw
      · exact absurd hu (not_lt.2 huw.le)
      · exact hw.2.trans_le (hanti huw.le)
    · by_contra h1
      exact absurd (h.trans_le ((hanti (not_lt.1 h1)).trans hvx)) (lt_irrefl _)
  rcases eq_or_ne (q v) 0 with h0 | h0
  · exact ⟨v, 1, hv0, hv1, le_rfl, by simpa using one_le_mixingLength a v, by simp [h0], .inl h0, hiff⟩
  -- the number of lags at the level is finite
  have hfin : mixingLength a v ≠ ∞ := fun h => by
    rw [h, ENNReal.top_mul h0] at hvx
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hvx)
  obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ≥0∞) ≤ mixingLength a v ∧ mixingLength a v < p + 1 := by
    have h1 : (1 : ℝ) ≤ (mixingLength a v).toReal := by
      simpa using ENNReal.toReal_mono hfin (one_le_mixingLength a v)
    refine ⟨⌊(mixingLength a v).toReal⌋₊, Nat.le_floor (by simpa using h1), ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (by simpa using Nat.floor_le (zero_le_one.trans h1))
    · conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (Nat.lt_floor_add_one _)
  refine ⟨v, p, hv0, hv1, hp1, hp2, (mul_le_mul' hp2 le_rfl).trans hvx, .inr ?_, hiff⟩
  by_contra h
  have h1 : (p : ℝ≥0∞) + 1 ≤ mixingLength a v := by
    have h2 : ∑ k ∈ Finset.range p, (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) v = p := by
      rw [Finset.sum_congr rfl fun k hk => indicator_of_mem (show v ∈ Iio (2 * a k) from
        (not_le.1 h).trans_le (mul_le_mul_of_nonneg_left (ha (Finset.mem_range.1 hk).le) zero_le_two)) _]
      simp
    rw [mixingLength, add_comm]
    exact add_le_add le_rfl (h2.symm.le.trans (sum_le_tsum _))
  exact absurd hp3 (not_lt.2 h1)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {q : ℝ → ℝ≥0∞}

/-- The integral of a function over a probability space is the integral of its quantile function. -/
theorem lintegral_eq_lintegral_tailQuantile {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ ω, f ω ∂μ = ∫⁻ u in Ioo 0 1, tailQuantile μ f u :=
  (lintegral_tailQuantile_of_measure_univ_le (by simp) hf).symm

omit [IsProbabilityMeasure μ] in
theorem tailQuantile_sub_const_le (f : Ω → ℝ≥0∞) (c : ℝ≥0∞) (u : ℝ) :
    tailQuantile μ (fun ω => f ω - c) u ≤ tailQuantile μ f u - c := by
  rw [tailQuantile_le_iff]
  refine (measure_mono fun ω hω => ?_).trans (tailQuantile_le_iff.1 (le_refl (tailQuantile μ f u)))
  simp only [mem_ofPred_eq] at hω ⊢
  exact lt_of_tsub_lt_tsub_right hω

/-- The part of a variable above a level. -/
theorem lintegral_sub_const_le {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) (hq : IsQuantileBound q)
    (hfq : ∀ u, 0 < u → tailQuantile μ f u ≤ q u) (v : ℝ) :
    ∫⁻ ω, (f ω - q v) ∂μ ≤ ∫⁻ u in Ioo 0 1 ∩ Iio v, q u := by
  rw [lintegral_eq_lintegral_tailQuantile (hf.sub_const _), inter_comm, ← Measure.restrict_restrict measurableSet_Iio,
    ← lintegral_indicator measurableSet_Iio]
  refine setLIntegral_mono (hq.antitone.measurable.indicator measurableSet_Iio) fun u hu => ?_
  refine (tailQuantile_sub_const_le f _ u).trans ((tsub_le_tsub_right (hfq u hu.1) _).trans ?_)
  by_cases h : u ∈ Iio v
  · rw [indicator_of_mem h]; exact tsub_le_self
  · rw [indicator_of_notMem h, tsub_eq_zero_of_le (hq.antitone (not_lt.1 h))]

/-- The dependence of truncated and centered variables, by Rio's covariance inequality. -/
theorem lintegral_mul_condExp_clip_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hq : IsQuantileBound q) {Y Z : Ω → ℝ} (hm : m ≤ mΩ) (hY : Measurable[m] Y) (hYi : Integrable Y μ) (hZ : Measurable Z) (hZi : Integrable Z μ) {b : ℝ}
    (hmix : LevelMixingLE μ m Z b) (hYq : ∀ u, 0 < u → normQuantile μ Y u ≤ q u)
    (hZq : ∀ u, 0 < u → normQuantile μ Z u ≤ q u) :
    ∫⁻ ω, ‖Y ω - ∫ ω, Y ω ∂μ‖ₑ * ‖(μ[Z | m]) ω - ∫ ω, Z ω ∂μ‖ₑ ∂μ ≤
      4 * ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * q u ^ 2 := by
  have hqm := hq.antitone.measurable
  have hIm : Measurable ((Iio (2 * b)).indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Iio
  have hZm : Measurable fun ω => ‖(μ[Z | m]) ω - ∫ ω, Z ω ∂μ‖ₑ :=
    ((stronglyMeasurable_condExp.mono hm).measurable.sub_const _).eNorm
  have : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  -- integrals up to `2 b` as integrals over the unit interval
  have hset : ∀ {g : ℝ → ℝ≥0∞}, Measurable g → (∀ u, 1 ≤ u → g u = 0) →
      ∫⁻ u in Ioo 0 (2 * b), g u ≤ ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * g u := fun {g} hg hg1 => by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_mono fun u => ?_
    by_cases h1 : u ∈ Ioo 0 (2 * b)
    · by_cases h2 : u < 1
      · rw [indicator_of_mem h1, indicator_of_mem (show u ∈ Ioo (0 : ℝ) 1 from ⟨h1.1, h2⟩), indicator_of_mem h1.2]; simp
      · rw [indicator_of_mem h1, hg1 u (not_lt.1 h2)]; exact zero_le
    · rw [indicator_of_notMem h1]; exact zero_le
  have hbound : ∀ {f : Ω → ℝ≥0∞} {g : ℝ → ℝ≥0∞}, Measurable[m] f → (∀ u, 0 < u → tailQuantile μ f u ≤ g u) →
      Measurable g → ∫⁻ ω, f ω * ‖(μ[Z | m]) ω - ∫ ω, Z ω ∂μ‖ₑ ∂μ ≤
        2 * ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * (g u * q u) := fun {f g} hf hfg hg => by
    refine (hmix.lintegral_mul_condExp_sub_le hm hZ hZi hf).trans (mul_le_mul_right ?_ 2)
    refine le_trans (setLIntegral_mono (hg.mul hqm) fun u hu => mul_le_mul' (hfg u hu.1) (hZq u hu.1))
      (hset (hg.mul hqm) fun u hu => by simp [hq.eq_zero u hu])
  have hc : ‖∫ ω, Y ω ∂μ‖ₑ ≤ ∫⁻ u in Ioo 0 1, q u := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [lintegral_eq_lintegral_tailQuantile hYi.aestronglyMeasurable.eNorm]
    exact setLIntegral_mono hqm fun u hu => hYq u hu.1
  have h1 := hbound (f := fun ω => ‖Y ω‖ₑ) (measurable_eNorm.comp hY) hYq hqm
  have h2 := hbound (f := fun _ => 1) (g := 1) measurable_const (fun u _ =>
    tailQuantile_le_of_ae_le (.of_forall fun _ => le_rfl) u) measurable_one
  simp only [one_mul, Pi.one_apply] at h2
  have h3 : ‖∫ ω, Y ω ∂μ‖ₑ * ∫⁻ ω, ‖(μ[Z | m]) ω - ∫ ω, Z ω ∂μ‖ₑ ∂μ ≤
      2 * ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * (q u * q u) := by
    calc _ ≤ (∫⁻ u in Ioo 0 1, q u) * (2 * ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * q u) :=
          mul_le_mul' hc h2
      _ = 2 * ((∫⁻ u in Ioo 0 1, q u) * ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * q u) := by ring
      _ ≤ 2 * ∫⁻ u in Ioo 0 1, q u * ((Iio (2 * b)).indicator 1 u * q u) :=
          mul_le_mul_right (lintegral_mul_lintegral_le hq.antitone fun u v h =>
            mul_le_mul' (antitone_indicator_Iio _ h) (hq.antitone h)) 2
      _ = _ := by
          congr 1; exact lintegral_congr fun u => by ring
  calc _ ≤ ∫⁻ ω, (‖Y ω‖ₑ * ‖(μ[Z | m]) ω - ∫ ω, Z ω ∂μ‖ₑ +
        ‖∫ ω, Y ω ∂μ‖ₑ * ‖(μ[Z | m]) ω - ∫ ω, Z ω ∂μ‖ₑ) ∂μ := lintegral_mono fun ω => by
        rw [← add_mul]; exact mul_le_mul' eNorm_sub_le le_rfl
    _ ≤ (2 * ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * (q u * q u)) +
        2 * ∫⁻ u in Ioo 0 1, (Iio (2 * b)).indicator 1 u * (q u * q u) := by
        rw [lintegral_add_right _ (hZm.const_mul _), lintegral_const_mul _ hZm]
        exact add_le_add h1 h3
    _ = _ := by
        rw [← two_mul, ← mul_assoc]
        norm_num
        congr 1; exact lintegral_congr fun u => by rw [sq]

/-- Truncation at the level `M`. -/
noncomputable def clipAt (M y : ℝ) : ℝ := max (-M) (min M y)

@[fun_prop]
theorem measurable_clipAt (M : ℝ) : Measurable (clipAt M) := by unfold clipAt; fun_prop

theorem abs_clipAt_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clipAt M y| ≤ min |y| M := by
  unfold clipAt
  rcases max_cases (-M) (min M y) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases min_cases M y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1] <;> refine le_min ?_ ?_ <;> cases abs_cases y <;> rw [abs_le] <;> constructor <;> linarith

theorem abs_sub_clipAt_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |y - clipAt M y| ≤ max (|y| - M) 0 := by
  unfold clipAt
  rcases max_cases (-M) (min M y) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases min_cases M y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1] <;> rcases max_cases (|y| - M) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h5] <;> cases abs_cases y <;>
    rw [abs_le] <;> constructor <;> linarith

omit [IsProbabilityMeasure μ] in
theorem normQuantile_clipAt_le {Y : Ω → ℝ} {M : ℝ} (hM : 0 ≤ M) (u : ℝ) :
    normQuantile μ (fun ω => clipAt M (Y ω)) u ≤ min (normQuantile μ Y u) (ENNReal.ofReal M) := by
  have h1 : ∀ ω, ‖clipAt M (Y ω)‖ₑ ≤ min ‖Y ω‖ₑ (ENNReal.ofReal M) := fun ω => by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_min]
    exact ENNReal.ofReal_le_ofReal (abs_clipAt_le hM _)
  exact le_min (tailQuantile_mono_ae (.of_forall fun ω => (h1 ω).trans (min_le_left _ _)) u)
    (tailQuantile_le_of_ae_le (.of_forall fun ω => (h1 ω).trans (min_le_right _ _)) u)

/-- **Maximal inequality for truncated variables.** The constants are not optimal. -/
theorem sq_mul_measure_le_runningMaxSum_clip_le (hq : IsQuantileBound q) (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {x : ℝ} (hx : 0 < x) {M : ℝ} (hM : 0 ≤ M) {p : ℕ}
    (hp : 1 ≤ p) (n : ℕ) :
    ENNReal.ofReal (x ^ 2) * μ {ω | 2 * x ≤ runningMaxSum (fun i => clipAt M (X i ω) - ∫ ω, clipAt M (X i ω) ∂μ) n} ≤
      n * ((8 * ∫⁻ u in Ioo 0 1, (1 + ∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator 1 u) *
          min (q u) (ENNReal.ofReal M) ^ 2) +
        4 * ENNReal.ofReal x * ∫⁻ u in Ioo 0 (2 * a p), min (q u) (ENNReal.ofReal M)) := by
  set r : ℝ → ℝ≥0∞ := fun u => min (q u) (ENNReal.ofReal M) with hr
  have hrq : IsQuantileBound r := hq.min_const _
  have hrm : Measurable r := hrq.antitone.measurable
  set Y : ℕ → Ω → ℝ := fun i ω => clipAt M (X i ω) with hY
  have hYb : ∀ i ω, ‖Y i ω‖ ≤ M := fun i ω => (abs_clipAt_le hM _).trans (min_le_right _ _)
  have hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i) := fun i =>
    ((measurable_clipAt M).comp (hXm i).measurable).stronglyMeasurable
  have hYm' : ∀ i, StronglyMeasurable (Y i) := fun i => (hYm i).mono (𝒢.le i)
  have hYL : ∀ i, MemLp (Y i) 2 μ := fun i => MemLp.of_bound (hYm' i).aestronglyMeasurable M
    (.of_forall (hYb i))
  have hYi : ∀ i, Integrable (Y i) μ := fun i => (hYL i).integrable one_le_two
  have hYq : ∀ i u, 0 < u → normQuantile μ (Y i) u ≤ r u := fun i u hu =>
    (normQuantile_clipAt_le hM u).trans (min_le_min (hXq i u hu) le_rfl)
  have hYmix : ∀ j i, LevelMixingLE μ (𝒢 j) (Y (j + i)) (a i) := fun j i => (hmix j i).clip _ _
  set Z : ℕ → Ω → ℝ := fun i ω => Y i ω - ∫ ω, Y i ω ∂μ with hZ
  have hZL : ∀ i, MemLp (Z i) 2 μ := fun i => (hYL i).sub (memLp_const _)
  have hZm : ∀ i, StronglyMeasurable[𝒢 i] (Z i) := fun i => (hYm i).sub stronglyMeasurable_const
  have hcond : ∀ k j, (fun ω => ‖(μ[Z k | 𝒢 j]) ω‖) =ᵐ[μ] fun ω => ‖(μ[Y k | 𝒢 j]) ω - ∫ ω, Y k ω ∂μ‖ :=
    fun k j => by
      filter_upwards [condExp_sub (hYi k) (integrable_const (∫ ω, Y k ω ∂μ)) (𝒢 j)] with ω h
      rw [condExp_const (𝒢.le j)] at h
      change ‖(μ[Y k - fun _ => ∫ ω, Y k ω ∂μ | 𝒢 j]) ω‖ = _
      rw [h]; rfl
  -- the three terms of the maximal inequality
  have h1 : ∀ k, ENNReal.ofReal (∫ ω, Z k ω ^ 2 ∂μ) ≤ ∫⁻ u in Ioo 0 1, r u ^ 2 := fun k => by
    have h2 : ∫ ω, Z k ω ^ 2 ∂μ ≤ ∫ ω, Y k ω ^ 2 ∂μ := by
      have h3 := ProbabilityTheory.variance_eq_sub (hYL k)
      rw [ProbabilityTheory.variance_eq_integral (hYm' k).aemeasurable] at h3
      simp only [Pi.pow_apply] at h3
      rw [hZ, h3]; exact sub_le_self _ (sq_nonneg _)
    refine (ENNReal.ofReal_le_ofReal h2).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hYL k).integrable_sq (.of_forall fun _ => sq_nonneg _)]
    have h3 : ∀ ω, ENNReal.ofReal (Y k ω ^ 2) = ‖Y k ω‖ₑ ^ 2 := fun ω => by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
    simp_rw [h3]
    rw [lintegral_eq_lintegral_tailQuantile ((hYm' k).aestronglyMeasurable.eNorm.pow_const 2)]
    refine setLIntegral_mono (hrm.pow_const 2) fun u hu => ?_
    have h4 := tailQuantile_rpow (μ := μ) (fun ω => ‖Y k ω‖ₑ) two_pos u
    simp only [ENNReal.rpow_ofNat] at h4
    rw [h4]
    exact pow_le_pow_left (hYq k u hu.1) 2
  have h2 : ∀ k, ∀ j < k, ENNReal.ofReal (∫ ω, ‖Z j ω‖ * ‖(μ[Z k | 𝒢 j]) ω‖ ∂μ) ≤
      4 * ∫⁻ u in Ioo 0 1, (Iio (2 * a (k - j))).indicator 1 u * r u ^ 2 := fun k j hjk => by
    have h3 := hYmix j (k - j)
    rw [Nat.add_sub_cancel' hjk.le] at h3
    refine le_trans (le_of_eq ?_) (lintegral_mul_condExp_clip_le hrq (𝒢.le j) (hYm j).measurable (hYi j)
      (hYm' k).measurable (hYi k) h3 (hYq j) (hYq k))
    have hi : Integrable (fun ω => ‖Z j ω‖ * ‖(μ[Z k | 𝒢 j]) ω‖) μ :=
      (hZL j).norm.integrable_mul ((hZL k).condExp one_le_two).norm
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => by positivity)]
    refine lintegral_congr_ae ?_
    filter_upwards [hcond k j] with ω h
    rw [h, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]
  have h3 : ∀ k, p ≤ k → ENNReal.ofReal (∫ ω, ‖(μ[Z k | 𝒢 (k - p)]) ω‖ ∂μ) ≤
      2 * ∫⁻ u in Ioo 0 (2 * a p), r u := fun k hk => by
    have h4 := hYmix (k - p) p
    rw [Nat.sub_add_cancel hk] at h4
    have h5 := h4.lintegral_mul_condExp_sub_le (𝒢.le _) (hYm' k).measurable (hYi k) (f := fun _ => 1)
      measurable_const
    simp only [one_mul] at h5
    rw [ofReal_integral_eq_lintegral_ofReal integrable_condExp.norm (.of_forall fun _ => norm_nonneg _)]
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (h5.trans (mul_le_mul_right
      (setLIntegral_mono hrm fun u hu => ?_) 2))
    · filter_upwards [hcond k (k - p)] with ω h
      rw [h, ofReal_norm]
    · refine (mul_le_mul' (tailQuantile_le_of_ae_le (.of_forall fun _ => le_rfl) u) (hYq k u hu.1)).trans ?_
      rw [one_mul]
  -- the sum over the lags below `p`
  have h4 : ∀ k, ∑ j ∈ (Finset.range k).filter (fun j => k < j + p),
      ENNReal.ofReal (∫ ω, ‖Z j ω‖ * ‖(μ[Z k | 𝒢 j]) ω‖ ∂μ) ≤
        4 * ∫⁻ u in Ioo 0 1, (∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator 1 u) * r u ^ 2 := fun k => by
    have hIm : ∀ i, Measurable fun u => (Iio (2 * a i)).indicator (1 : ℝ → ℝ≥0∞) u * r u ^ 2 := fun i =>
      (measurable_one.indicator measurableSet_Iio).mul (hrm.pow_const 2)
    simp_rw [Finset.sum_mul]
    rw [lintegral_finsetSum _ fun i _ => hIm i, Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => h2 k j (Finset.mem_range.1 (Finset.mem_filter.1 hj).1)).trans ?_
    rw [← Finset.sum_image (f := fun i => 4 * ∫⁻ u in Ioo 0 1, (Iio (2 * a i)).indicator 1 u * r u ^ 2)
      (g := fun j => k - j)]
    · refine Finset.sum_le_sum_of_subset fun i hi => ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
      omega
    · intro i hi j hj hij
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hj hij
      omega
  have h5 := sq_mul_measureReal_le_runningMaxSum_le hx hZL hZm hp n
  have h6 : ∀ {b c : ℝ}, ENNReal.ofReal (b + c) ≤ ENNReal.ofReal b + ENNReal.ofReal c :=
    ENNReal.ofReal_add_le
  have hA : ENNReal.ofReal (x ^ 2) * μ {ω | 2 * x ≤ runningMaxSum (fun i => Z i ω) n} =
      ENNReal.ofReal (x ^ 2 * μ.real {ω | 2 * x ≤ runningMaxSum (fun i => Z i ω) n}) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ofReal_measureReal]
  rw [hA]
  refine (ENNReal.ofReal_le_ofReal h5).trans ?_
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℝ), ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) :=
    fun s f => Finset.le_sum_of_subadditive _ ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) s f
  refine (hsum _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ ((8 * ∫⁻ u in Ioo 0 1, (1 + ∑ i ∈ Finset.Ico 1 p,
    (Iio (2 * a i)).indicator 1 u) * r u ^ 2) + 4 * ENNReal.ofReal x * ∫⁻ u in Ioo 0 (2 * a p), r u)
      fun k _ => ?_).trans (by rw [Finset.card_range, nsmul_eq_mul])
  refine h6.trans ((add_le_add h6 le_rfl).trans (add_le_add ?_ ?_))
  · have hWm : Measurable fun u => (∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator (1 : ℝ → ℝ≥0∞) u) * r u ^ 2 :=
      (Finset.measurable_fun_sum _ fun i _ => measurable_one.indicator measurableSet_Iio).mul (hrm.pow_const 2)
    simp_rw [add_mul, one_mul]
    rw [lintegral_add_right _ hWm, mul_add]
    refine add_le_add ((h1 k).trans (le_mul_of_one_le_left zero_le (by norm_num))) ?_
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    calc _ ≤ 2 * (4 * ∫⁻ u in Ioo 0 1, (∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator 1 u) * r u ^ 2) :=
          mul_le_mul_right ((hsum _ _).trans (h4 k)) 2
      _ = _ := by rw [← mul_assoc]; norm_num
  · split_ifs with hk
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      calc _ ≤ 2 * ENNReal.ofReal x * (2 * ∫⁻ u in Ioo 0 (2 * a p), r u) := mul_le_mul_right (h3 k hk) _
        _ = _ := by ring
    · simp

theorem runningMaxSum_le_add (y z : ℕ → ℝ) (n : ℕ) :
    runningMaxSum y n ≤ runningMaxSum z n + ∑ i ∈ Finset.range n, |y i - z i| := by
  have h1 : ∀ k, ∑ i ∈ Finset.range k, y i ≤ runningMaxSum z k + ∑ i ∈ Finset.range k, |y i - z i| := fun k => by
    have h2 := sum_le_runningMaxSum z (le_refl k)
    have h3 : ∑ i ∈ Finset.range k, (y i - z i) ≤ ∑ i ∈ Finset.range k, |y i - z i| :=
      Finset.sum_le_sum fun i _ => le_abs_self _
    rw [Finset.sum_sub_distrib] at h3
    linarith
  induction n with
  | zero => simp [runningMaxSum]
  | succ n ih =>
    refine max_le (ih.trans (add_le_add (le_max_left _ _) ?_)) (h1 (n + 1))
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono n.le_succ) fun _ _ _ => abs_nonneg _

/-- **Maximal inequality under mixing** (Rio 1995). The variables are integrable, and `q` dominates their
quantile functions. The two integrals are over the parts of the unit interval where `mixingLength a u * q u`
is at most `x` and where it exceeds `x`. -/
theorem sq_mul_measure_le_runningMaxSum_le (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hXi : ∀ i, Integrable (X i) μ)
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ENNReal.ofReal (x ^ 2) * μ {ω | 4 * x ≤ runningMaxSum (fun i => X i ω - ∫ ω, X i ω ∂μ) n} ≤
      n * ((8 * ∫⁻ u in Ioo 0 1 ∩ {u | mixingLength a u * q u ≤ ENNReal.ofReal x}, mixingLength a u * q u ^ 2) +
        13 * ENNReal.ofReal x *
          ∫⁻ u in Ioo 0 1 ∩ {u | ENNReal.ofReal x < mixingLength a u * q u}, q u) := by
  obtain ⟨v, p, hv0, hv1, hp1, hp2, hp3, hp4, hv⟩ := hq.exists_level ha (x := x)
  have hqm := hq.antitone.measurable
  have hLm : Measurable (mixingLength a) := (antitone_mixingLength a).measurable
  -- the two parts of the unit interval
  have hB : Ioo 0 1 ∩ {u | ENNReal.ofReal x < mixingLength a u * q u} = Ioo 0 1 ∩ Iio v := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Iio]
    exact and_congr_right fun hu => (hv u hu.1).symm
  have hBc : Ioo 0 1 ∩ {u | mixingLength a u * q u ≤ ENNReal.ofReal x} = Ioo 0 1 ∩ Ici v := by
    ext u; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ici]
    exact and_congr_right fun hu => by rw [← not_lt, ← hv u hu.1, not_lt]
  rw [hB, hBc]
  have hqv : q v ≠ ∞ := fun h => by
    rw [h, ENNReal.mul_top (by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hp1))] at hp3
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hp3)
  set M := (q v).toReal with hMdef
  have hM : ENNReal.ofReal M = q v := ENNReal.ofReal_toReal hqv
  set J := ∫⁻ u in Ioo 0 1 ∩ Iio v, q u with hJ
  set I := ∫⁻ u in Ioo 0 1 ∩ Ici v, mixingLength a u * q u ^ 2 with hI
  have h1 := sq_mul_measure_le_runningMaxSum_clip_le hq hXm hmix hXq hx (M := M) ENNReal.toReal_nonneg hp1 n
  rw [hM] at h1
  -- the near terms
  have h2 : ∫⁻ u in Ioo 0 1, (1 + ∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator 1 u) * min (q u) (q v) ^ 2 ≤
      I + ENNReal.ofReal x * J := by
    have h3 : ∀ u ∈ Ioo (0 : ℝ) 1, (1 + ∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator (1 : ℝ → ℝ≥0∞) u) *
        min (q u) (q v) ^ 2 ≤ (Ici v).indicator (fun u => mixingLength a u * q u ^ 2) u +
          (Iio v).indicator (fun u => ENNReal.ofReal x * q u) u := fun u _ => by
      by_cases huv : u ∈ Iio v
      · rw [indicator_of_notMem (by simpa using huv), indicator_of_mem huv, zero_add]
        have h4 : (1 : ℝ≥0∞) + ∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator (1 : ℝ → ℝ≥0∞) u ≤ p := by
          have h5 : ∑ i ∈ Finset.Ico 1 p, (Iio (2 * a i)).indicator (1 : ℝ → ℝ≥0∞) u ≤ (p - 1 : ℕ) := by
            refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp)
            exact indicator_le_self' (fun _ _ => zero_le) u
          refine (add_le_add le_rfl h5).trans (le_of_eq ?_)
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hp1]
        calc _ ≤ (p : ℝ≥0∞) * q v ^ 2 := mul_le_mul' h4 (pow_le_pow_left (min_le_right _ _) 2)
          _ = p * q v * q v := by ring
          _ ≤ _ := mul_le_mul' hp3 (hq.antitone (le_of_lt huv))
      · rw [indicator_of_mem (by simpa using huv), indicator_of_notMem huv, add_zero]
        exact mul_le_mul' (add_le_add le_rfl (sum_le_tsum _)) (pow_le_pow_left (min_le_left _ _) 2)
    have h4 : Measurable fun u => (Ici v).indicator (fun u => mixingLength a u * q u ^ 2) u :=
      (hLm.mul (hqm.pow_const 2)).indicator measurableSet_Ici
    have h5 : Measurable fun u => (Iio v).indicator (fun u => ENNReal.ofReal x * q u) u :=
      (hqm.const_mul _).indicator measurableSet_Iio
    refine (setLIntegral_mono (h4.add h5) h3).trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [lintegral_add_left h4,
      lintegral_indicator measurableSet_Ici, lintegral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Ici, Measure.restrict_restrict measurableSet_Iio,
      lintegral_const_mul _ hqm, inter_comm (Ici v), inter_comm (Iio v)]
  -- the far terms
  have h3 : ∫⁻ u in Ioo 0 (2 * a p), min (q u) (q v) ≤ J := by
    rcases hp4 with h | h
    · simp [h]
    · refine (lintegral_mono fun u => min_le_left _ _).trans (lintegral_mono_set fun u hu => ?_)
      exact ⟨⟨hu.1, (hu.2.trans_le h).trans_le hv1⟩, hu.2.trans_le h⟩
  -- the truncated parts
  have hXc : ∀ i ω, ‖X i ω - clipAt M (X i ω)‖ₑ ≤ ‖X i ω‖ₑ - q v := fun i ω => by
    rw [← ofReal_norm, ← ofReal_norm, ← hM, ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_le_ofReal (abs_sub_clipAt_le ENNReal.toReal_nonneg _)).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs]
    rcases le_total (|X i ω| - M) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    · rw [max_eq_left h]
  have hXc' : ∀ i, ∫⁻ ω, ‖X i ω - clipAt M (X i ω)‖ₑ ∂μ ≤ J := fun i =>
    (lintegral_mono (hXc i)).trans (lintegral_sub_const_le (hXi i).aestronglyMeasurable.eNorm hq (hXq i) v)
  have hXm' : ∀ i, Measurable (X i) := fun i => ((hXm i).mono (𝒢.le i)).measurable
  have hcm : ∀ i, Measurable fun ω => X i ω - clipAt M (X i ω) := fun i =>
    (hXm' i).sub ((measurable_clipAt M).comp (hXm' i))
  set A : Set Ω := {ω | ENNReal.ofReal (2 * x) ≤ ∑ i ∈ Finset.range n,
      (‖X i ω - clipAt M (X i ω)‖ₑ + ‖∫ ω, (X i ω - clipAt M (X i ω)) ∂μ‖ₑ)} with hA
  have h4 : ENNReal.ofReal (x ^ 2) * μ A ≤ n * (ENNReal.ofReal x * J) := by
    have h5 : ENNReal.ofReal (2 * x) * μ A ≤ n * (2 * J) := by
      have hm : ∀ i, Measurable fun ω => ‖X i ω - clipAt M (X i ω)‖ₑ +
          ‖∫ ω, (X i ω - clipAt M (X i ω)) ∂μ‖ₑ := fun i => (hcm i).eNorm.add_const _
      refine (mul_meas_ge_le_lintegral (Finset.measurable_fun_sum _ fun i _ => hm i) _).trans ?_
      rw [lintegral_finsetSum _ fun i _ => hm i]
      refine (Finset.sum_le_card_nsmul _ _ (2 * J) fun i _ => ?_).trans (by
        rw [Finset.card_range, nsmul_eq_mul])
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, two_mul]
      exact add_le_add (hXc' i) ((eNorm_integral_le_lintegral_eNorm _).trans (hXc' i))
    have h6 : 2 * (ENNReal.ofReal x * μ A) ≤ 2 * (n * J) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h5
      calc _ = 2 * ENNReal.ofReal x * μ A := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    have h7 := (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h6
    calc _ = ENNReal.ofReal x * (ENNReal.ofReal x * μ A) := by rw [ENNReal.ofReal_pow hx.le]; ring
      _ ≤ ENNReal.ofReal x * (n * J) := mul_le_mul_right h7 _
      _ = _ := by ring
  -- the event is covered by the ones for the two parts
  have h5 : {ω | 4 * x ≤ runningMaxSum (fun i => X i ω - ∫ ω, X i ω ∂μ) n} ⊆
      {ω | 2 * x ≤ runningMaxSum (fun i => clipAt M (X i ω) - ∫ ω, clipAt M (X i ω) ∂μ) n} ∪ A := fun ω hω => by
    by_contra h
    simp only [mem_union, not_or, mem_ofPred_eq, not_le, hA] at h hω
    have h6 := runningMaxSum_le_add (fun i => X i ω - ∫ ω, X i ω ∂μ)
      (fun i => clipAt M (X i ω) - ∫ ω, clipAt M (X i ω) ∂μ) n
    have h7 : ∑ i ∈ Finset.range n, |X i ω - ∫ ω, X i ω ∂μ - (clipAt M (X i ω) - ∫ ω, clipAt M (X i ω) ∂μ)| <
        2 * x := by
      rw [← ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      refine lt_of_le_of_lt ?_ h.2
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
      refine Finset.sum_le_sum fun i _ => ?_
      have hci : Integrable (fun ω => clipAt M (X i ω)) μ :=
        Integrable.of_bound ((measurable_clipAt M).comp (hXm' i)).aestronglyMeasurable M (.of_forall fun ω =>
          (abs_clipAt_le ENNReal.toReal_nonneg _).trans (min_le_right _ _))
      rw [integral_sub (hXi i) hci, ← Real.norm_eq_abs, ofReal_norm]
      refine le_trans (le_of_eq ?_) eNorm_sub_le
      congr 1; ring
    linarith [h.1]
  refine (mul_le_mul_right ((measure_mono h5).trans (measure_union_le _ _)) _).trans ?_
  rw [mul_add]
  refine (add_le_add (h1.trans (mul_le_mul_right (add_le_add (mul_le_mul_right h2 8)
    (mul_le_mul_right h3 _)) _)) h4).trans (le_of_eq ?_)
  ring

end StrongMixing
