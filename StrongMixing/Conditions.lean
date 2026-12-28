/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Covariance
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Sufficient conditions on the mixing rate and the moments

The limit theorems for strongly mixing sequences use the series `mixingIntegral μ a Y`, the sum over `k` of
the integrals over `(0, 2 a k)` of the squared quantile function of `‖Y‖`. Its finiteness is the condition
of Doukhan, Massart, and Rio (1994), which joins the rate of mixing and the tails. This file derives it
from simpler conditions.

## Main definitions

* `mixingIntegral μ a Y`: the series.

## Main results

* `mixingIntegral_ne_top_of_bounded`: bounded variables and summable coefficients.
* `mixingIntegral_ne_top_of_rpow`: a finite moment of order `p > 2` and `∑ₖ a k ^ (1 - 2 / p) < ∞`, the
  condition of Ibragimov (1962).
* `mixingIntegral_ne_top_of_moment`: a finite moment of order `p > 2` and
  `∑ₖ (k + 1) ^ (2 / (p - 2)) a k < ∞`, the weaker condition of Doukhan, Massart, and Rio (1994).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace StrongMixing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] {Y : Ω → E} {a : ℕ → ℝ}

/-- The sum over `k` of the integrals over `(0, 2 a k)` of the squared quantile function of `‖Y‖`. In the
notation of Rio (2017), whose coefficients are twice the ones here, this is `∫₀¹ α⁻¹(u) Q²(u) du`. -/
noncomputable def mixingIntegral (μ : Measure Ω) (a : ℕ → ℝ) (Y : Ω → E) : ℝ≥0∞ :=
  ∑' k, ∫⁻ u in Ioo 0 (2 * a k), normQuantile μ Y u ^ 2

theorem mixingIntegral_ne_top_of_bounded {B : ℝ} (hY : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ B) (ha0 : ∀ k, 0 ≤ a k)
    (ha : Summable a) : mixingIntegral μ a Y ≠ ∞ := by
  have h1 : ∀ u, normQuantile μ Y u ≤ ENNReal.ofReal B := fun u =>
    tailQuantile_le_of_ae_le (hY.mono fun ω h => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h) u
  have h2 : ∀ k, ∫⁻ u in Ioo 0 (2 * a k), normQuantile μ Y u ^ 2 ≤
      ENNReal.ofReal B ^ 2 * ENNReal.ofReal (2 * a k) := fun k => by
    refine (lintegral_mono fun u => pow_le_pow_left (h1 u) 2).trans (le_of_eq ?_)
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top (by simp) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := ha0 k; positivity) (ha.mul_left 2)]
  exact ENNReal.ofReal_ne_top

/-- The moments of `‖Y‖` in terms of its quantile function. -/
theorem lintegral_normQuantile_rpow_le [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ) {p : ℝ} (hp : 0 < p) (s : ℝ) :
    ∫⁻ u in Ioo 0 s, normQuantile μ Y u ^ p ≤ ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂μ := by
  simp_rw [normQuantile, ← tailQuantile_rpow _ hp]
  exact lintegral_tailQuantile_le s (hY.eNorm.pow_const p)

/-- **Hölder's inequality** for the integrals of the squared quantile function with a weight. -/
theorem lintegral_mul_normQuantile_sq_le [IsProbabilityMeasure μ] (hY : AEStronglyMeasurable Y μ) {p : ℝ} (hp : 2 < p) (s : ℝ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in Ioo 0 s, f u * normQuantile μ Y u ^ 2 ≤
      (∫⁻ u in Ioo 0 s, f u ^ (p / (p - 2))) ^ (1 - 2 / p) * (∫⁻ ω, ‖Y ω‖ₑ ^ p ∂μ) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hc : (p / (p - 2)).HolderConjugate (p / 2) :=
    Real.holderConjugate_iff.2 ⟨by rw [lt_div_iff₀ hp2]; linarith, by field_simp; ring⟩
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 s)) hc hf.aemeasurable
    (g := fun u => normQuantile μ Y u ^ 2) (by fun_prop)
  refine h1.trans ?_
  have e1 : 1 / (p / (p - 2)) = 1 - 2 / p := by field_simp
  have e2 : 1 / (p / 2) = 2 / p := by field_simp
  rw [e1, e2]
  refine mul_le_mul_right (ENNReal.rpow_le_rpow (le_trans (le_of_eq ?_)
    (lintegral_normQuantile_rpow_le hY hp0 s)) (by positivity)) _
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast; field_simp

theorem mixingIntegral_ne_top_of_rpow [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 < p) (hY : MemLp Y (ENNReal.ofReal p) μ)
    (ha0 : ∀ k, 0 ≤ a k) (ha : Summable fun k => a k ^ (1 - 2 / p)) : mixingIntegral μ a Y ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hr : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hm : ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂μ ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top
      hY.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.ne
  have h2 : ∀ k, ∫⁻ u in Ioo 0 (2 * a k), normQuantile μ Y u ^ 2 ≤
      ENNReal.ofReal ((2 * a k) ^ (1 - 2 / p)) * (∫⁻ ω, ‖Y ω‖ₑ ^ p ∂μ) ^ (2 / p) := fun k => by
    have h := lintegral_mul_normQuantile_sq_le hY.aestronglyMeasurable hp (2 * a k) (f := fun _ => 1) measurable_const
    simp only [one_mul, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
      sub_zero] at h
    rwa [ENNReal.ofReal_rpow_of_nonneg (by have := ha0 k; positivity) hr.le] at h
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum h2)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_ne_top ?_ (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm)
  have h3 : ∀ k, (2 * a k) ^ (1 - 2 / p) = 2 ^ (1 - 2 / p) * a k ^ (1 - 2 / p) := fun k =>
    Real.mul_rpow zero_le_two (ha0 k)
  simp_rw [h3]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by have := ha0 k; positivity) (ha.mul_left _)]
  exact ENNReal.ofReal_ne_top

/-- A power of the number of the sets that contain a point. -/
theorem sum_indicator_rpow_le {α : Type*} (A : ℕ → Set α) {r : ℝ} (hr : 1 ≤ r) (x : α) (n : ℕ) :
    (∑ k ∈ Finset.range n, (A k).indicator (1 : α → ℝ≥0∞) x) ^ r ≤
      ∑ k ∈ Finset.range n, ENNReal.ofReal (r * (k + 1) ^ (r - 1)) * (A k).indicator (1 : α → ℝ≥0∞) x := by
  classical
  have key : ∀ n, ∃ m : ℕ, m ≤ n ∧ ∑ k ∈ Finset.range n, (A k).indicator (1 : α → ℝ≥0∞) x = m := fun n => by
    refine ⟨((Finset.range n).filter fun k => x ∈ A k).card, (Finset.card_filter_le _ _).trans (by simp), ?_⟩
    simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
  have hr0 : 0 < r := by linarith
  induction n with
  | zero => simp [ENNReal.zero_rpow_of_pos hr0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hx : x ∈ A n
    swap
    · simpa [hx] using ih
    refine le_trans ?_ (add_le_add ih le_rfl)
    obtain ⟨m, hm, e⟩ := key n
    rw [e, indicator_of_mem hx, Pi.one_apply, mul_one]
    have h1 : ((m : ℝ) + 1) ^ r ≤ (m : ℝ) ^ r + r * ((m : ℝ) + 1) ^ (r - 1) := by
      have h0 : (0 : ℝ) < m + 1 := by positivity
      have h2 := one_add_mul_self_le_rpow_one_add (s := -1 / ((m : ℝ) + 1)) (by
        rw [le_div_iff₀ h0]; linarith [Nat.cast_nonneg (α := ℝ) m]) hr
      have h3 : 1 + -1 / ((m : ℝ) + 1) = m / (m + 1) := by field_simp; ring
      rw [h3, Real.div_rpow (Nat.cast_nonneg _) h0.le, le_div_iff₀ (by positivity)] at h2
      rw [Real.rpow_sub_one h0.ne']
      have h4 : (1 + r * (-1 / ((m : ℝ) + 1))) * ((m : ℝ) + 1) ^ r =
          ((m : ℝ) + 1) ^ r - r * (((m : ℝ) + 1) ^ r / (m + 1)) := by field_simp; ring
      linarith
    have h5 : ((m : ℝ) + 1) ^ (r - 1) ≤ ((n : ℝ) + 1) ^ (r - 1) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hm) (by linarith)
    have h6 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h5 hr0.le))
    calc ((m : ℝ≥0∞) + 1) ^ r = ENNReal.ofReal (((m : ℝ) + 1) ^ r) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hr0.le, ENNReal.ofReal_add (by positivity)
            zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h6
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) hr0.le, ENNReal.ofReal_natCast]

/-- **The condition of Doukhan, Massart, and Rio in terms of a moment.** -/
theorem mixingIntegral_ne_top_of_moment [IsProbabilityMeasure μ] {p : ℝ} (hp : 2 < p) (hY : MemLp Y (ENNReal.ofReal p) μ)
    (ha0 : ∀ k, 0 ≤ a k) (ha : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 / (p - 2)) * a k) :
    mixingIntegral μ a Y ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := by linarith
  set r := p / (p - 2) with hr
  have hr1 : r - 1 = 2 / (p - 2) := by rw [hr]; field_simp; ring
  have hr2 : 1 ≤ r := by rw [hr, le_div_iff₀ hp2]; linarith
  have hr0 : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hm : ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂μ ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp0) ENNReal.ofReal_ne_top
      hY.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hp0.le] at this
    exact this.ne
  -- a common interval
  obtain ⟨s, hs⟩ : ∃ s, ∀ k, 2 * a k ≤ s := by
    refine ⟨2 * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 / (p - 2)) * a k, fun k => ?_⟩
    have h1 := ha.le_tsum k fun j _ => mul_nonneg (by positivity) (ha0 j)
    have h2 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (2 / (p - 2)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    nlinarith [ha0 k]
  set C : ℝ≥0∞ := ENNReal.ofReal (∑' k : ℕ, 2 * r * (((k : ℝ) + 1) ^ (2 / (p - 2)) * a k)) with hC
  have hsum : Summable fun k : ℕ => 2 * r * (((k : ℝ) + 1) ^ (2 / (p - 2)) * a k) := ha.mul_left _
  refine ne_top_of_le_ne_top (b := C ^ (1 - 2 / p) * (∫⁻ ω, ‖Y ω‖ₑ ^ p ∂μ) ^ (2 / p))
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hr0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm)) ?_
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  let A : ℕ → Set ℝ := fun k => Ioo 0 (2 * a k)
  have hA : ∀ k, MeasurableSet (A k) := fun k => measurableSet_Ioo
  have h1 : ∀ k, ∫⁻ u in Ioo 0 (2 * a k), normQuantile μ Y u ^ 2 =
      ∫⁻ u in Ioo 0 s, (A k).indicator (1 : ℝ → ℝ≥0∞) u * normQuantile μ Y u ^ 2 := fun k => by
    have e : ∀ u, (A k).indicator (1 : ℝ → ℝ≥0∞) u * normQuantile μ Y u ^ 2 =
        (A k).indicator (fun u => normQuantile μ Y u ^ 2) u := fun u => by
      by_cases h : u ∈ A k <;> simp [h]
    simp_rw [e]
    rw [lintegral_indicator (hA k), Measure.restrict_restrict (hA k),
      inter_eq_self_of_subset_left (Ioo_subset_Ioo le_rfl (hs k))]
  have hmA : ∀ k, Measurable ((A k).indicator (1 : ℝ → ℝ≥0∞)) := fun k => measurable_one.indicator (hA k)
  have hmN : Measurable fun u => ∑ k ∈ Finset.range n, (A k).indicator (1 : ℝ → ℝ≥0∞) u :=
    Finset.measurable_fun_sum _ fun k _ => hmA k
  calc _ = ∫⁻ u in Ioo 0 s, (∑ k ∈ Finset.range n, (A k).indicator (1 : ℝ → ℝ≥0∞) u) *
        normQuantile μ Y u ^ 2 := by
        simp_rw [h1, Finset.sum_mul]
        rw [lintegral_finsetSum (f := fun k u => (A k).indicator (1 : ℝ → ℝ≥0∞) u * normQuantile μ Y u ^ 2) _
          fun k _ => (hmA k).mul (by fun_prop)]
    _ ≤ _ := lintegral_mul_normQuantile_sq_le hY.aestronglyMeasurable hp s hmN
    _ ≤ _ := by
        refine mul_le_mul_left (ENNReal.rpow_le_rpow ?_ hr0.le) _
        refine (lintegral_mono fun u => sum_indicator_rpow_le A hr2 u n).trans ?_
        rw [lintegral_finsetSum (f := fun (k : ℕ) u => ENNReal.ofReal (r * ((k : ℝ) + 1) ^ (r - 1)) *
          (A k).indicator (1 : ℝ → ℝ≥0∞) u) _ fun k _ => (hmA k).const_mul _]
        have h2 : ∀ k : ℕ, ∫⁻ u in Ioo 0 s, ENNReal.ofReal (r * ((k : ℝ) + 1) ^ (r - 1)) *
            (A k).indicator (1 : ℝ → ℝ≥0∞) u ≤
              ENNReal.ofReal (2 * r * (((k : ℝ) + 1) ^ (2 / (p - 2)) * a k)) := fun k => by
          rw [lintegral_const_mul _ (hmA k), lintegral_indicator_one (hA k)]
          refine (mul_le_mul_right (Measure.restrict_apply_le _ _) _).trans (le_of_eq ?_)
          rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity), hr1]
          congr 1; ring
        refine (Finset.sum_le_sum fun k _ => h2 k).trans ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by have := ha0 k; positivity]
        exact ENNReal.ofReal_le_ofReal (hsum.sum_le_tsum _ fun k _ => by have := ha0 k; positivity)

end StrongMixing
