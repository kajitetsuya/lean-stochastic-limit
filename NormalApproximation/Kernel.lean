/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.LocalLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The Fejér kernel

The kernel `fejerKernel y = sinc (y / 2) ^ 2 / (2 * π)` is a probability density whose characteristic
function is the triangle function `triangleKernel t = max (1 - |t|) 0`. It is used to smooth distribution
functions.
-/

open MeasureTheory Filter Set InfinitelyDivisible
open scoped Topology FourierTransform

namespace NormalApproximation

/-- The triangle function `max (1 - |t|) 0`. -/
noncomputable def triangleKernel (t : ℝ) : ℝ := max (1 - |t|) 0

/-- The Fejér kernel. -/
noncomputable def fejerKernel (y : ℝ) : ℝ := (2 * Real.pi)⁻¹ * Real.sinc (y / 2) ^ 2

theorem continuous_triangleKernel : Continuous triangleKernel := by unfold triangleKernel; fun_prop

theorem triangleKernel_nonneg (t : ℝ) : 0 ≤ triangleKernel t := le_max_right _ _

theorem triangleKernel_le_one (t : ℝ) : triangleKernel t ≤ 1 :=
  max_le (by linarith [abs_nonneg t]) zero_le_one

theorem triangleKernel_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : triangleKernel t = 0 := max_eq_right (by linarith)

theorem continuous_fejerKernel : Continuous fejerKernel := by
  unfold fejerKernel; exact continuous_const.mul ((Real.continuous_sinc.comp (by fun_prop)).pow 2)

theorem fejerKernel_nonneg (y : ℝ) : 0 ≤ fejerKernel y := by
  unfold fejerKernel; have := Real.pi_pos; positivity

theorem fejerKernel_neg (y : ℝ) : fejerKernel (-y) = fejerKernel y := by
  unfold fejerKernel; rw [neg_div, Real.sinc_neg]

theorem fejerKernel_le {y : ℝ} (hy : y ≠ 0) : fejerKernel y ≤ 2 / Real.pi * (y ^ 2)⁻¹ := by
  have h1 : Real.sinc (y / 2) ^ 2 ≤ (|y / 2|⁻¹) ^ 2 := by
    rw [Real.sinc_of_ne_zero (by simpa using hy)]
    rw [← sq_abs, abs_div]
    gcongr
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  have hpi := Real.pi_pos
  calc fejerKernel y ≤ (2 * Real.pi)⁻¹ * (|y / 2|⁻¹) ^ 2 := by unfold fejerKernel; gcongr
    _ = _ := by rw [inv_pow, sq_abs]; field_simp

theorem fejerKernel_le_one (y : ℝ) : fejerKernel y ≤ (2 * Real.pi)⁻¹ := by
  have hpi := Real.pi_pos
  have h1 : Real.sinc (y / 2) ^ 2 ≤ 1 := by
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _)
  unfold fejerKernel
  exact mul_le_of_le_one_right (by positivity) h1

theorem hasCompactSupport_triangleKernel : HasCompactSupport triangleKernel :=
  HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun t ht => triangleKernel_eq_zero (by
    by_contra! h
    exact ht (abs_le.1 h.le))

theorem integrable_triangleKernel : Integrable fun t => (triangleKernel t : ℂ) :=
  (continuous_triangleKernel.integrable_of_hasCompactSupport hasCompactSupport_triangleKernel).ofReal

/-- The Fejér kernel is the inversion integral of the triangle function. -/
theorem fourierInversionIntegral_triangleKernel (y : ℝ) : fourierInversionIntegral (fun t => (triangleKernel t : ℂ)) y = fejerKernel y := by
  have hs : ∫ t, Complex.exp (-((inner ℝ y t : ℝ) * Complex.I)) * (triangleKernel t : ℂ) =
      ∫ t in (-1 : ℝ)..1, Complex.exp (-(y * Complex.I) * t) * (triangleKernel t : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem ht]
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring_nf
    · beta_reduce
      rw [indicator_of_notMem ht, triangleKernel_eq_zero (by
        by_contra! h; exact ht (abs_le.1 h.le))]; simp
  have hc : ∀ c : ℂ, Continuous fun t : ℝ => Complex.exp (c * t) * (triangleKernel t : ℂ) := fun c =>
    (by fun_prop : Continuous fun t : ℝ => Complex.exp (c * t)).mul
      (Complex.continuous_ofReal.comp continuous_triangleKernel)
  rw [fourierInversionIntegral, hs, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  simp only [Module.finrank_self, pow_one, Complex.real_smul]
  have h1 : ∫ t in (-1 : ℝ)..0, Complex.exp (-(y * Complex.I) * t) * (triangleKernel t : ℂ) =
      ∫ t in (-1 : ℝ)..0, Complex.exp (-(y * Complex.I) * t) * (1 + t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [triangleKernel, abs_of_nonpos ht.2]
    rw [max_eq_left (by linarith [ht.1])]; push_cast; ring
  have h2 : ∫ t in (0 : ℝ)..1, Complex.exp (-(y * Complex.I) * t) * (triangleKernel t : ℂ) =
      ∫ t in (0 : ℝ)..1, Complex.exp (-(y * Complex.I) * t) * (1 - t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by norm_num)] at ht
    simp only [triangleKernel, abs_of_nonneg ht.1]
    rw [max_eq_left (by linarith [ht.2])]; push_cast; ring
  rw [h1, h2, fejerKernel]
  push_cast
  congr 1
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul, zero_div,
      Real.sinc_zero]
    have e1 : ∫ t in (-1 : ℝ)..0, (1 + (t : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      have : ∀ t : ℝ, (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) := fun t => by push_cast; ring
      simp only [this]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_add (by simp) (by simp)]
      simp; norm_num
    have e2 : ∫ t in (0 : ℝ)..1, (1 - (t : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
      have : ∀ t : ℝ, (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := fun t => by push_cast; ring
      simp only [this]
      rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub (by simp) (by simp)]
      simp; norm_num
    rw [e1, e2]; push_cast; norm_num
  · set c : ℂ := -(y * Complex.I) with hcdef
    have hc0 : c ≠ 0 := neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hy) Complex.I_ne_zero)
    have hE : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (c * t)) (Complex.exp (c * t) * c) t :=
      fun t => by
        have := ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).cexp
        simpa using this
    have hI : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t => by
      simpa using (hasDerivAt_id t).ofReal_comp
    have e1 : ∫ t in (-1 : ℝ)..0, Complex.exp (c * t) * (1 + t) =
        1 / c - 1 / c ^ 2 + Complex.exp (-c) / c ^ 2 := by
      have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (c * t) * (1 + t) / c -
          Complex.exp (c * t) / c ^ 2) (Complex.exp (c * t) * (1 + t)) t := fun t => by
        have := (((hE t).mul ((hI t).const_add 1)).div_const c).sub ((hE t).div_const (c ^ 2))
        convert! this using 1; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp
    have e2 : ∫ t in (0 : ℝ)..1, Complex.exp (c * t) * (1 - t) =
        Complex.exp c / c ^ 2 - 1 / c - 1 / c ^ 2 := by
      have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (c * t) * (1 - t) / c +
          Complex.exp (c * t) / c ^ 2) (Complex.exp (c * t) * (1 - t)) t := fun t => by
        have := (((hE t).mul ((hI t).const_sub 1)).div_const c).add ((hE t).div_const (c ^ 2))
        convert! this using 1; field_simp; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp; ring
    rw [e1, e2, Real.sinc_of_ne_zero (by simpa using hy)]
    have h3 : Complex.exp c + Complex.exp (-c) = 2 * (1 - 2 * Complex.sin (y / 2) ^ 2) := by
      have : Complex.cos (2 * (y / 2)) = 1 - 2 * Complex.sin (y / 2) ^ 2 := by
        rw [Complex.cos_two_mul, ← Complex.sin_sq_add_cos_sq (y / 2)]; ring
      rw [← this, show 2 * ((y : ℂ) / 2) = y by ring, Complex.two_cos, hcdef, neg_neg, neg_mul]
      ring
    have h4 : c ^ 2 = -(y : ℂ) ^ 2 := by rw [hcdef, neg_sq, mul_pow, Complex.I_sq]; ring
    have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
    calc _ = (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by ring
      _ = _ := by
        rw [h3, h4]; push_cast; field_simp; ring

theorem integrable_fejerKernel : Integrable fejerKernel := by
  have h1 : Integrable fun y : ℝ => (1 + y ^ 2)⁻¹ := integrable_inv_one_add_sq
  refine (h1.const_mul (1 + 2)).mono' continuous_fejerKernel.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have hpi := Real.pi_gt_three
  rw [Real.norm_of_nonneg (fejerKernel_nonneg y), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h2 : fejerKernel y ≤ 1 := (fejerKernel_le_one y).trans (inv_le_one_of_one_le₀ (by linarith))
  have h3 : fejerKernel y * y ^ 2 ≤ 2 := by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have h4 := fejerKernel_le hy
      have h5 : 2 / Real.pi ≤ 2 := div_le_self (by norm_num) (by linarith)
      have h6 : 0 < y ^ 2 := by positivity
      calc fejerKernel y * y ^ 2 ≤ 2 / Real.pi * (y ^ 2)⁻¹ * y ^ 2 := by gcongr
        _ = 2 / Real.pi := by field_simp
        _ ≤ 2 := h5
  linarith

theorem integral_fejerKernel : ∫ y, fejerKernel y = 1 := by
  have h1 : 𝓕 (fun w : ℝ => ((triangleKernel ((2 * Real.pi) • w) : ℝ) : ℂ)) = fun y => (fejerKernel y : ℂ) := by
    funext y
    rw [fourier_comp_smul (fun t => (triangleKernel t : ℂ)) y, fourierInversionIntegral_triangleKernel]
  have hc : Continuous fun w : ℝ => ((triangleKernel ((2 * Real.pi) • w) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_triangleKernel.comp (by fun_prop))
  have hi : Integrable fun w : ℝ => ((triangleKernel ((2 * Real.pi) • w) : ℝ) : ℂ) :=
    integrable_triangleKernel.comp_smul (by simp [Real.pi_ne_zero])
  have h2 := congrFun (hc.fourierInv_fourier_eq hi (by rw [h1]; exact integrable_fejerKernel.ofReal)) 0
  rw [h1, Real.fourierInv_eq'] at h2
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    smul_zero, triangleKernel, abs_zero, sub_zero] at h2
  rw [integral_complex_ofReal] at h2
  have h3 : ((∫ y, fejerKernel y : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by rw [h2]; simp
  exact Complex.ofReal_injective h3

/-- The tails of the Fejér kernel. -/
theorem integral_fejerKernel_compl_le {h : ℝ} (hh : 0 < h) :
    ∫ y in (Ioo (-h) h)ᶜ, fejerKernel y ≤ 4 / (Real.pi * h) := by
  have hpi := Real.pi_pos
  have h1 : (Ioo (-h) h)ᶜ = Iic (-h) ∪ Ici h := by
    ext y; simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]
  have h2 : ∫ y in Ici h, fejerKernel y ≤ 2 / (Real.pi * h) := by
    rw [integral_Ici_eq_integral_Ioi]
    have h3 := integral_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hh
    have h4 := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hh
    calc ∫ y in Ioi h, fejerKernel y ≤ ∫ y in Ioi h, 2 / Real.pi * y ^ (-2 : ℝ) := by
          refine setIntegral_mono_on integrable_fejerKernel.integrableOn (h4.const_mul _)
            measurableSet_Ioi fun y hy => ?_
          have hy0 : 0 < y := hh.trans hy
          have := fejerKernel_le hy0.ne'
          rwa [Real.rpow_neg hy0.le, Real.rpow_ofNat]
      _ = 2 / (Real.pi * h) := by
          rw [integral_const_mul, h3]
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
          field_simp
  have h5 : ∫ y in Iic (-h), fejerKernel y = ∫ y in Ici h, fejerKernel y := by
    rw [integral_Ici_eq_integral_Ioi]
    nth_rw 2 [← neg_neg h]
    rw [← integral_comp_neg_Iic]
    simp only [fejerKernel_neg]
  rw [h1, setIntegral_union (by
    rw [Set.disjoint_left]; intro y hy hy'; simp only [mem_Iic, mem_Ici] at hy hy'; linarith)
    measurableSet_Ici integrable_fejerKernel.integrableOn integrable_fejerKernel.integrableOn, h5]
  calc _ ≤ 2 / (Real.pi * h) + 2 / (Real.pi * h) := add_le_add h2 h2
    _ = _ := by ring

end NormalApproximation
