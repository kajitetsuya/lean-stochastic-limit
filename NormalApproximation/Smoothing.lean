/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.Kernel

/-!
# Esseen's smoothing inequality

Two finite measures `μ` and `ν` on the line with the same mass have close distribution functions if
their characteristic functions are close near the origin. If the distribution function of `ν` grows
at most by `m * (y - x)` more than that of `μ` between `x` and `y`, then for every `T > 0`
`|μ (Iic x) - ν (Iic x)| ≤ π⁻¹ ∫_{-T}^{T} ‖charFun μ t - charFun ν t‖ / |t| dt + 24 m / (π T)`
(`abs_sub_le_of_charFun`). Both measures may have atoms, and `ν` may be the positive part of a signed
measure whose negative part is added to `μ`. See Gnedenko and Kolmogorov (1968), §39.
-/

open MeasureTheory Filter Set InfinitelyDivisible
open scoped Topology FourierTransform

namespace NormalApproximation

/-- **Riemann–Lebesgue lemma** for the inversion integral. -/
theorem tendsto_fourierInversionIntegral_atBot {φ : ℝ → ℂ} : Tendsto (fourierInversionIntegral φ) atBot (𝓝 0) := by
  have h := Real.zero_at_infty_fourier (fun w : ℝ => φ ((2 * Real.pi) • w))
  rw [show 𝓕 (fun w : ℝ => φ ((2 * Real.pi) • w)) = fourierInversionIntegral φ from
    funext fun x => fourier_comp_smul φ x] at h
  exact h.mono_left atBot_le_cocompact

theorem fourierInversionIntegral_real (φ : ℝ → ℂ) (x : ℝ) :
    fourierInversionIntegral φ x = (2 * Real.pi : ℝ)⁻¹ • ∫ t, Complex.exp (-((x * t : ℝ) * Complex.I)) * φ t := by
  simp only [fourierInversionIntegral, Module.finrank_self, pow_one, RCLike.inner_apply, conj_trivial, mul_comm x]

/-- The integral of an inversion integral over a half-line. -/
theorem norm_setIntegral_fourierInversionIntegral_le {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    (hψ' : Integrable fun t => ψ t / (t * Complex.I)) (hi : Integrable (fourierInversionIntegral ψ)) (x : ℝ) :
    ‖∫ z in Iic x, fourierInversionIntegral ψ z‖ ≤ (2 * Real.pi)⁻¹ * ∫ t, ‖ψ t‖ / |t| := by
  set χ : ℝ → ℂ := fun t => ψ t / (t * Complex.I)
  have hn : ∀ z t : ℝ, ‖Complex.exp (-((z * t : ℝ) * Complex.I))‖ ≤ 1 := fun z t => by
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h1 : ∀ y, ∫ z in y..x, fourierInversionIntegral ψ z = fourierInversionIntegral χ y - fourierInversionIntegral χ x := fun y => by
    have hd : ∀ z, HasDerivAt (fun z => -fourierInversionIntegral χ z) (fourierInversionIntegral ψ z) z := fun z => by
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z)
        (F := fun z t => Complex.exp (-((z * t : ℝ) * Complex.I)) * χ t)
        (F' := fun z t => -(Complex.exp (-((z * t : ℝ) * Complex.I)) * ψ t)) (bound := fun t => ‖ψ t‖)
        univ_mem (Eventually.of_forall fun z => (Continuous.aestronglyMeasurable (by fun_prop)).mul
          hψ'.1) ?_ ((Continuous.aestronglyMeasurable (by fun_prop)).mul hψ.1).neg ?_ hψ.norm ?_
      · have h2 := (h.2.const_smul ((2 * Real.pi : ℝ)⁻¹)).neg
        have h3 : (fun z => -fourierInversionIntegral χ z) = -((2 * Real.pi : ℝ)⁻¹ •
            fun z : ℝ => ∫ t, Complex.exp (-((z * t : ℝ) * Complex.I)) * χ t) := by
          funext z; simp only [fourierInversionIntegral_real, Pi.neg_apply, Pi.smul_apply]
        rw [h3, fourierInversionIntegral_real]
        convert! h2 using 1
        rw [integral_neg, smul_neg, neg_neg]
      · exact hψ'.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun t => hn z t)
      · refine ae_of_all _ fun t z _ => ?_
        rw [norm_neg, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hn z t)
      · have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [h0] with t ht z _
        have h4 : HasDerivAt (fun z : ℝ => ((z * t : ℝ) : ℂ)) (t : ℂ) z := by
          simpa using ((hasDerivAt_id z).mul_const t).ofReal_comp
        have h5 := ((h4.mul_const Complex.I).neg.cexp).mul_const (χ t)
        convert! h5 using 1
        have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht
        simp only [χ, Pi.neg_apply]
        field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      ((continuous_fourierInversionIntegral hψ).intervalIntegrable _ _)]
    ring
  have h2 : ∫ z in Iic x, fourierInversionIntegral ψ z = -fourierInversionIntegral χ x := by
    have h3 := intervalIntegral_tendsto_integral_Iic x hi.integrableOn tendsto_id
    refine tendsto_nhds_unique h3 ?_
    simp only [id, h1]
    simpa using tendsto_fourierInversionIntegral_atBot.sub_const (fourierInversionIntegral χ x)
  rw [h2, norm_neg]
  refine (norm_fourierInversionIntegral_le χ x).trans (le_of_eq ?_)
  simp only [Module.finrank_self, pow_one, χ, norm_div, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_eq_abs]

/-- Smoothing a finite measure by the Fejér kernel. -/
theorem integral_fejerKernel_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (z : ℝ) :
    ((∫ w, fejerKernel (z - w) ∂μ : ℝ) : ℂ) = fourierInversionIntegral (fun t => charFun μ t * triangleKernel t) z := by
  have hg : Integrable fun t : ℝ => (triangleKernel t : ℂ) * Complex.exp (-((z * t : ℝ) * Complex.I)) := by
    refine integrable_triangleKernel.norm.mono' ((Complex.continuous_ofReal.comp
      continuous_triangleKernel).mul (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h1 : ∫ t, charFun μ t * ((triangleKernel t : ℂ) * Complex.exp (-((z * t : ℝ) * Complex.I))) =
      ∫ w, (∫ t, Complex.exp ((t * w : ℝ) * Complex.I) * ((triangleKernel t : ℂ) *
        Complex.exp (-((z * t : ℝ) * Complex.I)))) ∂μ := integral_charFun_mul (μ := μ) hg
  have h2 : ∀ t, Complex.exp (-((z * t : ℝ) * Complex.I)) * (charFun μ t * triangleKernel t) =
      charFun μ t * ((triangleKernel t : ℂ) * Complex.exp (-((z * t : ℝ) * Complex.I))) := fun t => by ring
  have h3 : ∀ w t : ℝ, Complex.exp (-(((z - w) * t : ℝ) * Complex.I)) * (triangleKernel t : ℂ) =
      Complex.exp ((t * w : ℝ) * Complex.I) * ((triangleKernel t : ℂ) *
        Complex.exp (-((z * t : ℝ) * Complex.I))) := fun w t => by
    have : Complex.exp (-(((z - w) * t : ℝ) * Complex.I)) =
        Complex.exp ((t * w : ℝ) * Complex.I) * Complex.exp (-((z * t : ℝ) * Complex.I)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [this]; ring
  have h4 : ∀ w, ((fejerKernel (z - w) : ℝ) : ℂ) = (2 * Real.pi : ℝ)⁻¹ • ∫ t,
      Complex.exp ((t * w : ℝ) * Complex.I) * ((triangleKernel t : ℂ) *
        Complex.exp (-((z * t : ℝ) * Complex.I))) := fun w => by
    rw [← fourierInversionIntegral_triangleKernel, fourierInversionIntegral_real]; simp only [h3]
  rw [← integral_complex_ofReal, fourierInversionIntegral_real]
  simp only [h2, h4]
  rw [integral_smul, h1]

theorem integrable_fejerKernel_sub (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun p : ℝ × ℝ => fejerKernel (p.1 - p.2)) (volume.prod μ) := by
  have hc : Continuous fun p : ℝ × ℝ => fejerKernel (p.1 - p.2) := continuous_fejerKernel.comp (by fun_prop)
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun w => integrable_fejerKernel.comp_sub_right w, ?_⟩
  have : ∀ w : ℝ, ∫ z, ‖fejerKernel (z - w)‖ = 1 := fun w => by
    simp only [Real.norm_of_nonneg (fejerKernel_nonneg _)]
    rw [integral_sub_right_eq_self fejerKernel w, integral_fejerKernel]
  simp only [this]
  exact integrable_const _

/-- The smoothed distribution function is the distribution function of the smoothed measure. -/
theorem integral_Iic_fejerKernel (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ∫ y, μ.real (Iic (x - y)) * fejerKernel y = ∫ z in Iic x, ∫ w, fejerKernel (z - w) ∂μ := by
  have h1 : ∫ z in Iic x, ∫ w, fejerKernel (z - w) ∂μ = ∫ w, (∫ z in Iic x, fejerKernel (z - w)) ∂μ := by
    refine integral_integral_swap (f := fun z w => fejerKernel (z - w)) (μ := volume.restrict (Iic x))
      (ν := μ) ?_
    have := (integrable_fejerKernel_sub μ).mono_measure
      (Measure.prod_mono (Measure.restrict_le_self (s := Iic x)) (le_refl μ))
    exact this
  have h2 : ∀ w, ∫ z in Iic x, fejerKernel (z - w) = ∫ y, (Iic (x - w)).indicator fejerKernel y := fun w => by
    rw [← integral_indicator measurableSet_Iic,
      ← integral_sub_right_eq_self ((Iic (x - w)).indicator fejerKernel) w]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [indicator, mem_Iic, sub_le_sub_iff_right]
  have h3 : ∀ y, μ.real (Iic (x - y)) * fejerKernel y = ∫ w, (Iic (x - w)).indicator fejerKernel y ∂μ :=
    fun y => by
    have : ∀ w, (Iic (x - w)).indicator fejerKernel y = (Iic (x - y)).indicator (fun _ => fejerKernel y) w :=
      fun w => by simp only [indicator, mem_Iic, le_sub_comm]
    simp only [this]
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
  rw [h1]
  simp only [h2, h3]
  refine integral_integral_swap (f := fun y w => (Iic (x - w)).indicator fejerKernel y) (μ := volume)
    (ν := μ) ?_
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 ≤ x - p.2} := measurableSet_le (by fun_prop) (by fun_prop)
  have h4 : Integrable (fun p : ℝ × ℝ => fejerKernel p.1) (volume.prod μ) := integrable_fejerKernel.comp_fst μ
  refine (h4.indicator hm).congr (ae_of_all _ fun p => ?_)
  simp only [indicator, Function.uncurry_def, mem_Iic, mem_ofPred_eq]

/-- A function that decreases at most linearly keeps half of its supremum after smoothing. -/
theorem le_integral_mul_fejerKernel {D : ℝ → ℝ} (hD : Measurable D) {η a m h x₀ : ℝ} (hη : ∀ x, |D x| ≤ η)
    (hh : 0 < h) (ha : 0 ≤ a - m * h + η) (hx : ∀ s, 0 ≤ s → a - m * s ≤ D (x₀ + s)) :
    a - m * h - 4 / (Real.pi * h) * (a - m * h + η) ≤ ∫ y, D (x₀ + h - y) * fejerKernel y := by
  have hDi : Integrable fun y => D (x₀ + h - y) * fejerKernel y :=
    integrable_fejerKernel.bdd_mul (c := η) (hD.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => hη _)
  set A := Ioo (-h) h
  have hA : MeasurableSet A := measurableSet_Ioo
  have hyA : IntegrableOn (fun y => m * (y * fejerKernel y)) A := by
    refine Integrable.const_mul ?_ m
    refine (integrable_fejerKernel.integrableOn (s := A)).bdd_mul (c := h)
      measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hA] with y hy
    exact abs_le.2 ⟨hy.1.le, hy.2.le⟩
  have hodd : ∫ y in A, y * fejerKernel y = 0 := by
    have h1 : ∫ y, A.indicator (fun y => y * fejerKernel y) y = -∫ y, A.indicator (fun y => y * fejerKernel y) y := by
      conv_lhs => rw [← integral_neg_eq_self]
      rw [← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have : -y ∈ A ↔ y ∈ A := by simp only [A, mem_Ioo]; constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
      by_cases hy : y ∈ A
      · beta_reduce; rw [indicator_of_mem hy, indicator_of_mem (this.2 hy), fejerKernel_neg]; ring
      · beta_reduce; rw [indicator_of_notMem hy, indicator_of_notMem (this.not.2 hy), neg_zero]
    rw [← integral_indicator hA]; linarith
  have hsplit : ∫ y in A, fejerKernel y = 1 - ∫ y in Aᶜ, fejerKernel y := by
    rw [← integral_fejerKernel, ← integral_add_compl hA integrable_fejerKernel]; ring
  have hq := integral_fejerKernel_compl_le hh
  rw [← integral_add_compl hA hDi]
  have h1 : (a - m * h) * ∫ y in A, fejerKernel y ≤ ∫ y in A, D (x₀ + h - y) * fejerKernel y := by
    have h2 : (a - m * h) * ∫ y in A, fejerKernel y =
        ∫ y in A, ((a - m * h) * fejerKernel y + m * (y * fejerKernel y)) := by
      rw [integral_add (integrable_fejerKernel.integrableOn.const_mul _) hyA, integral_const_mul,
        integral_const_mul, hodd, mul_zero, add_zero]
    rw [h2]
    refine setIntegral_mono_on ((integrable_fejerKernel.integrableOn.const_mul _).add hyA)
      hDi.integrableOn hA fun y hy => ?_
    have h3 := hx (h - y) (by linarith [hy.2])
    rw [← add_sub_assoc] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 (fejerKernel_nonneg y)
    linarith
  have h2 : -η * ∫ y in Aᶜ, fejerKernel y ≤ ∫ y in Aᶜ, D (x₀ + h - y) * fejerKernel y := by
    rw [← integral_const_mul]
    refine setIntegral_mono (integrable_fejerKernel.integrableOn.const_mul _) hDi.integrableOn fun y => ?_
    exact mul_le_mul_of_nonneg_right (abs_le.1 (hη _)).1 (fejerKernel_nonneg y)
  rw [hsplit] at h1
  have h3 := mul_le_mul_of_nonneg_right hq ha
  linarith

/-- Esseen's inequality at the scale one. -/
theorem abs_sub_le_of_charFun_one {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {m : ℝ} (hm : 0 < m)
    (hlip : ∀ x y, x ≤ y → ν.real (Ioc x y) ≤ μ.real (Ioc x y) + m * (y - x))
    (hint : IntegrableOn (fun t => ‖charFun μ t - charFun ν t‖ / |t|) (Icc (-1) 1)) (x : ℝ) :
    |μ.real (Iic x) - ν.real (Iic x)| ≤
      Real.pi⁻¹ * (∫ t in Icc (-1 : ℝ) 1, ‖charFun μ t - charFun ν t‖ / |t|) + 24 * m / Real.pi := by
  have hpi := Real.pi_pos
  set J := ∫ t in Icc (-1 : ℝ) 1, ‖charFun μ t - charFun ν t‖ / |t|
  have hJ : 0 ≤ J := integral_nonneg fun t => by positivity
  set D : ℝ → ℝ := fun x => μ.real (Iic x) - ν.real (Iic x)
  -- the smoothed difference
  have hsmooth : ∀ x, |∫ y, D (x - y) * fejerKernel y| ≤ (2 * Real.pi)⁻¹ * J := by
    intro x
    set ψ : ℝ → ℂ := fun t => (charFun μ t - charFun ν t) * triangleKernel t
    have hF : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → Integrable (fun z => ∫ w, fejerKernel (z - w) ∂ρ) ∧
        Integrable (fun t => charFun ρ t * triangleKernel t) ∧
        Integrable (fun y => ρ.real (Iic (x - y)) * fejerKernel y) := fun ρ _ => by
      refine ⟨(integrable_fejerKernel_sub ρ).integral_prod_left, ?_, ?_⟩
      · exact integrable_triangleKernel.bdd_mul (c := ρ.real univ) continuous_charFun.aestronglyMeasurable
          (ae_of_all _ fun t => norm_charFun_le t)
      · have hmono : Monotone fun x => ρ.real (Iic x) := fun a b hab =>
          measureReal_mono (Iic_subset_Iic.2 hab)
        refine integrable_fejerKernel.bdd_mul (c := ρ.real univ)
          (hmono.measurable.comp (by fun_prop : Measurable fun y => x - y)).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_mono (subset_univ _)
    obtain ⟨a1, a2, a3⟩ := hF μ inferInstance
    obtain ⟨b1, b2, b3⟩ := hF ν inferInstance
    have hψ : Integrable ψ := (a2.sub b2).congr (ae_of_all _ fun t => by
      simp only [ψ, Pi.sub_apply]; ring)
    have hinv : ∀ z, fourierInversionIntegral ψ z = ((∫ w, fejerKernel (z - w) ∂μ) - ∫ w, fejerKernel (z - w) ∂ν : ℝ) :=
      fun z => by
      rw [Complex.ofReal_sub, integral_fejerKernel_sub, integral_fejerKernel_sub, fourierInversionIntegral_sub a2 b2]
      congr 1; funext t; simp only [ψ]; ring
    have hb : ∀ t, ‖ψ t‖ / |t| ≤
        (Icc (-1 : ℝ) 1).indicator (fun t => ‖charFun μ t - charFun ν t‖ / |t|) t := fun t => by
      by_cases ht : t ∈ Icc (-1 : ℝ) 1
      · rw [indicator_of_mem ht]
        simp only [ψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (triangleKernel_nonneg t)]
        gcongr
        exact mul_le_of_le_one_right (norm_nonneg _) (triangleKernel_le_one t)
      · rw [indicator_of_notMem ht]
        simp only [ψ]
        rw [triangleKernel_eq_zero (by by_contra! h; exact ht (abs_le.1 h.le))]; simp
    have hindi := (integrable_indicator_iff measurableSet_Icc).2 hint
    have hψ' : Integrable fun t => ψ t / (t * Complex.I) := by
      refine hindi.mono' (hψ.1.mul (Measurable.aestronglyMeasurable (by fun_prop :
        Measurable fun t : ℝ => ((t : ℂ) * Complex.I)⁻¹))) (ae_of_all _ fun t => ?_)
      have h1 : ‖ψ t / (t * Complex.I)‖ = ‖ψ t‖ / |t| := by
        rw [norm_div, norm_mul (t : ℂ), Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      exact hb t
    have hi : Integrable (fourierInversionIntegral ψ) := by
      rw [show fourierInversionIntegral ψ = _ from funext hinv]; exact (a1.sub b1).ofReal
    have h1 : ∫ y, D (x - y) * fejerKernel y =
        ∫ z in Iic x, ((∫ w, fejerKernel (z - w) ∂μ) - ∫ w, fejerKernel (z - w) ∂ν) := by
      rw [integral_sub a1.integrableOn b1.integrableOn, ← integral_Iic_fejerKernel, ← integral_Iic_fejerKernel,
        ← integral_sub a3 b3]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [D]; ring
    have h2 := norm_setIntegral_fourierInversionIntegral_le hψ hψ' hi x
    simp only [hinv] at h2
    rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, ← h1] at h2
    refine h2.trans ?_
    gcongr
    simp only [J]
    rw [← integral_indicator measurableSet_Icc]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) hindi (ae_of_all _ hb)
  have hDb : ∀ x, |D x| ≤ μ.real univ + ν.real univ := fun x => by
    have h1 := measureReal_mono (μ := μ) (subset_univ (Iic x))
    have h2 := measureReal_mono (μ := ν) (subset_univ (Iic x))
    have h3 : 0 ≤ μ.real (Iic x) := measureReal_nonneg
    have h4 : 0 ≤ ν.real (Iic x) := measureReal_nonneg
    exact abs_le.2 ⟨by simp only [D]; linarith, by simp only [D]; linarith⟩
  have hDm : Measurable D := by
    have h1 : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → Monotone fun x => ρ.real (Iic x) := fun ρ _ a b hab =>
      measureReal_mono (Iic_subset_Iic.2 hab)
    exact (h1 μ inferInstance).measurable.sub (h1 ν inferInstance).measurable
  have hDlip : ∀ x s, 0 ≤ s → D x - m * s ≤ D (x + s) := fun x s hs => by
    have h1 : ∀ ρ : Measure ℝ, IsFiniteMeasure ρ → ρ.real (Iic (x + s)) = ρ.real (Iic x) +
        ρ.real (Ioc x (x + s)) := fun ρ _ => by
      rw [← measureReal_union (by
        rw [Set.disjoint_left]; intro y hy hy'; exact absurd hy'.1 (not_lt.2 hy)) measurableSet_Ioc,
        Iic_union_Ioc_eq_Iic (by linarith)]
    have h2 := hlip x (x + s) (by linarith)
    simp only [D, h1 μ inferInstance, h1 ν inferInstance]
    linarith
  set η := ⨆ x, |D x|
  have hbdd : BddAbove (range fun x => |D x|) := ⟨_, by rintro _ ⟨x, rfl⟩; exact hDb x⟩
  have hη : ∀ x, |D x| ≤ η := fun x => le_ciSup hbdd x
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη 0)
  refine (hη x).trans ?_
  rcases hη0.eq_or_lt with h0 | hηpos
  · rw [← h0]; positivity
  set h := η / (2 * m)
  have hh : 0 < h := by positivity
  have hmh : m * h = η / 2 := by simp only [h]; field_simp
  suffices hs : ∀ ε > 0, ε < η / 2 → η / 2 - 12 * m / Real.pi - ε ≤ (2 * Real.pi)⁻¹ * J by
    have h1 : η / 2 - 12 * m / Real.pi ≤ (2 * Real.pi)⁻¹ * J := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have h2 := hs (min ε (η / 4)) (by positivity) ((min_le_right _ _).trans_lt (by linarith))
      linarith [min_le_left ε (η / 4)]
    calc η = 2 * (η / 2 - 12 * m / Real.pi) + 24 * m / Real.pi := by ring
      _ ≤ 2 * ((2 * Real.pi)⁻¹ * J) + 24 * m / Real.pi := by gcongr
      _ = _ := by field_simp
  intro ε hε hεη
  obtain ⟨x₀, hx₀⟩ := exists_lt_of_lt_ciSup (show η - ε < ⨆ x, |D x| by simp only [η] at *; linarith)
  have hconst : ∀ a, η - ε ≤ a → a ≤ η →
      η / 2 - 12 * m / Real.pi - ε ≤ a - m * h - 4 / (Real.pi * h) * (a - m * h + η) := fun a h1 h2 => by
    rw [hmh]
    have h3 : 4 / (Real.pi * h) * (a - η / 2 + η) ≤ 4 / (Real.pi * h) * (3 / 2 * η) := by
      gcongr; linarith
    have h4 : 4 / (Real.pi * h) * (3 / 2 * η) = 12 * m / Real.pi := by
      simp only [h]; field_simp; norm_num
    linarith
  rcases le_total 0 (D x₀) with hD0 | hD0
  · rw [abs_of_nonneg hD0] at hx₀
    have h1 := le_integral_mul_fejerKernel hDm (a := D x₀) (m := m) (x₀ := x₀) hη hh
      (by rw [hmh]; linarith) (fun s hs => hDlip x₀ s hs)
    exact (hconst _ hx₀.le ((le_abs_self _).trans (hη _))).trans
      (h1.trans ((le_abs_self _).trans (hsmooth _)))
  · rw [abs_of_nonpos hD0] at hx₀
    have h1 := le_integral_mul_fejerKernel (D := fun x => -D (-x)) (hDm.comp measurable_neg).neg
      (a := -D x₀) (m := m) (x₀ := -x₀) (fun x => by rw [abs_neg]; exact hη _) hh
      (by rw [hmh]; linarith) (fun s hs => by
        have := hDlip (x₀ - s) s hs
        rw [sub_add_cancel] at this
        rw [show -(-x₀ + s) = x₀ - s by ring]; linarith)
    have h2 : ∫ y, -D (-(-x₀ + h - y)) * fejerKernel y = -∫ y, D (x₀ - h - y) * fejerKernel y := by
      rw [← integral_neg_eq_self, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [fejerKernel_neg]
      rw [show -(-x₀ + h - -y) = x₀ - h - y by ring]; ring
    rw [h2] at h1
    exact (hconst _ hx₀.le ((neg_le_abs _).trans (hη _))).trans
      (h1.trans ((neg_le_abs _).trans (hsmooth _)))

/-- **Esseen's smoothing inequality**. -/
theorem abs_sub_le_of_charFun {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {m : ℝ}
    (hm : 0 < m) (hlip : ∀ x y, x ≤ y → ν.real (Ioc x y) ≤ μ.real (Ioc x y) + m * (y - x))
    {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t => ‖charFun μ t - charFun ν t‖ / |t|) (Icc (-T) T)) (x : ℝ) :
    |μ.real (Iic x) - ν.real (Iic x)| ≤
      Real.pi⁻¹ * (∫ t in Icc (-T) T, ‖charFun μ t - charFun ν t‖ / |t|) +
        24 * m / (Real.pi * T) := by
  set g : ℝ → ℝ := fun t => ‖charFun μ t - charFun ν t‖ / |t|
  have hM : Measurable fun x : ℝ => T * x := measurable_const_mul T
  have hIic : ∀ (ρ : Measure ℝ) (x : ℝ), (ρ.map (T * ·)).real (Iic (T * x)) = ρ.real (Iic x) :=
    fun ρ x => by
    rw [map_measureReal_apply hM measurableSet_Iic]
    congr 1; ext y; simp only [mem_preimage, mem_Iic]; exact mul_le_mul_iff_right₀ hT
  have hIoc : ∀ (ρ : Measure ℝ) (x y : ℝ),
      (ρ.map (T * ·)).real (Ioc x y) = ρ.real (Ioc (x / T) (y / T)) := fun ρ x y => by
    rw [map_measureReal_apply hM measurableSet_Ioc]
    congr 1; ext z; simp only [mem_preimage, mem_Ioc, div_lt_iff₀' hT, le_div_iff₀' hT]
  have hind : ∀ t, (Icc (-1 : ℝ) 1).indicator (fun t => ‖charFun (μ.map (T * ·)) t -
      charFun (ν.map (T * ·)) t‖ / |t|) t = T * (Icc (-T) T).indicator g (T * t) := fun t => by
    have h1 : T * t ∈ Icc (-T) T ↔ t ∈ Icc (-1 : ℝ) 1 := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    by_cases ht : t ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem ht, indicator_of_mem (h1.2 ht), charFun_map_mul, charFun_map_mul]
      simp only [g, abs_mul, abs_of_pos hT]
      field_simp
    · rw [indicator_of_notMem ht, indicator_of_notMem (h1.not.2 ht), mul_zero]
  have hgi := (integrable_indicator_iff measurableSet_Icc).2 hint
  have h := abs_sub_le_of_charFun_one (μ := μ.map (T * ·)) (ν := ν.map (T * ·)) (m := m / T)
    (by positivity) (fun x y hxy => by
      rw [hIoc, hIoc]
      have := hlip (x / T) (y / T) (by gcongr)
      calc _ ≤ _ := this
        _ = _ := by ring) (by
      rw [← integrable_indicator_iff measurableSet_Icc]
      refine ((hgi.comp_mul_left' hT.ne').const_mul T).congr (ae_of_all _ fun t => (hind t).symm)) (T * x)
  rw [hIic, hIic, ← integral_indicator measurableSet_Icc] at h
  simp only [hind] at h
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => (Icc (-T) T).indicator g t),
    abs_of_pos (inv_pos.2 hT), smul_eq_mul, ← mul_assoc T, mul_inv_cancel₀ hT.ne', one_mul,
    integral_indicator measurableSet_Icc] at h
  refine h.trans_eq ?_
  congr 1; field_simp

end NormalApproximation
