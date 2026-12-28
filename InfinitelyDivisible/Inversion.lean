/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Fourier inversion for probability laws

A finite measure on a finite-dimensional inner product space with an integrable characteristic
function has the continuous density `charFunDensity μ x = (2π)^(-d) ∫ exp(-i⟪x, t⟫) charFun μ t dt`.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory Module
open scoped RealInnerProductSpace ENNReal NNReal FourierTransform ContDiff

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The inversion integral `(2π)^(-d) ∫ exp(-i⟪x, t⟫) φ(t) dt`. -/
noncomputable def fourierInversionIntegral (φ : E → ℂ) (x : E) : ℂ :=
  ((2 * Real.pi) ^ finrank ℝ E : ℝ)⁻¹ • ∫ t, exp (-(⟪x, t⟫ * I)) * φ t

/-- The density obtained from the characteristic function by Fourier inversion. -/
noncomputable def charFunDensity (μ : Measure E) (x : E) : ℝ := (fourierInversionIntegral (charFun μ) x).re

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_exp_neg_inner_mul (x t : E) (z : ℂ) : ‖exp (-(⟪x, t⟫ * I)) * z‖ = ‖z‖ := by
  rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem integrable_exp_mul {φ : E → ℂ} (hφ : Integrable φ) (x : E) :
    Integrable fun t => exp (-(⟪x, t⟫ * I)) * φ t := by
  refine hφ.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hφ.1)
    (ae_of_all _ fun t => ?_)
  rw [norm_exp_neg_inner_mul]

theorem norm_fourierInversionIntegral_le (φ : E → ℂ) (x : E) :
    ‖fourierInversionIntegral φ x‖ ≤ ((2 * Real.pi) ^ finrank ℝ E)⁻¹ * ∫ t, ‖φ t‖ := by
  rw [fourierInversionIntegral, norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_exp_neg_inner_mul]

theorem fourierInversionIntegral_sub {φ ψ : E → ℂ} (hφ : Integrable φ) (hψ : Integrable ψ) (x : E) :
    fourierInversionIntegral φ x - fourierInversionIntegral ψ x = fourierInversionIntegral (fun t => φ t - ψ t) x := by
  simp only [fourierInversionIntegral, mul_sub]
  rw [integral_sub (integrable_exp_mul hφ x) (integrable_exp_mul hψ x), smul_sub]

theorem continuous_fourierInversionIntegral {φ : E → ℂ} (hφ : Integrable φ) : Continuous (fourierInversionIntegral φ) := by
  have h : Continuous fun x : E => ∫ t, exp (-(⟪x, t⟫ * I)) * φ t :=
    continuous_of_dominated (fun x => (integrable_exp_mul hφ x).1)
      (fun x => ae_of_all _ fun t => (norm_exp_neg_inner_mul x t _).le) hφ.norm
      (ae_of_all _ fun t => by fun_prop)
  exact h.const_smul ((2 * Real.pi) ^ finrank ℝ E : ℝ)⁻¹

/-- The inversion integral in terms of Mathlib's Fourier transform. -/
theorem fourier_comp_smul (φ : E → ℂ) (x : E) :
    𝓕 (fun w => φ ((2 * Real.pi) • w)) x = fourierInversionIntegral φ x := by
  have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure E))
    (fun t : E => exp (-(⟪x, t⟫ * I)) * φ t) (2 * Real.pi) (hR := by positivity)
  rw [Real.fourier_eq', fourierInversionIntegral, ← h]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul, inner_smul_right, real_inner_comm x w]
  congr 2; push_cast; ring

theorem integral_eq_fourier {μ : Measure E} [IsFiniteMeasure μ] {g : E → ℂ} (hc : Continuous g)
    (hi : Integrable g) (hg : Integrable (𝓕 g)) :
    ∫ x, g x ∂μ = ∫ w, 𝓕 g w * charFun μ ((2 * Real.pi) • w) := by
  have h1 : ∀ x, g x = ∫ w, 𝐞 ⟪w, x⟫ • 𝓕 g w := fun x => by
    rw [← Real.fourierInv_eq, hc.fourierInv_fourier_eq hi hg]
  generalize 𝓕 g = G at *
  have h3 : Integrable (fun p : E × E => G p.2) (μ.prod volume) := hg.comp_snd μ
  have h4 : Integrable (Function.uncurry fun x w : E => 𝐞 ⟪w, x⟫ • G w) (μ.prod volume) := by
    refine h3.norm.mono' ?_ (ae_of_all _ fun p => ?_)
    · refine AEStronglyMeasurable.fun_smul (Continuous.aestronglyMeasurable ?_) h3.1
      exact Real.continuous_fourierChar.comp (by fun_prop)
    · simp [Function.uncurry]
  rw [integral_congr_ae (ae_of_all _ h1), integral_integral_swap h4]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [charFun_apply, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_smul_right,
    real_inner_comm x w]
  rw [mul_comm]

theorem integral_fourier_mul {g h : E → ℂ} (hg : Integrable g) (hh : Integrable h) :
    ∫ w, 𝓕 g w * h w = ∫ x, g x * 𝓕 h x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
    (L := innerₗ E) Real.continuous_fourierChar continuous_inner hg hh

theorem integral_eq_fourierInversionIntegral {μ : Measure E} [IsFiniteMeasure μ] (hφ : Integrable (charFun μ))
    {g : E → ℂ} (hc : Continuous g) (hi : Integrable g) (hg : Integrable (𝓕 g)) :
    ∫ x, g x ∂μ = ∫ x, g x * fourierInversionIntegral (charFun μ) x := by
  have h4 : Integrable fun w : E => charFun μ ((2 * Real.pi) • w) :=
    hφ.comp_smul (by positivity)
  rw [integral_eq_fourier hc hi hg, integral_fourier_mul hi h4]
  simp only [fourier_comp_smul]

theorem integral_schwartz {μ : Measure E} [IsFiniteMeasure μ] (hφ : Integrable (charFun μ))
    (g : SchwartzMap E ℂ) : ∫ x, g x ∂μ = ∫ x, g x * fourierInversionIntegral (charFun μ) x := by
  refine integral_eq_fourierInversionIntegral hφ g.continuous g.integrable ?_
  rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).integrable

/-- The inversion integral of a characteristic function is real. -/
theorem fourierInversionIntegral_charFun (μ : Measure E) (x : E) :
    fourierInversionIntegral (charFun μ) x = charFunDensity μ x := by
  refine (Complex.conj_eq_iff_re.1 ?_).symm
  simp only [fourierInversionIntegral, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [map_mul, charFun_neg, ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_right, Complex.conj_conj]
  congr 2; push_cast; ring

theorem continuous_charFunDensity {μ : Measure E} (hφ : Integrable (charFun μ)) :
    Continuous (charFunDensity μ) := Complex.continuous_re.comp (continuous_fourierInversionIntegral hφ)

theorem abs_charFunDensity_le (μ : Measure E) (x : E) :
    |charFunDensity μ x| ≤ ((2 * Real.pi) ^ finrank ℝ E)⁻¹ * ∫ t, ‖charFun μ t‖ :=
  (Complex.abs_re_le_norm _).trans (norm_fourierInversionIntegral_le _ x)

theorem integral_contDiff {μ : Measure E} [IsFiniteMeasure μ] (hφ : Integrable (charFun μ))
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∫ x, g x ∂μ = ∫ x, g x * charFunDensity μ x := by
  have hc' : HasCompactSupport fun x => (g x : ℂ) := hc.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  have h := integral_schwartz hφ (hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg))
  have h1 : ∀ x, (hc'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)) x = (g x : ℂ) := fun _ => rfl
  simp only [h1, fourierInversionIntegral_charFun, ← Complex.ofReal_mul, integral_complex_ofReal] at h
  exact_mod_cast h

theorem measureReal_isOpen {μ : Measure E} [IsFiniteMeasure μ] (hφ : Integrable (charFun μ))
    {U : Set E} (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    μ.real U = ∫ x in U, charFunDensity μ x := by
  obtain ⟨f, hs, hf, hr⟩ := hU.exists_contDiff_support_eq (n := ⊤)
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hr ⟨x, rfl⟩).1
  let h : ℕ → E → ℝ := fun n x => Real.smoothTransition (n * f x)
  have h0 : ∀ n x, x ∉ U → h n x = 0 := fun n x hx => by
    have : f x = 0 := by rw [← hs] at hx; simpa using hx
    simp [h, this]
  have hd : ∀ n, ContDiff ℝ ∞ (h n) := fun n =>
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hf)
  have hc : ∀ n, HasCompactSupport (h n) := fun n =>
    HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure fun x hx => by
      by_contra hxU
      exact hx (h0 n x fun h' => hxU (subset_closure h'))
  have hlim : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (U.indicator (fun _ => (1 : ℝ)) x)) := fun x => by
    by_cases hx : x ∈ U
    · have hpos : 0 < f x := lt_of_le_of_ne (hf0 x) fun h' => by
        rw [← hs] at hx; exact hx h'.symm
      rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1]
        with n hn
      exact (Real.smoothTransition.one_of_one_le hn).symm
    · rw [indicator_of_notMem hx]
      exact tendsto_const_nhds.congr fun n => (h0 n x hx).symm
  have hle : ∀ n x, ‖h n x‖ ≤ U.indicator (fun _ => (1 : ℝ)) x := fun n x => by
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    · rw [indicator_of_notMem hx, h0 n x hx, norm_zero]
  have hUfin : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have l1 : Tendsto (fun n => ∫ x, h n x ∂μ) atTop (𝓝 (μ.real U)) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) _
      (fun n => (hd n).continuous.aestronglyMeasurable)
      ((integrable_const (1 : ℝ)).indicator hU.measurableSet) (fun n => ae_of_all _ (hle n))
      (ae_of_all _ hlim)
    rwa [integral_indicator_const _ hU.measurableSet, smul_eq_mul, mul_one] at this
  have l2 : Tendsto (fun n => ∫ x, h n x * charFunDensity μ x) atTop
      (𝓝 (∫ x in U, charFunDensity μ x)) := by
    set K := ((2 * Real.pi) ^ finrank ℝ E)⁻¹ * ∫ t, ‖charFun μ t‖
    rw [← integral_indicator hU.measurableSet]
    refine tendsto_integral_of_dominated_convergence (U.indicator fun _ => K)
      (fun n => ((hd n).continuous.mul (continuous_charFunDensity hφ)).aestronglyMeasurable)
      ((integrable_indicator_iff hU.measurableSet).2 (integrableOn_const hUfin))
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul]
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        have := hle n x
        rw [indicator_of_mem hx] at this
        calc _ ≤ 1 * K := mul_le_mul this (abs_charFunDensity_le μ x) (abs_nonneg _) zero_le_one
          _ = K := one_mul _
      · rw [indicator_of_notMem hx, h0 n x hx, norm_zero, zero_mul]
    · have := (hlim x).mul_const (charFunDensity μ x)
      by_cases hx : x ∈ U
      · simpa [indicator_of_mem hx] using this
      · simpa [indicator_of_notMem hx] using this
  refine tendsto_nhds_unique l1 (l2.congr fun n => (integral_contDiff hφ (hd n) (hc n)).symm)

theorem charFunDensity_nonneg {μ : Measure E} [IsFiniteMeasure μ] (hφ : Integrable (charFun μ))
    (x : E) : 0 ≤ charFunDensity μ x := by
  by_contra! hx
  have hc := continuous_charFunDensity hφ
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hc.continuousAt.eventually (gt_mem_nhds (show charFunDensity μ x < charFunDensity μ x / 2 by linarith)))
  have hfin : volume (Metric.ball x δ) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hpos : 0 < volume.real (Metric.ball x δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ hδ).ne' hfin
  have h1 := measureReal_isOpen hφ (Metric.isOpen_ball (x := x) (ε := δ)) Metric.isBounded_ball
  have h2 : ∫ y in Metric.ball x δ, charFunDensity μ y ≤
      volume.real (Metric.ball x δ) * (charFunDensity μ x / 2) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on ?_ (integrableOn_const hfin) measurableSet_ball
      fun y hy => (hball y hy).le
    exact ((integrableOn_const (C := ((2 * Real.pi) ^ finrank ℝ E)⁻¹ * ∫ t, ‖charFun μ t‖) hfin)).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun y => abs_charFunDensity_le μ y)
  have h3 : 0 ≤ μ.real (Metric.ball x δ) := measureReal_nonneg
  nlinarith [mul_neg_of_pos_of_neg hpos (show charFunDensity μ x / 2 < 0 by linarith)]

/-- **Fourier inversion**: a finite measure with an integrable characteristic function has the
continuous density given by the inversion integral. -/
theorem eq_withDensity_charFunDensity {μ : Measure E} [IsFiniteMeasure μ]
    (hφ : Integrable (charFun μ)) :
    μ = volume.withDensity fun x => ENNReal.ofReal (charFunDensity μ x) := by
  have hm : Measurable fun x => ENNReal.ofReal (charFunDensity μ x) :=
    (continuous_charFunDensity hφ).measurable.ennreal_ofReal
  have hb : ∀ U : Set E, IsOpen U → Bornology.IsBounded U →
      μ U = volume.withDensity (fun x => ENNReal.ofReal (charFunDensity μ x)) U := fun U hU hUb => by
    rw [withDensity_apply _ hU.measurableSet, ← ofReal_integral_eq_lintegral_ofReal ?_
      (ae_of_all _ (charFunDensity_nonneg hφ)), ← measureReal_isOpen hφ hU hUb, ofReal_measureReal]
    exact (integrableOn_const (C := ((2 * Real.pi) ^ finrank ℝ E)⁻¹ * ∫ t, ‖charFun μ t‖)
      hUb.measure_lt_top.ne).mono' (continuous_charFunDensity hφ).aestronglyMeasurable
      (ae_of_all _ fun y => abs_charFunDensity_le μ y)
  have ho : ∀ U : Set E, IsOpen U →
      μ U = volume.withDensity (fun x => ENNReal.ofReal (charFunDensity μ x)) U := fun U hU => by
    have hmono : Monotone fun n : ℕ => U ∩ Metric.ball (0 : E) n := fun m n hmn =>
      inter_subset_inter_right _ (Metric.ball_subset_ball (by exact_mod_cast hmn))
    have hUn : U = ⋃ n : ℕ, U ∩ Metric.ball (0 : E) n := by
      rw [← inter_iUnion, Metric.iUnion_ball_nat, inter_univ]
    rw [hUn, hmono.measure_iUnion, hmono.measure_iUnion]
    exact iSup_congr fun n => hb _ (hU.inter Metric.isOpen_ball)
      (Metric.isBounded_ball.subset inter_subset_right)
  exact ext_of_generate_finite _ (BorelSpace.measurable_eq (α := E)) isPiSystem_isOpen
    (fun U hU => ho U hU) (ho _ isOpen_univ)

end InfinitelyDivisible
