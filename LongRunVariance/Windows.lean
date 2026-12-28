/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Kernel
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Standard lag windows

`IsRegularLagWindow k ψ` strengthens `IsLagWindow k ψ`: the spectral density `ψ` is continuous, and its
rescalings `ψ (α * ξ)`, for `α` in a compact subset of `(0, ∞)`, have a common integrable bound. This is condition
(2.12) of de Jong and Davidson (2000), and what the results on data-dependent bandwidths use. A bound of order
`1 / (1 + ξ ^ 2)` for `ψ` is enough.

## Main results

* `isRegularLagWindow_bartlett`: the triangle `(1 - |x|)₊` has density `sinc (ξ / 2) ^ 2 / (2 π)`.
* `isRegularLagWindow_mixture`: mixtures of triangles of different widths, with signed weights.
* `isRegularLagWindow_of_deriv2`: every window `K |x|` supported in `[-1, 1]` with `K 0 = 1`, `K 1 = 0`, and `K'`
  continuous with an integrable derivative `K''` off a countable set. The derivative of `K` can be nonzero at
  `0` and at `1`.
* `exists_isRegularLagWindow_parzen` and `exists_isRegularLagWindow_tukeyHanning`: two instances.
* `isRegularLagWindow_quadraticSpectral`: the quadratic spectral window, whose support is unbounded.
* `IsRegularLagWindow.combine`, `IsRegularLagWindow.scale`: affine combinations and rescalings.
* `exists_isRegularLagWindow_flatTop`: the trapezoidal flat-top windows of Politis and Romano.

The truncated window, which is discontinuous, is not covered: its spectral density is not integrable.
-/

open MeasureTheory Filter Topology Set
open scoped FourierTransform

namespace LongRunVariance

/-- A window whose spectral density `ψ` is continuous and, for every compact set of bandwidth factors
`α ∈ (0, ∞)`, bounded by one integrable function together with its rescalings `ψ (α * ξ)`. A sufficient condition
is a bound of order `1 / (1 + ξ ^ 2)` (`IsRegularLagWindow.of_le_inv_one_add_sq`). -/
structure IsRegularLagWindow (k ψ : ℝ → ℝ) : Prop where
  continuous : Continuous ψ
  envelope : ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ, Integrable e ∧ ∀ α ∈ Icc a a⁻¹, ∀ ξ, |ψ (α * ξ)| ≤ e ξ
  eq_cosTransform : ∀ x, k x = cosTransform ψ x
  map_zero : k 0 = 1

theorem integrable_of_le_inv_one_add_sq {ψ : ℝ → ℝ} (hψ : Continuous ψ) {A : ℝ}
    (h : ∀ ξ, |ψ ξ| ≤ A * (1 + ξ ^ 2)⁻¹) : Integrable ψ :=
  (integrable_inv_one_add_sq.const_mul A).mono' hψ.aestronglyMeasurable (.of_forall h)

theorem IsRegularLagWindow.isLagWindow {k ψ : ℝ → ℝ} (h : IsRegularLagWindow k ψ) : IsLagWindow k ψ where
  integrable := by
    obtain ⟨e, he, h1⟩ := h.envelope 1 one_pos
    exact he.mono' h.continuous.aestronglyMeasurable (.of_forall fun ξ => by simpa using h1 1 (by simp) ξ)
  eq_cosTransform := h.eq_cosTransform
  map_zero := h.map_zero

/-- A continuous spectral density of order `1 / (1 + ξ ^ 2)` is enough. -/
theorem IsRegularLagWindow.of_le_inv_one_add_sq {k ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hle : ∃ A, ∀ ξ, |ψ ξ| ≤ A * (1 + ξ ^ 2)⁻¹) (hk : ∀ x, k x = cosTransform ψ x) (h0 : k 0 = 1) :
    IsRegularLagWindow k ψ := by
  obtain ⟨A, hA⟩ := hle
  have hA0 : 0 ≤ A := by simpa using (abs_nonneg _).trans (hA 0)
  refine ⟨hψ, fun a ha => ⟨fun ξ => A * (1 + (a * ξ) ^ 2)⁻¹,
    (integrable_inv_one_add_mul_sq ha.ne').const_mul _, fun α hα ξ => (hA _).trans ?_⟩, hk, h0⟩
  have : (a * ξ) ^ 2 ≤ (α * ξ) ^ 2 := by
    rw [mul_pow, mul_pow]; gcongr; exact hα.1
  beta_reduce
  gcongr

theorem IsRegularLagWindow.congr {k k' ψ : ℝ → ℝ} (h : IsRegularLagWindow k ψ) (hk : ∀ x, k' x = k x) :
    IsRegularLagWindow k' ψ := by
  rwa [show k' = k from funext hk]

/-! ### The triangle -/

/-- The spectral density of the triangle `(1 - |x|)₊`. -/
noncomputable def fejerDensity (ξ : ℝ) : ℝ := Real.sinc (ξ / 2) ^ 2 / (2 * Real.pi)

theorem continuous_fejerDensity : Continuous fejerDensity := by unfold fejerDensity; fun_prop

theorem fejerDensity_nonneg (ξ : ℝ) : 0 ≤ fejerDensity ξ := by unfold fejerDensity; positivity

theorem sinc_sq_mul_sq_le (x : ℝ) : Real.sinc x ^ 2 * x ^ 2 ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [Real.sinc_of_ne_zero hx, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
  exact Real.sin_sq_le_one x

theorem fejerDensity_le (ξ : ℝ) : fejerDensity ξ ≤ (1 + ξ ^ 2)⁻¹ := by
  have h1 := sinc_sq_mul_sq_le (ξ / 2)
  have h2 : Real.sinc (ξ / 2) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (Real.abs_sinc_le_one _)
  rw [fejerDensity, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three]

theorem integral_triangle_mul_exp {c : ℂ} (hc : c ≠ 0) :
    ∫ x : ℝ, Complex.exp (c * x) * ((max (1 - |x|) 0 : ℝ) : ℂ) =
      (Complex.exp c + Complex.exp (-c) - 2) / c ^ 2 := by
  have hcont : Continuous fun x : ℝ => Complex.exp (c * x) * ((max (1 - |x|) 0 : ℝ) : ℂ) := by fun_prop
  have h0 : ∫ x : ℝ, Complex.exp (c * x) * ((max (1 - |x|) 0 : ℝ) : ℂ) =
      ∫ x in (-1 : ℝ)..1, Complex.exp (c * x) * ((max (1 - |x|) 0 : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_indicator measurableSet_Ioc]
    congr 1; ext x
    by_cases hx : x ∈ Ioc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, max_eq_right, Complex.ofReal_zero, mul_zero]
      have : 1 ≤ |x| := by
        by_contra h; exact hx ⟨(abs_lt.1 (not_le.1 h)).1, (abs_lt.1 (not_le.1 h)).2.le⟩
      linarith
  have e (x : ℝ) : HasDerivAt (fun x : ℝ => Complex.exp (c * x)) (Complex.exp (c * x) * c) x := by
    simpa using ((hasDerivAt_id (x : ℂ)).const_mul c).cexp.comp_ofReal
  have i (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := (hasDerivAt_id (x : ℂ)).comp_ofReal
  have h1 : ∫ x in (-1 : ℝ)..0, Complex.exp (c * x) * ((max (1 - |x|) 0 : ℝ) : ℂ) =
      (1 / c - 1 / c ^ 2) + Complex.exp (-c) / c ^ 2 := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => Complex.exp (c * x) * (1 + x)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => ((1 + x) / c - 1 / c ^ 2) * Complex.exp (c * x))]
    · simp; ring
    · intro x _
      convert ((((i x).const_add 1).div_const c).sub_const (1 / c ^ 2)).mul (e x) using 1
      field_simp; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have : max (1 - |x|) 0 = 1 + x := by
        rw [abs_of_nonpos hx.2, max_eq_left] <;> linarith [hx.1]
      simp [this]
  have h2 : ∫ x in (0 : ℝ)..1, Complex.exp (c * x) * ((max (1 - |x|) 0 : ℝ) : ℂ) =
      Complex.exp c / c ^ 2 - (1 / c + 1 / c ^ 2) := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => Complex.exp (c * x) * (1 - x)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ => ((1 - x) / c + 1 / c ^ 2) * Complex.exp (c * x))]
    · simp; ring
    · intro x _
      convert ((((i x).const_sub 1).div_const c).add_const (1 / c ^ 2)).mul (e x) using 1
      field_simp; ring
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro x hx
      rw [uIcc_of_le (by norm_num)] at hx
      have : max (1 - |x|) 0 = 1 - x := by
        rw [abs_of_nonneg hx.1, max_eq_left]; linarith [hx.2]
      simp [this]
  rw [h0, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), h1, h2]
  ring

theorem fourier_triangle {v : ℝ} (hv : v ≠ 0) :
    𝓕 (fun x : ℝ => ((max (1 - |x|) 0 : ℝ) : ℂ)) v = ((Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) := by
  have hpv : Real.pi * v ≠ 0 := mul_ne_zero Real.pi_ne_zero hv
  have hc : (-(2 * (Real.pi * v : ℝ) : ℂ) * Complex.I) ≠ 0 := by
    simp only [neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, or_false,
      OfNat.ofNat_ne_zero, false_or]
    exact_mod_cast hpv
  rw [Real.fourier_real_eq_integral_exp_smul]
  have : ∀ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * v) * Complex.I) • ((max (1 - |x|) 0 : ℝ) : ℂ) =
      Complex.exp ((-(2 * (Real.pi * v : ℝ) : ℂ) * Complex.I) * x) * ((max (1 - |x|) 0 : ℝ) : ℂ) := by
    intro x; rw [smul_eq_mul]; congr 2; push_cast; ring
  simp_rw [this]
  rw [integral_triangle_mul_exp hc, Real.sinc_of_ne_zero hpv]
  have h1 : Complex.exp (-(2 * (Real.pi * v : ℝ) : ℂ) * Complex.I) +
      Complex.exp (-(-(2 * (Real.pi * v : ℝ) : ℂ) * Complex.I)) = 2 * Complex.cos (2 * (Real.pi * v : ℝ)) := by
    rw [Complex.two_cos]; ring_nf
  have h2 : ((Real.pi * v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpv
  rw [h1, Complex.cos_two_mul, Complex.cos_sq', mul_pow, Complex.I_sq, Complex.ofReal_pow,
    Complex.ofReal_div, Complex.ofReal_sin]
  field_simp
  ring

theorem cosTransform_fejerDensity (x : ℝ) : cosTransform fejerDensity x = max (1 - |x|) 0 := by
  set F : ℝ → ℂ := fun x => ((max (1 - |x|) 0 : ℝ) : ℂ) with hF
  have hint : Integrable fun v : ℝ => Real.sinc (Real.pi * v) ^ 2 := by
    have h := (integrable_of_le_inv_one_add_sq continuous_fejerDensity (A := 1) fun ξ => by
      rw [abs_of_nonneg (fejerDensity_nonneg ξ), one_mul]; exact fejerDensity_le ξ)
    have h2 := (Integrable.comp_mul_left' h (R := 2 * Real.pi) (by positivity)).const_mul (2 * Real.pi)
    refine h2.congr (.of_forall fun v => ?_)
    simp only [fejerDensity]
    rw [mul_div_cancel₀ _ (by positivity)]; congr 2; ring
  have hae : 𝓕 F =ᵐ[volume] fun v => ((Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with v hv
    exact fourier_triangle hv
  have hFc : Continuous F := by fun_prop
  have hFi : Integrable F := by
    refine hFc.integrable_of_hasCompactSupport (.of_support_subset_isCompact (isCompact_Icc (a := -1) (b := 1)) ?_)
    intro y hy
    by_contra h
    refine hy ?_
    have : 1 ≤ |y| := by
      by_contra h'; exact h ⟨(abs_lt.1 (not_le.1 h')).1.le, (abs_lt.1 (not_le.1 h')).2.le⟩
    simp only [hF]
    rw [max_eq_right (by linarith), Complex.ofReal_zero]
  have hinv := congrFun (hFc.fourierInv_fourier_eq hFi (hint.ofReal.congr hae.symm)) x
  rw [Real.fourierInv_eq'] at hinv
  have h1 : ∫ v : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ v x) * Complex.I) • 𝓕 F v =
      ∫ v : ℝ, Complex.exp (↑(2 * Real.pi * v * x) * Complex.I) * ((Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with v hv
    rw [hv, smul_eq_mul]
    simp only [RCLike.inner_apply, conj_trivial]
    congr 3; ring_nf
  have hint2 : Integrable fun v : ℝ =>
      Complex.exp (↑(2 * Real.pi * v * x) * Complex.I) * ((Real.sinc (Real.pi * v) ^ 2 : ℝ) : ℂ) := by
    refine hint.ofReal.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun v => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [h1] at hinv
  have h2 := congrArg Complex.re hinv
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint2] at h2
  simp only [Complex.reCLM_apply, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, hF,
    Complex.ofReal_re] at h2
  rw [← h2, cosTransform]
  have h3 := Measure.integral_comp_mul_left (fun ξ => Real.cos (x * ξ) * fejerDensity ξ) (2 * Real.pi)
  rw [smul_eq_mul, abs_of_pos (by positivity), eq_comm, inv_mul_eq_iff_eq_mul₀ (by positivity),
    ← integral_const_mul] at h3
  rw [h3]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [fejerDensity]
  rw [show 2 * Real.pi * v / 2 = Real.pi * v by ring, show x * (2 * Real.pi * v) = 2 * Real.pi * v * x by ring]
  field_simp

/-- **The Bartlett (Newey-West) window.** -/
theorem isRegularLagWindow_bartlett : IsRegularLagWindow (fun x => max (1 - |x|) 0) fejerDensity :=
  .of_le_inv_one_add_sq continuous_fejerDensity ⟨1, fun ξ => by
    rw [abs_of_nonneg (fejerDensity_nonneg ξ), one_mul]; exact fejerDensity_le ξ⟩
    (fun x => (cosTransform_fejerDensity x).symm) (by simp)

/-! ### Mixtures of triangles -/

theorem sq_mul_fejerDensity_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ξ : ℝ) :
    u ^ 2 * fejerDensity (u * ξ) ≤ (1 + ξ ^ 2)⁻¹ := by
  refine (mul_le_mul_of_nonneg_left (fejerDensity_le _) (sq_nonneg u)).trans ?_
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith [pow_le_one₀ hu0 hu1 (n := 2)]

theorem cosTransform_sq_mul_fejerDensity {u : ℝ} (hu : 0 < u) (x : ℝ) :
    cosTransform (fun ξ => u ^ 2 * fejerDensity (u * ξ)) x = max (u - |x|) 0 := by
  have h := (isRegularLagWindow_bartlett.isLagWindow.scale hu).eq_cosTransform x
  have h2 : cosTransform (fun ξ => u ^ 2 * fejerDensity (u * ξ)) x =
      u * cosTransform (fun ξ => u * fejerDensity (u * ξ)) x := by
    rw [cosTransform, cosTransform, ← integral_const_mul]
    congr 1; ext ξ; ring
  rw [h2, ← h, abs_div, abs_of_pos hu, mul_max_of_nonneg _ _ hu.le, mul_zero, mul_sub, mul_one,
    mul_div_cancel₀ _ hu.ne']

/-- **Mixtures of triangles**, with signed weights: `q u` for the width `u ∈ (0, 1]`, and `b` for the
width one. -/
theorem isRegularLagWindow_mixture {q : ℝ → ℝ} (hq : IntegrableOn q (Ioc 0 1)) {b : ℝ} {k : ℝ → ℝ}
    (hk : ∀ x, k x = (∫ u in Ioc (0 : ℝ) 1, q u * max (u - |x|) 0) + b * max (1 - |x|) 0) (hk0 : k 0 = 1) :
    IsRegularLagWindow k fun ξ =>
      (∫ u in Ioc (0 : ℝ) 1, q u * (u ^ 2 * fejerDensity (u * ξ))) + b * fejerDensity ξ := by
  have hb : ∀ ξ, ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) 1),
      ‖q u * (u ^ 2 * fejerDensity (u * ξ))‖ ≤ |q u| * (1 + ξ ^ 2)⁻¹ := fun ξ => by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg u) (fejerDensity_nonneg _))]
    exact mul_le_mul_of_nonneg_left (sq_mul_fejerDensity_le hu.1.le hu.2 ξ) (abs_nonneg _)
  have hcF : Continuous fun p : ℝ × ℝ => p.1 ^ 2 * fejerDensity (p.1 * p.2) := by
    have := continuous_fejerDensity
    fun_prop
  have hm : ∀ ξ, AEStronglyMeasurable (fun u => q u * (u ^ 2 * fejerDensity (u * ξ)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := fun ξ =>
    hq.aestronglyMeasurable.mul
      (hcF.comp (Continuous.prodMk continuous_id continuous_const)).aestronglyMeasurable
  have hc : Continuous fun ξ => ∫ u in Ioc (0 : ℝ) 1, q u * (u ^ 2 * fejerDensity (u * ξ)) := by
    refine continuous_of_dominated (bound := fun u => |q u|) hm (fun ξ => ?_) hq.abs
      (.of_forall fun u => ?_)
    · filter_upwards [hb ξ] with u hu
      refine hu.trans (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ ?_))
      nlinarith [sq_nonneg ξ]
    · exact continuous_const.mul (hcF.comp (Continuous.prodMk continuous_const continuous_id))
  have hle : ∀ ξ, |∫ u in Ioc (0 : ℝ) 1, q u * (u ^ 2 * fejerDensity (u * ξ))| ≤
      (∫ u in Ioc (0 : ℝ) 1, |q u|) * (1 + ξ ^ 2)⁻¹ := fun ξ => by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hq.abs.mul_const _) (hb ξ)
  refine .of_le_inv_one_add_sq (hc.add (continuous_const.mul continuous_fejerDensity))
    ⟨(∫ u in Ioc (0 : ℝ) 1, |q u|) + |b|, fun ξ => ?_⟩ (fun x => ?_) hk0
  · rw [add_mul]
    refine (abs_add_le _ _).trans (add_le_add (hle ξ) ?_)
    rw [abs_mul, abs_of_nonneg (fejerDensity_nonneg ξ)]
    exact mul_le_mul_of_nonneg_left (fejerDensity_le ξ) (abs_nonneg _)
  · have i1 := integrable_cos_mul (integrable_of_le_inv_one_add_sq hc hle) x
    have i2 := (integrable_cos_mul isRegularLagWindow_bartlett.isLagWindow.integrable x).const_mul b
    have hprod : Integrable (Function.uncurry fun ξ u : ℝ =>
        Real.cos (x * ξ) * (q u * (u ^ 2 * fejerDensity (u * ξ))))
        (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
      refine (integrable_inv_one_add_sq.mul_prod hq.abs).mono' ?_ ?_
      · refine AEStronglyMeasurable.mul ?_ (AEStronglyMeasurable.mul ?_ ?_)
        · exact Continuous.aestronglyMeasurable (by fun_prop)
        · exact hq.aestronglyMeasurable.comp_snd
        · exact (hcF.comp continuous_swap).aestronglyMeasurable
      · have : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioc (0 : ℝ) 1))), p.2 ∈ Ioc (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [this] with p hp
        simp only [Function.uncurry]
        rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sq_nonneg p.2) (fejerDensity_nonneg _)), mul_comm (_⁻¹)]
        exact (mul_le_of_le_one_left (by positivity [fejerDensity_nonneg (p.2 * p.1)])
          (Real.abs_cos_le_one _)).trans
          (mul_le_mul_of_nonneg_left (sq_mul_fejerDensity_le hp.1.le hp.2 _) (abs_nonneg _))
    rw [hk x, cosTransform]
    simp_rw [mul_add, mul_left_comm (Real.cos _) b]
    rw [integral_add i1 i2, integral_const_mul]
    congr 1
    · simp_rw [← integral_const_mul]
      rw [integral_integral_swap hprod]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [← cosTransform_sq_mul_fejerDensity hu.1 x, cosTransform, ← integral_const_mul]
      congr 1; ext ξ; ring
    · rw [← cosTransform_fejerDensity x, cosTransform]

/-- **Smooth windows on `[-1, 1]`.** -/
theorem isRegularLagWindow_of_deriv2 {K K' K'' : ℝ → ℝ} {s : Set ℝ} (hs : s.Countable)
    (hK : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt K (K' x) x) (hKc : ContinuousOn K (Icc 0 1))
    (hK'c : ContinuousOn K' (Icc 0 1)) (hK' : ∀ x ∈ Ioo (0 : ℝ) 1 \ s, HasDerivAt K' (K'' x) x)
    (hK'' : IntervalIntegrable K'' volume 0 1) (h0 : K 0 = 1) (h1 : K 1 = 0) :
    IsRegularLagWindow (fun x => if |x| ≤ 1 then K |x| else 0) fun ξ =>
      (∫ u in Ioc (0 : ℝ) 1, K'' u * (u ^ 2 * fejerDensity (u * ξ))) + -K' 1 * fejerDensity ξ := by
  refine isRegularLagWindow_mixture ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hK'')
    (fun x => ?_) (by simp [h0])
  split_ifs with hx
  · have ha := abs_nonneg x
    set a := |x|
    have hi : IntervalIntegrable (fun u => (u - a) * K'' u) volume a 1 :=
      (hK''.mono_set (by rw [uIcc_of_le hx, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ha)).continuousOn_mul
        (Continuous.continuousOn (by fun_prop))
    have h2 := integral_eq_of_hasDerivAt_off_countable_of_le (fun u => (u - a) * K' u - K u)
      (fun u => (u - a) * K'' u) hx hs
      (((continuousOn_id.sub continuousOn_const).mul (hK'c.mono (Icc_subset_Icc_left ha))).sub
        (hKc.mono (Icc_subset_Icc_left ha)))
      (fun u hu => by
        have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt hu.1.1, hu.1.2⟩
        refine (((hasDerivAt_id' u |>.sub_const a).fun_mul (hK' u ⟨hu', hu.2⟩)).fun_sub
          (hK u hu')).congr_deriv ?_
        ring) hi
    have h3 : ∫ u in Ioc (0 : ℝ) 1, K'' u * max (u - a) 0 = ∫ u in a..1, (u - a) * K'' u := by
      rw [intervalIntegral.integral_of_le hx, ← integral_indicator measurableSet_Ioc,
        ← integral_indicator measurableSet_Ioc]
      congr 1; ext u
      by_cases hu : u ∈ Ioc a 1
      · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ Ioc (0 : ℝ) 1 from ⟨ha.trans_lt hu.1, hu.2⟩),
          max_eq_left (by linarith [hu.1])]
        ring
      · rw [indicator_of_notMem hu]
        by_cases hu' : u ∈ Ioc (0 : ℝ) 1
        · rw [indicator_of_mem hu', max_eq_right, mul_zero]
          by_contra h; exact hu ⟨by linarith, hu'.2⟩
        · rw [indicator_of_notMem hu']
    rw [h3, h2, h1, max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith : 1 - |x| ≤ 0), mul_zero, add_zero, eq_comm]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    rw [max_eq_right (by linarith [hu.2]), mul_zero]

/-- **The Tukey-Hanning window.** -/
theorem exists_isRegularLagWindow_tukeyHanning :
    ∃ ψ, IsRegularLagWindow (fun x => if |x| ≤ 1 then (1 + Real.cos (Real.pi * |x|)) / 2 else 0) ψ := by
  have h1 (x : ℝ) : HasDerivAt (fun x => Real.pi * x) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  refine ⟨_, isRegularLagWindow_of_deriv2 (K := fun x => (1 + Real.cos (Real.pi * x)) / 2)
    (K' := fun x => -Real.sin (Real.pi * x) * Real.pi / 2)
    (K'' := fun x => -(Real.cos (Real.pi * x) * Real.pi) * Real.pi / 2) countable_empty
    (fun x _ => ((h1 x).cos.const_add 1).div_const 2) (by fun_prop) (by fun_prop)
    (fun x _ => ((h1 x).sin.neg.mul_const Real.pi).div_const 2)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (by norm_num) (by norm_num)⟩

theorem hasDerivAt_max_pow (n : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ => max (1 - 2 * x) 0 ^ (n + 2))
    (-2 * (n + 2) * max (1 - 2 * x) 0 ^ (n + 1)) x := by
  have hl : HasDerivAt (fun x : ℝ => (1 - 2 * x) ^ (n + 2)) (-2 * (n + 2) * (1 - 2 * x) ^ (n + 1)) x := by
    refine ((((hasDerivAt_id' x).const_mul 2).const_sub 1).fun_pow (n + 2)).congr_deriv ?_
    rw [show n + 2 - 1 = n + 1 from rfl]
    push_cast; ring
  have hc : ContinuousAt (fun x : ℝ => 1 - 2 * x) x := Continuous.continuousAt (by fun_prop)
  rcases lt_trichotomy (1 - 2 * x) 0 with h | h | h
  · rw [max_eq_right h.le, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    rw [max_eq_right (le_of_lt hy), zero_pow (by omega)]
  · rw [h, max_self, zero_pow (by omega), mul_zero]
    rw [h, zero_pow (by omega), mul_zero] at hl
    rw [hasDerivAt_iff_isLittleO] at hl ⊢
    refine (Asymptotics.IsBigO.of_bound 1 (.of_forall fun y => ?_)).trans_isLittleO hl
    simp only [h, max_self, smul_zero, sub_zero, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
      and_false, not_false_eq_true, zero_pow, one_mul, norm_pow]
    gcongr
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  · rw [max_eq_left h.le]
    refine hl.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    rw [max_eq_left (le_of_lt hy)]

theorem hasDerivAt_one_sub_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (1 - x) ^ (n + 2)) (-(n + 2) * (1 - x) ^ (n + 1)) x := by
  refine (((hasDerivAt_id' x).const_sub 1).fun_pow (n + 2)).congr_deriv ?_
  rw [show n + 2 - 1 = n + 1 from rfl]
  push_cast; ring

/-- **The Parzen window**, `1 - 6 x ^ 2 + 6 |x| ^ 3` for `|x| ≤ 1 / 2` and `2 (1 - |x|) ^ 3` for
`1 / 2 ≤ |x| ≤ 1`. -/
theorem exists_isRegularLagWindow_parzen :
    ∃ ψ, IsRegularLagWindow (fun x => if |x| ≤ 1 then
      (if |x| ≤ 1 / 2 then 1 - 6 * |x| ^ 2 + 6 * |x| ^ 3 else 2 * (1 - |x|) ^ 3) else 0) ψ := by
  have h1 (x : ℝ) : HasDerivAt (fun x : ℝ => 2 * (1 - x) ^ 3 - max (1 - 2 * x) 0 ^ 3)
      (-6 * (1 - x) ^ 2 + 6 * max (1 - 2 * x) 0 ^ 2) x := by
    have e1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) _ x := hasDerivAt_one_sub_pow 1 x
    have e2 : HasDerivAt (fun x : ℝ => max (1 - 2 * x) 0 ^ 3) _ x := hasDerivAt_max_pow 1 x
    refine ((e1.const_mul 2).fun_sub e2).congr_deriv ?_
    push_cast; ring
  have h2 (x : ℝ) : HasDerivAt (fun x : ℝ => -6 * (1 - x) ^ 2 + 6 * max (1 - 2 * x) 0 ^ 2)
      (12 * (1 - x) - 24 * max (1 - 2 * x) 0) x := by
    have e1 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) _ x := hasDerivAt_one_sub_pow 0 x
    have e2 : HasDerivAt (fun x : ℝ => max (1 - 2 * x) 0 ^ 2) _ x := hasDerivAt_max_pow 0 x
    refine ((e1.const_mul (-6)).fun_add (e2.const_mul 6)).congr_deriv ?_
    push_cast; ring
  have h := isRegularLagWindow_of_deriv2 (K := fun x => 2 * (1 - x) ^ 3 - max (1 - 2 * x) 0 ^ 3)
    (K' := fun x => -6 * (1 - x) ^ 2 + 6 * max (1 - 2 * x) 0 ^ 2)
    (K'' := fun x => 12 * (1 - x) - 24 * max (1 - 2 * x) 0) countable_empty
    (fun x _ => h1 x) (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    (fun x _ => h2 x)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (by norm_num) (by norm_num)
  refine ⟨_, h.congr fun x => ?_⟩
  split_ifs with h3 h4
  · rw [max_eq_left (by linarith)]; ring
  · rw [max_eq_right (by linarith)]; ring
  · rfl

/-! ### The quadratic spectral window -/

/-- The spectral density `3 / (4 a) * (1 - (ξ / a) ^ 2)₊`. -/
noncomputable def epanechnikovDensity (a ξ : ℝ) : ℝ := 3 / (4 * a) * max (1 - (ξ / a) ^ 2) 0

/-- **The quadratic spectral window**, with cutoff frequency `a`. The usual normalization is
`a = 6 π / 5`. -/
theorem isRegularLagWindow_quadraticSpectral {a : ℝ} (ha : 0 < a) :
    IsRegularLagWindow (fun x => if x = 0 then 1 else
      3 / (a * x) ^ 2 * (Real.sin (a * x) / (a * x) - Real.cos (a * x))) (epanechnikovDensity a) := by
  have hc : Continuous (epanechnikovDensity a) := by unfold epanechnikovDensity; fun_prop
  have hnn : ∀ ξ, 0 ≤ epanechnikovDensity a ξ := fun ξ =>
    mul_nonneg (by positivity) (le_max_right _ _)
  have hout : ∀ ξ, ξ ∉ Ioc (-a) a → epanechnikovDensity a ξ = 0 := by
    intro ξ hξ
    have h1 : a ≤ |ξ| := by
      by_contra h; exact hξ ⟨(abs_lt.1 (not_le.1 h)).1, (abs_lt.1 (not_le.1 h)).2.le⟩
    have h2 : 1 ≤ (ξ / a) ^ 2 := by
      rw [div_pow, ← sq_abs ξ, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le h1 2
    rw [epanechnikovDensity, max_eq_right (by linarith), mul_zero]
  have hin : ∀ ξ ∈ Icc (-a) a, epanechnikovDensity a ξ = 3 / (4 * a) * (1 - (ξ / a) ^ 2) := by
    intro ξ hξ
    have h2 : (ξ / a) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; exact sq_le_sq' hξ.1 hξ.2
    rw [epanechnikovDensity, max_eq_left (by linarith)]
  have hred : ∀ x, cosTransform (epanechnikovDensity a) x =
      ∫ ξ in (-a)..a, Real.cos (x * ξ) * (3 / (4 * a) * (1 - (ξ / a) ^ 2)) := by
    intro x
    rw [← intervalIntegral.integral_congr (f := fun ξ => Real.cos (x * ξ) * epanechnikovDensity a ξ)
        fun ξ hξ => by
          beta_reduce
          rw [hin ξ (by rwa [uIcc_of_le (by linarith)] at hξ)],
      intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc, cosTransform]
    congr 1; ext ξ
    by_cases hξ : ξ ∈ Ioc (-a) a
    · rw [indicator_of_mem hξ]
    · rw [indicator_of_notMem hξ, hout ξ hξ, mul_zero]
  refine .of_le_inv_one_add_sq hc ⟨3 / (4 * a) * (1 + a ^ 2), fun ξ => ?_⟩ (fun x => ?_) (by simp)
  · rw [abs_of_nonneg (hnn ξ), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    by_cases hξ : ξ ∈ Ioc (-a) a
    · rw [epanechnikovDensity, mul_assoc]
      have h1 : max (1 - (ξ / a) ^ 2) 0 ≤ 1 := max_le (by nlinarith [sq_nonneg (ξ / a)]) zero_le_one
      have h2 : ξ ^ 2 ≤ a ^ 2 := sq_le_sq' hξ.1.le hξ.2
      gcongr
      nlinarith [le_max_right (1 - (ξ / a) ^ 2) 0]
    · rw [hout ξ hξ, zero_mul]; positivity
  · rw [hred]
    split_ifs with hx
    · subst hx
      simp only [zero_mul, Real.cos_zero, one_mul]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ξ => 3 / (4 * a) * (ξ - ξ ^ 3 / (3 * a ^ 2)))]
      · field_simp; ring
      · intro ξ _
        refine (((hasDerivAt_id' ξ).fun_sub (((hasDerivAt_id' ξ).fun_pow 3).div_const
          (3 * a ^ 2))).const_mul (3 / (4 * a))).congr_deriv ?_
        norm_num; field_simp; simp
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · have hl (ξ : ℝ) : HasDerivAt (fun ξ => x * ξ) x ξ := by
        simpa using (hasDerivAt_id ξ).const_mul x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ξ => 3 / (4 * a) * ((1 - (ξ / a) ^ 2) * (Real.sin (x * ξ) / x) -
          2 * ξ / a ^ 2 * (Real.cos (x * ξ) / x ^ 2) + 2 / a ^ 2 * (Real.sin (x * ξ) / x ^ 3)))]
      · simp only [mul_neg, Real.sin_neg, Real.cos_neg, mul_comm x a]
        field_simp; ring
      · intro ξ _
        refine (((((((hasDerivAt_id' ξ).div_const a).fun_pow 2).const_sub 1).fun_mul
          ((hl ξ).sin.div_const x)).fun_sub ((((hasDerivAt_id' ξ).const_mul 2).div_const (a ^ 2)).fun_mul
          ((hl ξ).cos.div_const (x ^ 2)))).fun_add
          (((hl ξ).sin.div_const (x ^ 3)).const_mul (2 / a ^ 2))).const_mul (3 / (4 * a))
          |>.congr_deriv ?_
        norm_num; field_simp; ring
      · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-! ### Flat-top windows -/

/-- Affine combinations of regular windows are regular windows. -/
theorem IsRegularLagWindow.combine {k₁ ψ₁ k₂ ψ₂ : ℝ → ℝ} (h₁ : IsRegularLagWindow k₁ ψ₁)
    (h₂ : IsRegularLagWindow k₂ ψ₂) (a : ℝ) :
    IsRegularLagWindow (fun x => a * k₁ x + (1 - a) * k₂ x) fun ξ => a * ψ₁ ξ + (1 - a) * ψ₂ ξ where
  continuous := (h₁.continuous.const_mul a).add (h₂.continuous.const_mul _)
  envelope a' ha' := by
    obtain ⟨e₁, hi₁, he₁⟩ := h₁.envelope a' ha'
    obtain ⟨e₂, hi₂, he₂⟩ := h₂.envelope a' ha'
    refine ⟨fun ξ => |a| * e₁ ξ + |1 - a| * e₂ ξ, (hi₁.const_mul _).add (hi₂.const_mul _), fun α hα ξ =>
      (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (he₁ α hα ξ) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (he₂ α hα ξ) (abs_nonneg _))
  eq_cosTransform x := by
    rw [h₁.eq_cosTransform, h₂.eq_cosTransform]
    simp only [cosTransform]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((integrable_cos_mul h₁.isLagWindow.integrable x).const_mul a)
      ((integrable_cos_mul h₂.isLagWindow.integrable x).const_mul _)]
    exact integral_congr_ae (.of_forall fun ξ => by beta_reduce; ring)
  map_zero := by simp [h₁.map_zero, h₂.map_zero]

/-- Rescaling a regular window gives a regular window. -/
theorem IsRegularLagWindow.scale {k ψ : ℝ → ℝ} (h : IsRegularLagWindow k ψ) {a : ℝ} (ha : 0 < a) :
    IsRegularLagWindow (fun x => k (x / a)) fun ξ => a * ψ (a * ξ) where
  continuous := by have := h.continuous; fun_prop
  envelope b hb := by
    obtain ⟨e, hi, he⟩ := h.envelope (min (a * b) (b / a)) (lt_min (by positivity) (by positivity))
    refine ⟨fun ξ => a * e ξ, hi.const_mul _, fun α hα ξ => ?_⟩
    rw [abs_mul, abs_of_pos ha, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (he (a * α) ⟨(min_le_left _ _).trans ?_, ?_⟩ ξ) ha.le
    · exact mul_le_mul_of_nonneg_left hα.1 ha.le
    · calc a * α ≤ a * b⁻¹ := mul_le_mul_of_nonneg_left hα.2 ha.le
        _ = (b / a)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := inv_anti₀ (lt_min (by positivity) (by positivity)) (min_le_right _ _)
  eq_cosTransform := (h.isLagWindow.scale ha).eq_cosTransform
  map_zero := by simp [h.map_zero]

/-- **The trapezoidal flat-top window** of Politis and Romano: `1` up to `u`, then linear down to `0` at
`1`. It is outside the scope of `isRegularLagWindow_of_deriv2`, whose `K'` must be continuous, and of
`isRegularLagWindow_mixture`, which allows a point mass only at width one. -/
theorem exists_isRegularLagWindow_flatTop {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∃ ψ, IsRegularLagWindow (fun x => if |x| ≤ u then 1 else max ((1 - |x|) / (1 - u)) 0) ψ := by
  refine ⟨_, (isRegularLagWindow_bartlett.combine (isRegularLagWindow_bartlett.scale hu0) (1 / (1 - u))).congr fun x => ?_⟩
  have h1 : 0 < 1 - u := by linarith
  rw [abs_div, abs_of_pos hu0]
  split_ifs with h
  · rw [max_eq_left (by linarith), max_eq_left (by rw [sub_nonneg, div_le_one hu0]; exact h)]
    field_simp; ring
  · rw [max_eq_right (a := 1 - |x| / u) (by rw [sub_nonpos, one_le_div hu0]; linarith)]
    rcases le_total |x| 1 with h2 | h2
    · rw [max_eq_left (div_nonneg (by linarith) h1.le), max_eq_left (by linarith)]; ring
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le), max_eq_right (by linarith)]
      ring

end LongRunVariance
