/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Triplet

/-!
# Infinitely divisible laws with finite variance

* `integrable_inner_sq_of_bound`: a bound `∫ (1 − cos ⟪x, h t⟫) ≤ K h²` for small `h` gives a second
  moment;
* `integrable_sq_of_tendsto_charFun`: weak limits of laws with bounded second moments have a
  second moment, with the same bound;
* `HasLevyTriplet.integrable_sq_iff`: an infinitely divisible law has a second moment iff its Lévy
  measure has one;
* `HasLevyTriplet.integral_eq` and `HasLevyTriplet.integral_inner_sq_sub`: mean and variance;
* `HasLevyTriplet.charFun_kolmogorov` and `exists_kolmogorov`: Kolmogorov's formula, in which the
  integrand is compensated by `x` itself instead of its truncation, and its converse.

See Gnedenko and Kolmogorov (1968), §§18 and 21.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Limits at zero -/

theorem sin_eq_mul_sinc (x : ℝ) : Real.sin x = x * Real.sinc x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [Real.sinc_of_ne_zero hx]; field_simp

theorem tendsto_id_zero : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem tendsto_sin_div {θ : ℝ → ℝ} {β : ℝ} (h : Tendsto (fun h => θ h / h) (𝓝[>] 0) (𝓝 β)) :
    Tendsto (fun h => Real.sin (θ h) / h) (𝓝[>] 0) (𝓝 β) := by
  have h0 : Tendsto θ (𝓝[>] 0) (𝓝 0) := by
    have h1 := h.mul tendsto_id_zero
    rw [mul_zero] at h1
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => by field_simp)
  have h1 := h.mul ((Real.continuous_sinc.tendsto 0).comp h0)
  rw [Real.sinc_zero, mul_one] at h1
  refine h1.congr fun h => ?_
  rw [sin_eq_mul_sinc (θ h), Function.comp_apply]; ring

theorem tendsto_one_sub_cos_div {θ : ℝ → ℝ} {β : ℝ}
    (h : Tendsto (fun h => θ h / h) (𝓝[>] 0) (𝓝 β)) :
    Tendsto (fun h => (1 - Real.cos (θ h)) / h ^ 2) (𝓝[>] 0) (𝓝 (β ^ 2 / 2)) := by
  have h1 := tendsto_sin_div (θ := fun h => θ h / 2) (β := β / 2)
    ((h.div_const 2).congr fun h => by ring)
  have h2 := (h1.pow 2).const_mul 2
  rw [show 2 * (β / 2) ^ 2 = β ^ 2 / 2 by ring] at h2
  refine h2.congr fun h => ?_
  have h3 := Real.sin_sq_eq_half_sub (θ h / 2)
  rw [show 2 * (θ h / 2) = θ h by ring] at h3
  rw [div_pow, h3]; ring

theorem tendsto_one_sub_exp_div {a : ℝ → ℝ} {w : ℝ}
    (h : Tendsto (fun h => a h / h ^ 2) (𝓝[>] 0) (𝓝 w)) :
    Tendsto (fun h => (1 - Real.exp (a h)) / h ^ 2) (𝓝[>] 0) (𝓝 (-w)) := by
  have h0 : Tendsto a (𝓝[>] 0) (𝓝 0) := by
    have h1 := h.mul (tendsto_id_zero.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at h1
    exact h1.congr' (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => by field_simp)
  have h2 : Tendsto (fun h => (1 - Real.exp (a h)) / h ^ 2 + a h / h ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h3 := h0.abs.mul h.abs
    rw [abs_zero, zero_mul] at h3
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [h0.abs.eventually_le_const (show |(0 : ℝ)| < 1 by simp)] with h h4
    rw [← add_div, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, abs_div,
      abs_of_nonneg (sq_nonneg h), ← mul_div_assoc]
    gcongr
    calc |1 - Real.exp (a h) + a h| = |Real.exp (a h) - 1 - a h| := by rw [← abs_neg]; congr 1; ring
      _ ≤ a h ^ 2 := Real.abs_exp_sub_one_sub_id_le h4
      _ = |a h| * |a h| := by rw [← sq_abs, pow_two]
  simpa using h2.sub h

theorem tendsto_mul_div (u : ℝ) : Tendsto (fun h : ℝ => h * u / h) (𝓝[>] 0) (𝓝 u) :=
  tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun h (hh : 0 < h) => by field_simp)

theorem one_sub_cos_div_le (u h : ℝ) : |(1 - Real.cos (h * u)) / h ^ 2| ≤ u ^ 2 / 2 := by
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg h))]
  rcases eq_or_ne h 0 with rfl | hh
  · simp; positivity
  · rw [div_le_iff₀ (by positivity)]
    linarith [Real.one_sub_sq_div_two_le_cos (x := h * u), mul_pow h u 2]

/-! ### Second moments from characteristic functions -/

section Bound

variable {κ : Measure E} {t : E}

omit [FiniteDimensional ℝ E] in
/-- With a second moment, `∫ (1 − cos ⟪x, h t⟫) / h²` converges to half of it. -/
theorem tendsto_integral_one_sub_cos (h2 : Integrable (fun x => ⟪x, t⟫ ^ 2) κ) :
    Tendsto (fun h : ℝ => (∫ x, (1 - Real.cos ⟪x, h • t⟫) ∂κ) / h ^ 2) (𝓝[>] 0)
      (𝓝 ((∫ x, ⟪x, t⟫ ^ 2 ∂κ) / 2)) := by
  simp only [← integral_div, real_inner_smul_right]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ⟪x, t⟫ ^ 2 / 2)
    (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => ae_of_all _ fun x =>
      one_sub_cos_div_le _ h) (h2.div_const 2)
    (ae_of_all _ fun x => tendsto_one_sub_cos_div (tendsto_mul_div _))
  exact Continuous.aestronglyMeasurable (by fun_prop)

omit [FiniteDimensional ℝ E] in
/-- A bound on the characteristic function at zero gives a second moment. -/
theorem integrable_inner_sq_of_bound {K : ℝ}
    (hi : ∀ᶠ h : ℝ in 𝓝[>] 0, Integrable (fun x => 1 - Real.cos ⟪x, h • t⟫) κ)
    (hb : ∀ᶠ h : ℝ in 𝓝[>] 0, ∫ x, (1 - Real.cos ⟪x, h • t⟫) ∂κ ≤ K * h ^ 2) :
    Integrable (fun x => ⟪x, t⟫ ^ 2) κ ∧ ∫ x, ⟪x, t⟫ ^ 2 ∂κ ≤ 2 * K := by
  obtain ⟨u, hu⟩ := (𝓝[>] (0 : ℝ)).exists_seq_tendsto
  set f : ℕ → E → ℝ≥0∞ := fun n x => ENNReal.ofReal ((1 - Real.cos ⟪x, u n • t⟫) / u n ^ 2) with hf
  have hlim : ∀ x, liminf (fun n => f n x) atTop = ENNReal.ofReal (⟪x, t⟫ ^ 2 / 2) := fun x => by
    refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
    simp only [real_inner_smul_right]
    exact (tendsto_one_sub_cos_div (tendsto_mul_div ⟪x, t⟫)).comp hu
  have hfat : ∫⁻ x, ENNReal.ofReal (⟪x, t⟫ ^ 2 / 2) ∂κ ≤ ENNReal.ofReal K := by
    simp only [← hlim]
    refine (lintegral_liminf_le fun n => ?_).trans ?_
    · exact (Continuous.measurable (by fun_prop)).ennreal_ofReal
    · refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
      filter_upwards [hu.eventually hi, hu.eventually hb, hu.eventually eventually_mem_nhdsWithin]
        with n h1 h2 (h3 : 0 < u n)
      rw [hf, ← ofReal_integral_eq_lintegral_ofReal (h1.div_const _) (ae_of_all _ fun x =>
        div_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (sq_nonneg _)), integral_div]
      refine ENNReal.ofReal_le_ofReal ?_
      rwa [div_le_iff₀ (by positivity)]
  have hint : Integrable (fun x => ⟪x, t⟫ ^ 2 / 2) κ := by
    refine ⟨Continuous.aestronglyMeasurable (by fun_prop), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
    exact hfat.trans_lt ENNReal.ofReal_lt_top
  have hK : 0 ≤ K := by
    obtain ⟨h, h1, h2 : 0 < h⟩ := (hb.and eventually_mem_nhdsWithin).exists
    have := (integral_one_sub_cos_nonneg κ (h • t)).trans h1
    exact nonneg_of_mul_nonneg_left this (by positivity)
  refine ⟨by simpa using hint.mul_const 2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity),
    ENNReal.ofReal_le_ofReal_iff hK, integral_div] at hfat
  linarith

/-- Second moments can be checked in each direction. -/
theorem integrable_sq_iff_inner :
    Integrable (fun x : E => ‖x‖ ^ 2) κ ↔ ∀ t : E, Integrable (fun x => ⟪x, t⟫ ^ 2) κ := by
  constructor
  · intro h t
    refine (h.mul_const (‖t‖ ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x t) 2
  · intro h
    have h1 : (fun x : E => ‖x‖ ^ 2) =
        fun x => ∑ i, ⟪x, stdOrthonormalBasis ℝ E i⟫ ^ 2 := by
      ext x
      rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left x]
      simp
    rw [h1]
    exact integrable_finsetSum _ fun i _ => h _

omit [FiniteDimensional ℝ E] in
theorem integrable_one_sub_cos [IsProbabilityMeasure κ] (t : E) :
    Integrable (fun x => 1 - Real.cos ⟪x, t⟫) κ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 2 (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Real.cos_le_one ⟪x, t⟫, Real.neg_one_le_cos ⟪x, t⟫])

omit [FiniteDimensional ℝ E] in
theorem charFun_re_im [IsProbabilityMeasure κ] (t : E) :
    1 - (charFun κ t).re = ∫ x, (1 - Real.cos ⟪x, t⟫) ∂κ ∧
      (charFun κ t).im = ∫ x, Real.sin ⟪x, t⟫ ∂κ := by
  have hi : Integrable (fun x => exp (⟪x, t⟫ * I)) κ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have h1 := integral_re (𝕜 := ℂ) hi
  have h2 := integral_im (𝕜 := ℂ) hi
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] at h1 h2
  have h3 : Integrable (fun x => Real.cos ⟪x, t⟫) κ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x =>
      Real.abs_cos_le_one _)
  rw [charFun_apply, ← h1, ← h2, integral_sub (integrable_const _) h3]
  simp

omit [FiniteDimensional ℝ E] in
/-- **Weak limits of laws with bounded second moments** have a second moment, with the same bound. -/
theorem integrable_sq_of_tendsto_charFun {ι : Type*} {l : Filter ι} [l.NeBot] {P : ι → Measure E}
    [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure κ] {K : ℝ}
    (h2 : ∀ n, Integrable (fun x => ⟪x, t⟫ ^ 2) (P n)) (hK : ∀ n, ∫ x, ⟪x, t⟫ ^ 2 ∂(P n) ≤ K)
    (h : ∀ s, Tendsto (fun n => charFun (P n) s) l (𝓝 (charFun κ s))) :
    Integrable (fun x => ⟪x, t⟫ ^ 2) κ ∧ ∫ x, ⟪x, t⟫ ^ 2 ∂κ ≤ K := by
  have h3 := integrable_inner_sq_of_bound (κ := κ) (t := t) (K := K / 2)
    (Eventually.of_forall fun h => integrable_one_sub_cos _) (Eventually.of_forall fun a => ?_)
  · exact ⟨h3.1, by linarith [h3.2]⟩
  · rw [← (charFun_re_im _).1]
    refine le_of_tendsto (tendsto_const_nhds.sub ((Complex.continuous_re.tendsto _).comp (h _)))
      (Eventually.of_forall fun n => ?_)
    rw [Function.comp_apply, (charFun_re_im _).1]
    calc ∫ x, (1 - Real.cos ⟪x, a • t⟫) ∂(P n) ≤ ∫ x, a ^ 2 / 2 * ⟪x, t⟫ ^ 2 ∂(P n) := by
          refine integral_mono (integrable_one_sub_cos _) ((h2 n).const_mul _) fun x => ?_
          rw [real_inner_smul_right]
          linarith [Real.one_sub_sq_div_two_le_cos (x := a * ⟪x, t⟫), mul_pow a ⟪x, t⟫ 2]
      _ ≤ a ^ 2 / 2 * K := by rw [integral_const_mul]; gcongr; exact hK n
      _ = _ := by ring

end Bound

/-! ### Infinitely divisible laws -/

section Triplet

variable {μ ν : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_sin_div_sub_radialClip_le (x t : E) {h : ℝ} (hh : 0 < h) (h1 : h ≤ 1) :
    |Real.sin (h * ⟪x, t⟫) / h - ⟪radialClip x, t⟫| ≤ (2 * ‖t‖ + 2 * ‖t‖ ^ 2) * ‖x‖ ^ 2 := by
  have hs : ∀ y : ℝ, |Real.sin y| ≤ |y| := fun y => Real.abs_sin_le_abs
  have hx := abs_real_inner_le_norm x t
  have ht := norm_nonneg t
  rcases le_total ‖x‖ 1 with h2 | h2
  · rw [radialClip_of_norm_le h2]
    have h3 : |Real.sin (h * ⟪x, t⟫) - h * ⟪x, t⟫| ≤ 2 * (h * ⟪x, t⟫) ^ 2 := by
      have h4 := norm_cexp_sub_taylor_two_le (h * ⟪x, t⟫)
      refine le_trans ?_ h4
      have h5 := Complex.abs_im_le_norm (exp ((h * ⟪x, t⟫ : ℝ) * I) - 1 - (h * ⟪x, t⟫ : ℝ) * I)
      rw [Complex.sub_im, Complex.sub_im, Complex.exp_ofReal_mul_I_im] at h5
      simpa using h5
    have h6 : Real.sin (h * ⟪x, t⟫) / h - ⟪x, t⟫ = (Real.sin (h * ⟪x, t⟫) - h * ⟪x, t⟫) / h := by
      field_simp
    rw [h6, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    have h7 : ⟪x, t⟫ ^ 2 ≤ ‖t‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs, mul_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    calc _ ≤ 2 * (h * ⟪x, t⟫) ^ 2 := h3
      _ = 2 * h * (h * ⟪x, t⟫ ^ 2) := by ring
      _ ≤ 2 * h * (1 * (‖t‖ ^ 2 * ‖x‖ ^ 2)) := by gcongr
      _ ≤ (2 * ‖t‖ + 2 * ‖t‖ ^ 2) * ‖x‖ ^ 2 * h := by
          have : 0 ≤ 2 * ‖t‖ * ‖x‖ ^ 2 * h := by positivity
          linarith
  · have h3 : |Real.sin (h * ⟪x, t⟫) / h| ≤ ‖x‖ * ‖t‖ := by
      rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
      refine (hs _).trans ?_
      rw [abs_mul, abs_of_pos hh, mul_comm]; gcongr
    have h4 : |⟪radialClip x, t⟫| ≤ ‖x‖ * ‖t‖ :=
      (abs_real_inner_le_norm _ _).trans (by gcongr; exact norm_radialClip_le x)
    have h5 : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
    calc _ ≤ ‖x‖ * ‖t‖ + ‖x‖ * ‖t‖ := (abs_sub _ _).trans (add_le_add h3 h4)
      _ = 2 * ‖t‖ * ‖x‖ := by ring
      _ ≤ 2 * ‖t‖ * ‖x‖ ^ 2 := by gcongr
      _ ≤ _ := by have : 0 ≤ 2 * ‖t‖ ^ 2 * ‖x‖ ^ 2 := by positivity
                  linarith

theorem integrable_sub_radialClip
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) : Integrable (fun x : E => x - radialClip x) ν := by
  refine h2.mono' (continuous_id.sub continuous_radialClip).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rcases le_total ‖x‖ 1 with h | h
  · rw [radialClip_of_norm_le h, sub_self, norm_zero]; positivity
  · have h1 : x - radialClip x = (1 - ‖x‖⁻¹) • x := by rw [radialClip, max_eq_right h, sub_smul, one_smul]
    have h3 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h
    have h4 : 0 ≤ ‖x‖⁻¹ := by positivity
    rw [h1, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith

/-- The derivative at zero of the imaginary part of the exponent. -/
theorem HasLevyTriplet.tendsto_im (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) (t : E) :
    Tendsto (fun a : ℝ => (levyExponent b C ν (a • t)).im / a) (𝓝[>] 0)
      (𝓝 ⟪b + ∫ x, (x - radialClip x) ∂ν, t⟫) := by
  have him : ∀ a : ℝ, 0 < a → (levyExponent b C ν (a • t)).im / a =
      ⟪b, t⟫ + ∫ x, (Real.sin (a * ⟪x, t⟫) / a - ⟪radialClip x, t⟫) ∂ν := by
    intro a ha
    have h3 := integral_im (𝕜 := ℂ) (h.levyIntegrable.levyKernel (a • t))
    simp only [RCLike.im_eq_complex_im] at h3
    have h4 : ∀ x : E, (levyKernel (a • t) x).im =
        a * (Real.sin (a * ⟪x, t⟫) / a - ⟪radialClip x, t⟫) := fun x => by
      rw [mul_sub, mul_div_cancel₀ _ ha.ne', levyKernel, Complex.sub_im, Complex.sub_im,
        Complex.exp_ofReal_mul_I_im]
      simp [real_inner_smul_right]
    simp only [h4, integral_const_mul] at h3
    have h5 : (levyExponent b C ν (a • t)).im = a * ⟪b, t⟫ + (∫ x, levyKernel (a • t) x ∂ν).im := by
      have h6 : ((C (a • t) (a • t) : ℂ) / 2).im = 0 := by
        rw [show ((C (a • t) (a • t) : ℂ) / 2) = ((C (a • t) (a • t) / 2 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_im _
      rw [levyExponent, Complex.add_im, Complex.sub_im, h6]
      simp [real_inner_smul_right]
    rw [h5, ← h3]; field_simp
  have h3 : ⟪b + ∫ x, (x - radialClip x) ∂ν, t⟫ = ⟪b, t⟫ + ∫ x, (⟪x, t⟫ - ⟪radialClip x, t⟫) ∂ν := by
    rw [inner_add_left, real_inner_comm t (∫ x, (x - radialClip x) ∂ν),
      ← integral_inner (integrable_sub_radialClip h2)]
    simp only [inner_sub_right, real_inner_comm]
  rw [h3]
  have h4 : Tendsto (fun a : ℝ => ∫ x, (Real.sin (a * ⟪x, t⟫) / a - ⟪radialClip x, t⟫) ∂ν) (𝓝[>] 0)
      (𝓝 (∫ x, (⟪x, t⟫ - ⟪radialClip x, t⟫) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 * ‖t‖ + 2 * ‖t‖ ^ 2) * ‖x‖ ^ 2) (Eventually.of_forall fun a =>
        Continuous.aestronglyMeasurable (by fun_prop)) ?_ (h2.const_mul _)
      (ae_of_all _ fun x => (tendsto_sin_div (tendsto_mul_div _)).sub_const _)
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with a ha
    exact ae_of_all _ fun x => abs_sin_div_sub_radialClip_le x t ha.1 ha.2
  exact (h4.const_add _).congr' (eventually_mem_nhdsWithin.mono fun a ha => (him a ha).symm)

/-- The second derivative at zero of the real part of the exponent. -/
theorem HasLevyTriplet.tendsto_re (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) (t : E) :
    Tendsto (fun a : ℝ => (levyExponent b C ν (a • t)).re / a ^ 2) (𝓝[>] 0)
      (𝓝 (-((C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν) / 2))) := by
  have h3 := ((tendsto_integral_one_sub_cos (integrable_sq_iff_inner.1 h2 t)).const_add
    (C t t / 2)).neg
  rw [← add_div] at h3
  refine h3.congr' (eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => ?_)
  beta_reduce
  rw [levyExponent_re h.levyIntegrable]
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp

/-- Limits of the characteristic function at zero in terms of the triplet. -/
theorem HasLevyTriplet.tendsto_charFun_zero (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) (t : E) :
    Tendsto (fun a : ℝ => (charFun μ (a • t)).im / a) (𝓝[>] 0)
        (𝓝 ⟪b + ∫ x, (x - radialClip x) ∂ν, t⟫) ∧
      Tendsto (fun a : ℝ => (1 - (charFun μ (a • t)).re) / a ^ 2) (𝓝[>] 0)
        (𝓝 ((C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν + ⟪b + ∫ x, (x - radialClip x) ∂ν, t⟫ ^ 2) / 2)) := by
  have h3 := h.tendsto_im h2 t
  have h4 := h.tendsto_re h2 t
  have h5 : Tendsto (fun a : ℝ => Real.exp (levyExponent b C ν (a • t)).re) (𝓝[>] 0) (𝓝 1) := by
    have h6 := h4.mul (tendsto_id_zero.pow 2)
    rw [zero_pow two_ne_zero, mul_zero] at h6
    have h7 := (Real.continuous_exp.tendsto 0).comp h6
    rw [Real.exp_zero] at h7
    refine h7.congr' (eventually_mem_nhdsWithin.mono fun a (ha : 0 < a) => ?_)
    rw [Function.comp_apply, div_mul_cancel₀ _ (by positivity)]
  constructor
  · have h6 := h5.mul (tendsto_sin_div h3)
    rw [one_mul] at h6
    refine h6.congr fun a => ?_
    rw [h.charFun_eq, Complex.exp_im, mul_div_assoc]
  · have h6 := (tendsto_one_sub_exp_div h4).add (h5.mul (tendsto_one_sub_cos_div h3))
    rw [neg_neg, one_mul, ← add_div] at h6
    refine h6.congr fun a => ?_
    rw [h.charFun_eq, Complex.exp_re]; ring

theorem HasLevyTriplet.integrable_sq (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) : Integrable (fun x : E => ‖x‖ ^ 2) μ := by
  have := h.isProbabilityMeasure
  refine integrable_sq_iff_inner.2 fun t => ?_
  set V := (C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν + ⟪b + ∫ x, (x - radialClip x) ∂ν, t⟫ ^ 2) / 2
  refine (integrable_inner_sq_of_bound (K := V + 1)
    (Eventually.of_forall fun a => integrable_one_sub_cos _) ?_).1
  filter_upwards [(h.tendsto_charFun_zero h2 t).2.eventually_le_const (lt_add_one V),
    eventually_mem_nhdsWithin] with a h3 (ha : 0 < a)
  rw [← (charFun_re_im _).1]
  rwa [div_le_iff₀ (by positivity)] at h3

/-- **An infinitely divisible law has a second moment iff its Lévy measure has one.** -/
theorem HasLevyTriplet.integrable_sq_iff (h : HasLevyTriplet μ b C ν) :
    Integrable (fun x : E => ‖x‖ ^ 2) μ ↔ Integrable (fun x : E => ‖x‖ ^ 2) ν := by
  have := h.isProbabilityMeasure
  refine ⟨fun h2 => integrable_sq_iff_inner.2 fun t => ?_, h.integrable_sq⟩
  have h3 := tendsto_integral_one_sub_cos (integrable_sq_iff_inner.1 h2 t)
  set V := (∫ x, ⟪x, t⟫ ^ 2 ∂μ) / 2
  have hV : 0 ≤ V := div_nonneg (integral_nonneg fun x => sq_nonneg _) zero_le_two
  refine (integrable_inner_sq_of_bound (K := 2 * (V + 1))
    (Eventually.of_forall fun a => h.levyIntegrable.one_sub_cos _) ?_).1
  have h4 : Tendsto (fun a : ℝ => (V + 1) * a ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id_zero.pow 2).const_mul (V + 1)
  filter_upwards [h3.eventually_le_const (lt_add_one V), eventually_mem_nhdsWithin,
    h4.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with a h5 (ha : 0 < a) h6
  rw [div_le_iff₀ (by positivity), ← (charFun_re_im _).1] at h5
  have h7 : (charFun μ (a • t)).re ≤ Real.exp (levyExponent b C ν (a • t)).re := by
    rw [← Complex.norm_exp, ← h.charFun_eq]; exact Complex.re_le_norm _
  set y := (levyExponent b C ν (a • t)).re with hy
  have h8 : ∫ x, (1 - Real.cos ⟪x, a • t⟫) ∂ν ≤ -y := by
    rw [hy, levyExponent_re h.levyIntegrable]
    linarith [h.nonneg (a • t)]
  refine h8.trans ?_
  have h9 : 0 < Real.exp y := Real.exp_pos y
  have h10 := Real.add_one_le_exp (-y)
  have h11 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have h12 : 1 / 2 ≤ Real.exp y := by linarith
  have h13 : Real.exp (-y) - 1 ≤ 2 * (1 - Real.exp y) := by
    have : Real.exp (-y) ≤ 2 := by nlinarith [Real.exp_pos (-y)]
    nlinarith [Real.exp_le_one_iff.2 (levyExponent_re_nonpos h.levyIntegrable h.nonneg (b := b) (a • t))]
  linarith

theorem integrable_of_integrable_sq [IsProbabilityMeasure μ]
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) μ) : Integrable (fun x : E => x) μ :=
  ((memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 h2).integrable one_le_two

/-- **The mean** of an infinitely divisible law with a second moment. -/
theorem HasLevyTriplet.integral_eq (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) : ∫ x, x ∂μ = b + ∫ x, (x - radialClip x) ∂ν := by
  have := h.isProbabilityMeasure
  have hi := integrable_of_integrable_sq (h.integrable_sq h2)
  refine ext_inner_right ℝ fun t => ?_
  refine tendsto_nhds_unique ?_ (h.tendsto_charFun_zero h2 t).1
  rw [real_inner_comm, ← integral_inner hi]
  simp only [(charFun_re_im _).2, ← integral_div, real_inner_smul_right, real_inner_comm t]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖x‖ * ‖t‖)
    (Eventually.of_forall fun a => Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (hi.norm.mul_const _) (ae_of_all _ fun x => tendsto_sin_div (tendsto_mul_div _))
  filter_upwards [eventually_mem_nhdsWithin] with a (ha : 0 < a)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos ha, div_le_iff₀ ha]
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_mul, abs_of_pos ha, mul_comm]
  gcongr
  exact (abs_real_inner_le_norm t x).trans_eq (mul_comm _ _)

theorem HasLevyTriplet.integral_inner_sq (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) (t : E) :
    ∫ x, ⟪x, t⟫ ^ 2 ∂μ = C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν + ⟪∫ x, x ∂μ, t⟫ ^ 2 := by
  have := h.isProbabilityMeasure
  have h3 := tendsto_integral_one_sub_cos (integrable_sq_iff_inner.1 (h.integrable_sq h2) t)
  simp only [← (charFun_re_im (κ := μ) _).1] at h3
  have h4 := tendsto_nhds_unique h3 (h.tendsto_charFun_zero h2 t).2
  rw [← h.integral_eq h2] at h4
  linarith

/-- **The variance** of an infinitely divisible law with a second moment. -/
theorem HasLevyTriplet.variance_inner (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) (t : E) :
    Var[fun x => ⟪x, t⟫; μ] = C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν := by
  have := h.isProbabilityMeasure
  have h3 := h.integrable_sq h2
  have h4 : MemLp (fun x : E => ⟪x, t⟫) 2 μ :=
    ((memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 h3).inner_const t
  have h5 : ∫ x, ⟪x, t⟫ ∂μ = ⟪∫ x, x ∂μ, t⟫ := by
    rw [real_inner_comm, ← integral_inner (integrable_of_integrable_sq h3)]
    simp only [real_inner_comm t]
  rw [variance_eq_sub h4]
  simp only [Pi.pow_apply]
  rw [h.integral_inner_sq h2, h5]; ring

/-- **Kolmogorov's formula** for an infinitely divisible law with a second moment. -/
theorem HasLevyTriplet.charFun_kolmogorov (h : HasLevyTriplet μ b C ν)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) (t : E) :
    charFun μ t = exp (⟪∫ x, x ∂μ, t⟫ * I - (C t t : ℂ) / 2 +
      ∫ x, (exp (⟪x, t⟫ * I) - 1 - ⟪x, t⟫ * I) ∂ν) := by
  have hi := integrable_sub_radialClip h2
  have hi1 : Integrable (fun x : E => ⟪x - radialClip x, t⟫) ν := hi.inner_const t
  have hi2 : Integrable (fun x : E => ((⟪x - radialClip x, t⟫ : ℝ) : ℂ) * I) ν :=
    hi1.ofReal.mul_const I
  have h3 : ∫ x, (exp (⟪x, t⟫ * I) - 1 - ⟪x, t⟫ * I) ∂ν =
      ∫ x, levyKernel t x ∂ν - ⟪∫ x, (x - radialClip x) ∂ν, t⟫ * I := by
    have h4 : ((⟪∫ x, (x - radialClip x) ∂ν, t⟫ : ℝ) : ℂ) * I =
        ∫ x, ((⟪x - radialClip x, t⟫ : ℝ) : ℂ) * I ∂ν := by
      rw [integral_mul_const, integral_complex_ofReal, real_inner_comm, ← integral_inner hi]
      simp only [real_inner_comm t]
    rw [h4, ← integral_sub (h.levyIntegrable.levyKernel t) hi2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [levyKernel, inner_sub_left]
    push_cast; ring
  rw [h.charFun_eq, levyExponent, h3, h.integral_eq h2, inner_add_left]
  congr 1; push_cast; ring

/-- **Converse of Kolmogorov's formula**: every mean, covariance form, and measure with a second
moment and no mass at zero come from an infinitely divisible law. -/
theorem exists_kolmogorov (hC : ∀ t, 0 ≤ C t t) (hs : ∀ s t, C s t = C t s) (h0 : ν {0} = 0)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) ν) (m : E) :
    ∃ μ b, HasLevyTriplet μ b C ν ∧ Integrable (fun x : E => ‖x‖ ^ 2) μ ∧ ∫ x, x ∂μ = m := by
  have hν : LevyIntegrable ν := h2.mono' continuous_levyWeight.aestronglyMeasurable
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (levyWeight_nonneg x)]; exact min_le_right _ _)
  obtain ⟨μ, hμ⟩ := (IsLevyPair.mk hC hs hν h0).exists_hasLevyTriplet
    (m - ∫ x, (x - radialClip x) ∂ν)
  exact ⟨μ, _, hμ, hμ.integrable_sq h2, by rw [hμ.integral_eq h2, sub_add_cancel]⟩

end Triplet

end InfinitelyDivisible
