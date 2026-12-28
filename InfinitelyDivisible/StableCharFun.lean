/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.StableIntegral

/-!
# Characteristic functions of stable laws

* `stableSymbol α s`: the function `-Γ(1-α) (-i s)^α` for `α ≠ 1` and `(-i s) log(-i s)` for `α = 1`.
  In real form it is
  `-Γ(1-α) |s|^α (cos(πα/2) - i sign(s) sin(πα/2))` (`stableSymbol_of_ne_one`) and
  `-(π/2) |s| - i s log|s|` (`stableSymbol_one`).
* `isStable_iff_charFun`: a nondegenerate law is stable if and only if it is Gaussian or its
  characteristic function is `exp(i⟪c, t⟫ + ∫ stableSymbol α ⟪u, t⟫ σ(du))` for some `α ∈ (0, 2)`, a
  finite nonzero measure `σ` on the unit sphere, and `c`.
* `exists_stable_law`: every choice of `α`, `σ`, and `c` occurs.
* `convPow_eq_of_ne_one`: for `α ≠ 1` and `c = 0` the law is strictly stable.
* `stableExponent_of_symmetric`: for symmetric `σ` the exponent is a negative constant times
  `∫ |⟪u, t⟫|^α σ(du)`.
-/

open Complex (I)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

/-- The one-dimensional exponent of the totally skewed stable law of index `α`. -/
noncomputable def stableSymbol (α s : ℝ) : ℂ :=
  if α = 1 then -(s * I) * Complex.log (-(s * I))
  else -(Real.Gamma (1 - α) : ℂ) * (-(s * I)) ^ (α : ℂ)

theorem log_neg_mul_I {s : ℝ} (hs : s ≠ 0) :
    Complex.log (-(s * I)) = (Real.log |s| : ℂ) - (SignType.sign s : ℝ) * (Real.pi / 2) * I := by
  rcases hs.lt_or_gt with h | h
  · have e : -((s : ℂ) * I) = ((-s : ℝ) : ℂ) * I := by push_cast; ring
    rw [e, Complex.log_ofReal_mul (by linarith) Complex.I_ne_zero, Complex.log_I, abs_of_neg h,
      sign_neg h]
    push_cast [SignType.coe_neg]; simp
  · have e : -((s : ℂ) * I) = (s : ℂ) * (-I) := by ring
    rw [e, Complex.log_ofReal_mul h (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I,
      abs_of_pos h, sign_pos h]
    simp; ring

/-- Real form of the exponent for `α ≠ 1`. -/
theorem stableSymbol_of_ne_one {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) (s : ℝ) :
    stableSymbol α s = -(Real.Gamma (1 - α) * |s| ^ α : ℝ) *
      ((Real.cos (Real.pi * α / 2) : ℂ) -
        (SignType.sign s : ℝ) * (Real.sin (Real.pi * α / 2) : ℂ) * I) := by
  rw [stableSymbol, ite_eq_right h1]
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.2 hα.ne'), Real.zero_rpow hα.ne']
  have hne : -((s : ℂ) * I) ≠ 0 :=
    neg_ne_zero.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hs) Complex.I_ne_zero)
  have habs : 0 < |s| := abs_pos.2 hs
  have h2 : (-((s : ℂ) * I)) ^ (α : ℂ) = ((|s| ^ α : ℝ) : ℂ) *
      ((Real.cos (Real.pi * α / 2) : ℂ) -
        (SignType.sign s : ℝ) * (Real.sin (Real.pi * α / 2) : ℂ) * I) := by
    have h3 : (Real.cos (Real.pi * α / 2) : ℂ) -
        (SignType.sign s : ℝ) * (Real.sin (Real.pi * α / 2) : ℂ) * I =
        Complex.exp (((-(SignType.sign s : ℝ) * (Real.pi * α / 2) : ℝ) : ℂ) * I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rcases hs.lt_or_gt with h | h
      · rw [sign_neg h]; simp
      · rw [sign_pos h]; simp [sub_eq_add_neg]
    rw [Complex.cpow_def_of_ne_zero hne, log_neg_mul_I hs, h3, Real.rpow_def_of_pos habs,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [h2]; push_cast; ring

/-- Real form of the exponent for `α = 1`. -/
theorem stableSymbol_one (s : ℝ) :
    stableSymbol 1 s = -(Real.pi / 2 * |s| : ℝ) - (s * Real.log |s| : ℝ) * I := by
  rw [stableSymbol, ite_eq_left rfl]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have h2 : s * (SignType.sign s : ℝ) = |s| := by
    rw [mul_comm]; exact sign_mul_self s
  have h3 : ((s : ℂ) * ((SignType.sign s : ℝ) : ℂ)) = (|s| : ℝ) := by rw [← h2]; push_cast; rfl
  rw [log_neg_mul_I hs]
  calc _ = -((s : ℂ) * ((SignType.sign s : ℝ) : ℂ)) * (Real.pi / 2) * (-(I * I)) -
        s * Real.log |s| * I := by ring
    _ = _ := by rw [h3, Complex.I_mul_I]; push_cast; ring

/-- Homogeneity of the exponent for `α ≠ 1`. -/
theorem stableSymbol_mul {α : ℝ} (hα : 0 < α) (h1 : α ≠ 1) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    stableSymbol α (r * s) = (r ^ α : ℝ) * stableSymbol α s := by
  rw [stableSymbol_of_ne_one hα h1, stableSymbol_of_ne_one hα h1, abs_mul, abs_of_pos hr,
    Real.mul_rpow hr.le (abs_nonneg s), sign_mul, sign_pos hr, one_mul]
  push_cast; ring

/-- The radial integral of the Lévy–Khintchine kernel. -/
theorem exists_radial_integral {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 2) : ∃ d : ℝ, ∀ s : ℝ,
    ∫ r : ℝ, (Complex.exp (r * s * I) - 1 - (min 1 r * s : ℝ) * I) ∂(stableRadialMeasure α) =
      stableSymbol α s + d * s * I := by
  have hz : ∀ s : ℝ, 0 ≤ (-((s : ℂ) * I)).re := fun s => by simp
  rcases lt_trichotomy α 1 with h | rfl | h
  · have i2 : Integrable (fun r : ℝ => min 1 r) (stableRadialMeasure α) := by
      refine integrable_stableRadialMeasure (K := 1) (p := 1) (q := 0) hα.1 (by fun_prop) h hα.1
        (fun r hr hr1 => ?_) fun r hr => ?_
      · rw [min_eq_right hr1, Real.norm_of_nonneg hr.le, Real.rpow_one, one_mul]
      · rw [min_eq_left hr, norm_one, Real.rpow_zero, one_mul]
    refine ⟨-∫ r, min 1 r ∂(stableRadialMeasure α), fun s => ?_⟩
    have h1 := integral_compensated_zero hα.1 h (hz s)
    have i1 : Integrable (fun r : ℝ => Complex.exp (-(-((s : ℂ) * I) * r)) - 1) (stableRadialMeasure α) := by
      have := isCompensator_zero.integrable_kernel (α := α) hα.1 (by simpa using h)
        (by simpa using hα.1) (hz s)
      refine this.congr (Eventually.of_forall fun r => ?_)
      simp [compensatedExpKernel]
    rw [stableSymbol, ite_eq_right h.ne, ← h1]
    have h2 : ((-∫ r, min 1 r ∂(stableRadialMeasure α) : ℝ) : ℂ) * s * I =
        -∫ r : ℝ, ((min 1 r : ℝ) : ℂ) * (s * I) ∂(stableRadialMeasure α) := by
      rw [integral_mul_const, integral_complex_ofReal]; push_cast; ring
    rw [h2, ← sub_eq_add_neg, ← integral_sub i1 ((integrable_complexOfReal i2).mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only; push_cast; ring_nf
  · refine ⟨-cauchyConst, fun s => ?_⟩
    have h1 := integral_compensated_min (hz s)
    rw [stableSymbol, ite_eq_left rfl]
    have h2 : -((s : ℂ) * I) * Complex.log (-(s * I)) + ((-cauchyConst : ℝ) : ℂ) * s * I =
        -((s : ℂ) * I) * Complex.log (-(s * I)) + cauchyConst * (-((s : ℂ) * I)) := by
      push_cast; ring
    rw [h2, ← h1]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only; push_cast; ring_nf
  · have i2 : Integrable (fun r : ℝ => r - min 1 r) (stableRadialMeasure α) := by
      refine integrable_stableRadialMeasure (K := 1) (p := 2) (q := 1) hα.1 (by fun_prop) hα.2 h
        (fun r hr hr1 => ?_) fun r hr => ?_
      · rw [min_eq_right hr1, sub_self, norm_zero]; positivity
      · rw [min_eq_left hr, Real.rpow_one, one_mul, Real.norm_of_nonneg (by linarith)]; linarith
    refine ⟨∫ r, (r - min 1 r) ∂(stableRadialMeasure α), fun s => ?_⟩
    have h1 := integral_compensated_id h hα.2 (hz s)
    have i1 : Integrable (fun r : ℝ => Complex.exp (-(-((s : ℂ) * I) * r)) - 1 +
        -((s : ℂ) * I) * r) (stableRadialMeasure α) :=
      isCompensator_id.integrable_kernel (α := α) hα.1 hα.2 h (hz s)
    rw [stableSymbol, ite_eq_right h.ne', ← h1]
    have h2 : ((∫ r, (r - min 1 r) ∂(stableRadialMeasure α) : ℝ) : ℂ) * s * I =
        ∫ r : ℝ, ((r - min 1 r : ℝ) : ℂ) * (s * I) ∂(stableRadialMeasure α) := by
      rw [integral_mul_const, integral_complex_ofReal]; ring
    rw [h2, ← integral_add i1 ((integrable_complexOfReal i2).mul_const _)]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only; push_cast; ring_nf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The exponent of a stable law with location `c` and spectral measure `σ`. -/
noncomputable def stableExponent (α : ℝ) (σ : Measure E) (c t : E) : ℂ :=
  ⟪c, t⟫ * I + ∫ u, stableSymbol α ⟪u, t⟫ ∂σ

variable {α : ℝ} {σ : Measure E} [IsFiniteMeasure σ]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem levyKernel_polar {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 < r) (t : E) :
    levyKernel t (r • u) =
      Complex.exp (r * ⟪u, t⟫ * I) - 1 - (min 1 r * ⟪u, t⟫ : ℝ) * I := by
  have h1 : radialClip (r • u) = min 1 r • u := by
    rw [radialClip, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le, smul_smul]
    congr 1
    rcases le_total r 1 with h | h
    · rw [max_eq_left h, min_eq_right h]; simp
    · rw [max_eq_right h, min_eq_left h, inv_mul_cancel₀ hr.ne']
  rw [levyKernel, h1, real_inner_smul_left, real_inner_smul_left]
  push_cast; rfl

theorem integrable_stableSymbol_and_integral (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    ∃ d : ℝ, ∀ t : E, Integrable (fun u => stableSymbol α ⟪u, t⟫) σ ∧
      ∫ x, levyKernel t x ∂(stableLevyMeasure α σ) =
        ∫ u, stableSymbol α ⟪u, t⟫ ∂σ + (d * ∫ u, (⟪u, t⟫ : ℂ) ∂σ) * I := by
  obtain ⟨d, hd⟩ := exists_radial_integral hα
  refine ⟨d, fun t => ?_⟩
  have hi := (levyIntegrable_stableLevyMeasure hα hσ).levyKernel t
  have h1 := hi
  rw [stableLevyMeasure, integrable_map_measure (continuous_levyKernel t).aestronglyMeasurable
    measurable_polar.aemeasurable] at h1
  have h2 : ∀ᵐ u ∂σ, ∫ r, levyKernel t (r • u) ∂(stableRadialMeasure α) =
      stableSymbol α ⟪u, t⟫ + d * ⟪u, t⟫ * I := by
    filter_upwards [hσ] with u hu
    rw [← hd]
    refine integral_congr_ae ?_
    filter_upwards [ae_stableRadialMeasure_pos α] with r hr
    exact levyKernel_polar hu hr t
  have h3 : Integrable (fun u => ∫ r, levyKernel t (r • u) ∂(stableRadialMeasure α)) σ :=
    h1.integral_prod_left
  have h4 : Integrable (fun u : E => (⟪u, t⟫ : ℂ)) σ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) ‖t‖ ?_
    filter_upwards [hσ] with u hu
    rw [Complex.norm_real]
    have := norm_inner_le_norm (𝕜 := ℝ) u t
    rwa [hu, one_mul] at this
  have h5 : Integrable (fun u : E => (d : ℂ) * ⟪u, t⟫ * I) σ := (h4.const_mul _).mul_const _
  have h6 : Integrable (fun u => stableSymbol α ⟪u, t⟫) σ := by
    refine (h3.sub h5).congr ?_
    filter_upwards [h2] with u hu
    simp only [Pi.sub_apply, hu]; ring
  refine ⟨h6, ?_⟩
  rw [integral_stableLevyMeasure hi, integral_congr_ae h2, integral_add h6 h5, integral_mul_const,
    integral_const_mul]

theorem integrable_stableSymbol (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (t : E) :
    Integrable (fun u => stableSymbol α ⟪u, t⟫) σ :=
  ((integrable_stableSymbol_and_integral hα hσ).choose_spec t).1

/-- **The exponent of a stable law in explicit form.** The drift of the triplet and the location
differ by a vector that depends on `α` and `σ` only. -/
theorem exists_levyExponent_eq (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    ∃ m : E, ∀ b t, levyExponent b 0 (stableLevyMeasure α σ) t = stableExponent α σ (b + m) t := by
  obtain ⟨d, hd⟩ := integrable_stableSymbol_and_integral hα hσ
  refine ⟨d • ∫ u, u ∂σ, fun b t => ?_⟩
  have hi : Integrable (fun u : E => u) σ := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable 1 ?_
    filter_upwards [hσ] with u hu using hu.le
  have h1 : ∫ u, (⟪u, t⟫ : ℂ) ∂σ = (⟪∫ u, u ∂σ, t⟫ : ℝ) := by
    rw [integral_complex_ofReal, real_inner_comm, ← integral_inner hi]
    simp only [real_inner_comm]
  rw [levyExponent, stableExponent, (hd t).2, h1, inner_add_left, real_inner_smul_left]
  simp only [zero_apply]
  push_cast; ring

/-- Every index, spectral measure, and location gives a stable law. -/
theorem exists_stable_law (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (c : E) :
    ∃ μ : Measure E, IsStable μ ∧ (∃ b, HasLevyTriplet μ b 0 (stableLevyMeasure α σ)) ∧
      ∀ t, charFun μ t = Complex.exp (stableExponent α σ c t) := by
  obtain ⟨m, hm⟩ := exists_levyExponent_eq hα hσ
  obtain ⟨μ, hμ⟩ := (isLevyPair_stableLevyMeasure hα hσ).exists_hasLevyTriplet (c - m)
  refine ⟨μ, hμ.isStable_of_isHomogeneous hα.1 (isHomogeneous_stableLevyMeasure hα.1 σ), ⟨_, hμ⟩,
    fun t => ?_⟩
  rw [hμ.charFun_eq, hm, sub_add_cancel]

theorem exists_hasLevyTriplet_of_charFun (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) {c : E}
    {μ : Measure E} [IsProbabilityMeasure μ]
    (h : ∀ t, charFun μ t = Complex.exp (stableExponent α σ c t)) :
    ∃ b, HasLevyTriplet μ b 0 (stableLevyMeasure α σ) := by
  obtain ⟨ρ, -, ⟨b, hb⟩, hρ⟩ := exists_stable_law hα hσ c
  have := hb.isProbabilityMeasure
  exact ⟨b, Measure.ext_of_charFun (funext fun t => (h t).trans (hρ t).symm) ▸ hb⟩

/-- **Characteristic functions of stable laws.** -/
theorem isStable_iff_charFun {μ : Measure E} [IsProbabilityMeasure μ] (hμ : IsNondegenerate μ) :
    IsStable μ ↔ (∃ b C, C ≠ 0 ∧ HasLevyTriplet μ b C 0) ∨
      ∃ α ∈ Ioo (0 : ℝ) 2, ∃ σ : Measure E, IsFiniteMeasure σ ∧ σ ≠ 0 ∧ (∀ᵐ u ∂σ, ‖u‖ = 1) ∧
        ∃ c, ∀ t, charFun μ t = Complex.exp (stableExponent α σ c t) := by
  rw [isStable_iff_spectral hμ]
  refine or_congr Iff.rfl (exists_congr fun α => and_congr_right fun hα => exists_congr fun σ =>
    and_congr_right fun hσf => and_congr_right fun _ => and_congr_right fun hσ => ⟨?_, ?_⟩)
  · rintro ⟨b, hb⟩
    obtain ⟨m, hm⟩ := exists_levyExponent_eq hα hσ
    exact ⟨b + m, fun t => by rw [hb.charFun_eq, hm]⟩
  · rintro ⟨c, hc⟩
    exact exists_hasLevyTriplet_of_charFun hα hσ hc

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem stableExponent_smul (hα : 0 < α) (h1 : α ≠ 1) (σ : Measure E) {r : ℝ} (hr : 0 < r) (t : E) :
    stableExponent α σ 0 (r • t) = (r ^ α : ℝ) * stableExponent α σ 0 t := by
  simp only [stableExponent, inner_zero_left, Complex.ofReal_zero, zero_mul, zero_add,
    real_inner_smul_right, stableSymbol_mul hα h1 hr, integral_const_mul]

/-- **Strict stability**: for `α ≠ 1` and location zero, the sum of `n` independent copies has the
law of `n^(1/α)` times one copy. -/
theorem convPow_eq_of_ne_one (hα : 0 < α) (h1 : α ≠ 1) {σ : Measure E} {μ : Measure E}
    [IsProbabilityMeasure μ] (h : ∀ t, charFun μ t = Complex.exp (stableExponent α σ 0 t)) {n : ℕ}
    (hn : n ≠ 0) : convPow μ n = affineLaw μ ((n : ℝ) ^ (1 / α)) 0 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_convPow, charFun_affineLaw, h, h,
    stableExponent_smul hα h1 σ (Real.rpow_pos_of_pos hn0 _), ← Real.rpow_mul hn0.le,
    one_div_mul_cancel hα.ne', Real.rpow_one, inner_zero_left, Complex.ofReal_zero, zero_mul,
    Complex.exp_zero, one_mul, ← Complex.exp_natCast_mul]
  push_cast; rfl

/-- The constant in the exponent of a symmetric stable law. -/
noncomputable def stableConst (α : ℝ) : ℝ :=
  if α = 1 then Real.pi / 2 else Real.Gamma (1 - α) * Real.cos (Real.pi * α / 2)

theorem stableConst_pos (hα : α ∈ Ioo (0 : ℝ) 2) : 0 < stableConst α := by
  have hpi := Real.pi_pos
  rcases lt_trichotomy α 1 with h | rfl | h
  · rw [stableConst, ite_eq_right h.ne]
    refine mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    · have := mul_pos hpi hα.1; linarith
    · nlinarith
  · rw [stableConst, ite_eq_left rfl]; positivity
  · rw [stableConst, ite_eq_right h.ne']
    refine mul_pos_of_neg_of_neg ?_ (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_)
    · have h2 : Real.Gamma (1 - α + 1) = (1 - α) * Real.Gamma (1 - α) :=
        Real.Gamma_add_one (by linarith)
      have h3 : 0 < Real.Gamma (1 - α + 1) := Real.Gamma_pos_of_pos (by linarith [hα.2])
      rw [h2] at h3
      by_contra hc
      nlinarith [not_lt.1 hc]
    · nlinarith
    · nlinarith [hα.2]

theorem stableSymbol_add_neg (hα : 0 < α) (s : ℝ) :
    stableSymbol α s + stableSymbol α (-s) = -(2 * (stableConst α * |s| ^ α) : ℝ) := by
  by_cases h1 : α = 1
  · subst h1
    rw [stableSymbol_one, stableSymbol_one, stableConst, ite_eq_left rfl, abs_neg, Real.rpow_one]
    push_cast; ring
  · rw [stableSymbol_of_ne_one hα h1, stableSymbol_of_ne_one hα h1, stableConst, ite_eq_right h1, abs_neg,
      Left.sign_neg]
    push_cast [SignType.coe_neg]; ring

/-- **Symmetric stable laws**: if the spectral measure is symmetric, the exponent at location zero is
a negative constant times `∫ |⟪u, t⟫|^α σ(du)`. -/
theorem stableExponent_of_symmetric (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1)
    (hsymm : σ.map (fun u => -u) = σ) (t : E) :
    stableExponent α σ 0 t = -(stableConst α * ∫ u, |⟪u, t⟫| ^ α ∂σ : ℝ) := by
  have hi := integrable_stableSymbol hα hσ t
  have h1 : ∫ u, stableSymbol α ⟪u, t⟫ ∂σ = ∫ u, stableSymbol α (-⟪u, t⟫) ∂σ := by
    conv_lhs => rw [← hsymm]
    rw [integral_map measurable_neg.aemeasurable (by rw [hsymm]; exact hi.aestronglyMeasurable)]
    simp only [inner_neg_left]
  have hi' : Integrable (fun u => stableSymbol α (-⟪u, t⟫)) σ := by
    have := integrable_stableSymbol hα hσ (-t)
    simpa only [inner_neg_right] using this
  have h2 : 2 * ∫ u, stableSymbol α ⟪u, t⟫ ∂σ =
      2 * (-(stableConst α * ∫ u, |⟪u, t⟫| ^ α ∂σ : ℝ) : ℂ) := by
    rw [two_mul]
    nth_rewrite 2 [h1]
    rw [← integral_add hi hi']
    simp only [stableSymbol_add_neg hα.1]
    rw [integral_neg, integral_complex_ofReal, integral_const_mul, integral_const_mul]
    push_cast; ring
  rw [stableExponent, mul_left_cancel₀ two_ne_zero h2]
  simp

end InfinitelyDivisible
