/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Types

/-!
# Affine images of infinitely divisible laws

* `HasLevyTriplet.affineLaw`: the triplet of the image of a law under `x ↦ r • x + c`. The covariance
  is multiplied by `r²`, the Lévy measure is mapped by `x ↦ r • x`, and the drift is corrected because
  truncation does not commute with scaling.
* `LevyIntegrable.ext_of_gaussWeight`: a Lévy measure is determined by the integrals of
  `gaussWeight x * f x` with `f` bounded and continuous.
* `HasLevyTriplet.isNondegenerate_iff`: a law is degenerate only if its covariance and its Lévy
  measure vanish.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem levyWeight_smul_le (r : ℝ) (x : E) : levyWeight (r • x) ≤ (1 + r ^ 2) * levyWeight x := by
  unfold levyWeight
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rcases le_total 1 (‖x‖ ^ 2) with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by nlinarith [sq_nonneg r])
  · rw [min_eq_right h]
    exact (min_le_right _ _).trans (by nlinarith [sq_nonneg ‖x‖])

theorem levyWeight_smul_mono {r r' : ℝ} (hr : 0 ≤ r) (h : r ≤ r') (x : E) :
    levyWeight (r • x) ≤ levyWeight (r' • x) := by
  unfold levyWeight
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg (hr.trans h)]
  gcongr

theorem levyWeight_smul_le_sq {r : ℝ} (hr : 1 ≤ r) (x : E) :
    levyWeight (r • x) ≤ r ^ 2 * levyWeight x := by
  unfold levyWeight
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : 1 ≤ r ^ 2 := one_le_pow₀ hr
  rcases le_total 1 (‖x‖ ^ 2) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right h]; exact min_le_right _ _

theorem norm_radialClip_smul_sub_le (r : ℝ) (x : E) :
    ‖radialClip (r • x) - r • radialClip x‖ ≤ (1 + |r|) * (1 + r ^ 2) * levyWeight x := by
  by_cases h : ‖x‖ ≤ 1 ∧ ‖r • x‖ ≤ 1
  · rw [radialClip_of_norm_le h.1, radialClip_of_norm_le h.2, sub_self, norm_zero]
    have := levyWeight_nonneg x
    positivity
  · have h1 : ‖radialClip (r • x) - r • radialClip x‖ ≤ 1 + |r| := by
      refine (norm_sub_le _ _).trans (add_le_add (norm_radialClip_le_one _) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg r) (norm_radialClip_le_one _)
    have h2 : 1 ≤ (1 + r ^ 2) * levyWeight x := by
      by_cases hx : ‖x‖ ≤ 1
      · have h3 : 1 < ‖r • x‖ := by by_contra hc; exact h ⟨hx, not_lt.1 hc⟩
        have h4 := levyWeight_smul_le r x
        rwa [levyWeight_of_one_le h3.le] at h4
      · rw [levyWeight_of_one_le (not_le.1 hx).le]; nlinarith [sq_nonneg r]
    calc _ ≤ (1 + |r|) * 1 := by linarith
      _ ≤ (1 + |r|) * ((1 + r ^ 2) * levyWeight x) := by gcongr
      _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν ν' : Measure E}

omit [FiniteDimensional ℝ E] in
theorem measurable_smul_const (r : ℝ) : Measurable fun x : E => r • x := measurable_const_smul r

omit [FiniteDimensional ℝ E] in
theorem LevyIntegrable.map_smul (h : LevyIntegrable ν) (r : ℝ) :
    LevyIntegrable (ν.map (r • ·)) := by
  unfold LevyIntegrable
  rw [integrable_map_measure continuous_levyWeight.aestronglyMeasurable
    (measurable_smul_const r).aemeasurable]
  exact h.of_norm_le (by fun_prop) (c := 1 + r ^ 2) fun x => by
    simpa [abs_of_nonneg (levyWeight_nonneg _)] using levyWeight_smul_le r x

theorem map_smul_singleton_zero {r : ℝ} (hr : r ≠ 0) (h0 : ν {0} = 0) :
    ν.map (r • ·) {0} = 0 := by
  rw [Measure.map_apply (measurable_smul_const r) (measurableSet_singleton 0)]
  convert h0 using 2
  ext x; simp [hr]

/-- The correction of the drift under scaling. -/
noncomputable def scaleDrift (ν : Measure E) (r : ℝ) : E := ∫ x, (radialClip (r • x) - r • radialClip x) ∂ν

theorem levyExponent_map_smul (hν : LevyIntegrable ν) (r : ℝ) (c t : E) :
    levyExponent (r • b + c + scaleDrift ν r) (r ^ 2 • C) (ν.map (r • ·)) t =
      ⟪c, t⟫ * I + levyExponent b C ν (r • t) := by
  have hi : Integrable (fun x : E => radialClip (r • x) - r • radialClip x) ν :=
    hν.of_norm_le (by fun_prop) (norm_radialClip_smul_sub_le r)
  have h1 : ∫ x, levyKernel t x ∂(ν.map (r • ·)) =
      ∫ x, levyKernel (r • t) x ∂ν - ⟪scaleDrift ν r, t⟫ * I := by
    rw [integral_map (measurable_smul_const r).aemeasurable
      (continuous_levyKernel t).aestronglyMeasurable]
    have h2 : (⟪scaleDrift ν r, t⟫ : ℂ) * I =
        ∫ x, (⟪radialClip (r • x) - r • radialClip x, t⟫ : ℂ) * I ∂ν := by
      rw [integral_mul_const, integral_complex_ofReal, scaleDrift]
      congr 2
      rw [real_inner_comm, ← integral_inner hi]
      simp only [real_inner_comm]
    rw [h2, ← integral_sub (hν.levyKernel _)]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [levyKernel, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
      push_cast; ring
    · exact (integrable_complexOfReal (hi.inner_const t)).mul_const I
  simp only [levyExponent, h1, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    map_smul, smul_apply, smul_eq_mul]
  push_cast; ring

/-- **The triplet of an affine image.** -/
theorem HasLevyTriplet.affineLaw (h : HasLevyTriplet μ b C ν) {r : ℝ} (hr : r ≠ 0) (c : E) :
    HasLevyTriplet (affineLaw μ r c) (r • b + c + scaleDrift ν r) (r ^ 2 • C) (ν.map (r • ·)) where
  nonneg t := by
    have := h.nonneg t
    simp only [smul_apply, smul_eq_mul]; positivity
  symm s t := by simp only [smul_apply, h.symm s t]
  levyIntegrable := h.levyIntegrable.map_smul r
  singleton_zero := map_smul_singleton_zero hr h.singleton_zero
  isProbabilityMeasure := by have := h.isProbabilityMeasure; infer_instance
  charFun_eq t := by
    rw [charFun_affineLaw, h.charFun_eq, ← Complex.exp_add, levyExponent_map_smul h.levyIntegrable]

theorem LevyIntegrable.ext_of_gaussWeight (hν : LevyIntegrable ν) (hν' : LevyIntegrable ν')
    (h0 : ν {0} = 0) (h0' : ν' {0} = 0)
    (h : ∀ f : E →ᵇ ℝ, ∫ x, InfinitelyDivisible.gaussWeight x * f x ∂ν =
      ∫ x, InfinitelyDivisible.gaussWeight x * f x ∂ν') : ν = ν' := by
  have h1 : levyMass (0 : E →L[ℝ] E →L[ℝ] ℝ) ν = levyMass 0 ν' := by
    have := isFiniteMeasure_levyMass (0 : E →L[ℝ] E →L[ℝ] ℝ) hν
    have := isFiniteMeasure_levyMass (0 : E →L[ℝ] E →L[ℝ] ℝ) hν'
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_levyMass hν (fun _ => le_rfl) f.continuous f.norm_coe_le_norm,
      integral_levyMass hν' (fun _ => le_rfl) f.continuous f.norm_coe_le_norm]
    simp only [smul_eq_mul, h f]
  rw [← levyMeasureOfMass_levyMass (C := 0) h0, h1, levyMeasureOfMass_levyMass h0']

omit [FiniteDimensional ℝ E] in
theorem hasLevyTriplet_dirac (x : E) : HasLevyTriplet (Measure.dirac x) x 0 0 where
  nonneg t := le_rfl
  symm s t := rfl
  levyIntegrable := levyIntegrable_of_isFiniteMeasure 0
  singleton_zero := rfl
  isProbabilityMeasure := inferInstance
  charFun_eq t := by simp [levyExponent, charFun_dirac]

theorem HasLevyTriplet.isNondegenerate_iff (h : HasLevyTriplet μ b C ν) :
    IsNondegenerate μ ↔ ¬(C = 0 ∧ ν = 0) := by
  constructor
  · rintro hn ⟨rfl, rfl⟩
    exact hn b (h.measure_eq (hasLevyTriplet_dirac b))
  · intro hn x hx
    have := h.unique (hx ▸ hasLevyTriplet_dirac x)
    exact hn this.2

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem IsLevyPair.eq_zero_of_diag (h : IsLevyPair C ν) (h0 : ∀ t, C t t = 0) : C = 0 := by
  ext s t
  have h1 := h0 (s + t)
  simp only [map_add, add_apply, h0, h.symm t s] at h1
  simp only [zero_apply]
  linarith

theorem convPow_affineLaw (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (c : E) (n : ℕ) :
    convPow (affineLaw μ r c) n = affineLaw (convPow μ n) r ((n : ℝ) • c) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_convPow, charFun_affineLaw, charFun_affineLaw, charFun_convPow, mul_pow,
    ← Complex.exp_natCast_mul, real_inner_smul_left]
  push_cast; ring_nf

theorem convPow_mul (μ : Measure E) [IsProbabilityMeasure μ] (m n : ℕ) :
    convPow μ (m * n) = convPow (convPow μ m) n := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  simp only [charFun_convPow, pow_mul]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem affineLaw_one_zero (μ : Measure E) : affineLaw μ 1 0 = μ := by
  simp [affineLaw]

theorem isNondegenerate_convPow (hμ : IsNondegenerate μ) [IsProbabilityMeasure μ] {n : ℕ}
    (hn : n ≠ 0) : IsNondegenerate (convPow μ n) := by
  intro x hx
  obtain ⟨y, hy⟩ := exists_eq_dirac_of_norm_charFun_eq_one (μ := μ) fun t => by
    have h1 := congrArg (fun ρ => ‖charFun ρ t‖) hx
    simp only [charFun_convPow, norm_pow, charFun_dirac, Complex.norm_exp_ofReal_mul_I] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn).1 h1
  exact hμ y hy

end InfinitelyDivisible
