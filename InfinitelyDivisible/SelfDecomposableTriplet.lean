/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.SelfDecomposable

/-!
# Lévy measures of self-decomposable laws

* `HasLevyTriplet.isSelfDecomposable_iff`: a law with Lévy measure `ν` is self-decomposable iff
  `ν` decreases under contractions, that is, `ν (c⁻¹ • B) ≤ ν B` for `0 < c < 1`; the drift and the
  Gaussian part are arbitrary;
* `IsSelfDecomposable.of_tendsto`, `IsSelfDecomposable.of_charFun_mul`, and
  `IsSelfDecomposable.affineLaw`: weak limits, sums, and affine images.

See Gnedenko and Kolmogorov (1968), §30; Sato (1999), §15.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {b b' : E} {C C' : E →L[ℝ] E →L[ℝ] ℝ}
  {ν ν' : Measure E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem LevyIntegrable.add (h : LevyIntegrable ν) (h' : LevyIntegrable ν') :
    LevyIntegrable (ν + ν') := Integrable.add_measure h h'

omit [FiniteDimensional ℝ E] in
theorem levyExponent_add (h : LevyIntegrable ν) (h' : LevyIntegrable ν') (t : E) :
    levyExponent (b + b') (C + C') (ν + ν') t = levyExponent b C ν t + levyExponent b' C' ν' t := by
  have h1 : (C + C') t t = C t t + C' t t := rfl
  rw [levyExponent, levyExponent, levyExponent,
    integral_add_measure (h.levyKernel t) (h'.levyKernel t), h1, inner_add_left]
  push_cast; ring

omit [FiniteDimensional ℝ E] in
/-- Independent sums add the triplets. -/
theorem HasLevyTriplet.of_charFun_mul [IsProbabilityMeasure μ] {μ₁ μ₂ : Measure E}
    (h₁ : HasLevyTriplet μ₁ b C ν) (h₂ : HasLevyTriplet μ₂ b' C' ν')
    (h : ∀ t, charFun μ t = charFun μ₁ t * charFun μ₂ t) :
    HasLevyTriplet μ (b + b') (C + C') (ν + ν') where
  nonneg t := add_nonneg (h₁.nonneg t) (h₂.nonneg t)
  symm s t := congrArg₂ (· + ·) (h₁.symm s t) (h₂.symm s t)
  levyIntegrable := h₁.levyIntegrable.add h₂.levyIntegrable
  singleton_zero := by simp [h₁.singleton_zero, h₂.singleton_zero]
  isProbabilityMeasure := inferInstance
  charFun_eq t := by
    rw [h, h₁.charFun_eq, h₂.charFun_eq, ← Complex.exp_add,
      levyExponent_add h₁.levyIntegrable h₂.levyIntegrable]

/-- **The Lévy measures of self-decomposable laws** are those that decrease under contractions. -/
theorem HasLevyTriplet.isSelfDecomposable_iff (h : HasLevyTriplet μ b C ν) :
    IsSelfDecomposable μ ↔ ∀ c ∈ Ioo (0 : ℝ) 1, ν.map (c • ·) ≤ ν := by
  have := h.isProbabilityMeasure
  constructor
  · intro hs c hc
    obtain ⟨ρ, hρ, h1⟩ := hs.exists_isInfinitelyDivisible ⟨hc.1.le, hc.2⟩
    obtain ⟨b', C', ν', h2⟩ := isInfinitelyDivisible_iff.1 hρ
    have h3 := (h.affineLaw hc.1.ne' 0).of_charFun_mul (μ := μ) h2 fun t => by
      rw [charFun_affineLaw, h1, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        one_mul, mul_div_cancel₀ _ (hs.charFun_ne_zero _)]
    conv_rhs => rw [(h.unique h3).2.2]
    exact Measure.le_add_right le_rfl
  · intro hν
    refine isSelfDecomposable_iff_charFun.2 fun c hc => ?_
    have h1 := h.affineLaw hc.1.ne' 0
    have := h.toIsLevyPair.sigmaFinite
    have := h1.toIsLevyPair.sigmaFinite
    -- the difference of the Lévy measures, through densities
    set f := (ν.map (c • ·)).rnDeriv ν
    have hf : Measurable f := Measure.measurable_rnDeriv _ _
    have hac : ν.map (c • ·) ≪ ν := Measure.absolutelyContinuous_of_le (hν c hc)
    have hle : f ≤ᵐ[ν] 1 := Measure.rnDeriv_le_one_of_le (hν c hc)
    set ν' := ν.withDensity (1 - f)
    have hsum : ν.map (c • ·) + ν' = ν := by
      rw [← Measure.withDensity_rnDeriv_eq _ _ hac, ← withDensity_add_left hf]
      conv_rhs => rw [← withDensity_one (μ := ν)]
      refine withDensity_congr_ae (hle.mono fun x hx => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
      exact add_tsub_cancel_of_le hx
    have hle' : ν' ≤ ν := by
      conv_rhs => rw [← hsum]
      exact Measure.le_add_left le_rfl
    have hc2 : 0 ≤ 1 - c ^ 2 := sub_nonneg.2 (pow_le_one₀ hc.1.le hc.2.le)
    have hC : c ^ 2 • C + (1 - c ^ 2) • C = C := by
      ext s t
      change c ^ 2 * C s t + (1 - c ^ 2) * C s t = C s t
      ring
    have hpair : IsLevyPair ((1 - c ^ 2) • C) ν' :=
      { nonneg := fun t => mul_nonneg hc2 (h.nonneg t)
        symm := fun s t => congrArg (fun x => (1 - c ^ 2) * x) (h.symm s t)
        levyIntegrable := Integrable.mono_measure h.levyIntegrable hle'
        singleton_zero := le_antisymm ((hle' _).trans h.singleton_zero.le) zero_le }
    obtain ⟨ρ, hρ⟩ := hpair.exists_hasLevyTriplet (b - (c • b + 0 + scaleDrift ν c))
    refine ⟨ρ, hρ.isProbabilityMeasure, fun t => ?_⟩
    have h2 := h1.charFun_eq t
    rw [charFun_affineLaw, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      one_mul] at h2
    rw [h2, hρ.charFun_eq, ← Complex.exp_add,
      ← levyExponent_add h1.levyIntegrable hρ.levyIntegrable, h.charFun_eq, hsum, add_sub_cancel, hC]

/-- Weak limits of self-decomposable laws are self-decomposable. -/
theorem IsSelfDecomposable.of_tendsto {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : ∀ n, IsSelfDecomposable (P n : Measure E)) (h : Tendsto P atTop (𝓝 Q)) :
    IsSelfDecomposable (Q : Measure E) := by
  obtain ⟨b, C, ν, hQ⟩ := isInfinitelyDivisible_iff.1
    (IsInfinitelyDivisible.of_tendsto (fun n => (hP n).isInfinitelyDivisible) h)
  have hne : ∀ t, charFun (Q : Measure E) t ≠ 0 := fun t => by
    rw [hQ.charFun_eq]; exact Complex.exp_ne_zero _
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 h
  refine isSelfDecomposable_iff_charFun.2 fun c hc => ?_
  choose ρ hρ h2 using fun n => isSelfDecomposable_iff_charFun.1 (hP n) c hc
  have h3 : ∀ t, Tendsto (fun n => charFun (ρ n) t) atTop
      (𝓝 (charFun (Q : Measure E) t / charFun (Q : Measure E) (c • t))) := fun t => by
    refine ((h1 t).div (h1 (c • t)) (hne _)).congr' ?_
    filter_upwards [(h1 (c • t)).eventually_ne (hne _)] with n hn
    rw [Pi.div_apply, h2, mul_div_cancel_left₀ _ hn]
  have hcont : Continuous fun t : E => charFun (Q : Measure E) t / charFun (Q : Measure E) (c • t) := by
    have hc := continuous_charFun (μ := (Q : Measure E))
    exact hc.div (hc.comp (continuous_const_smul c)) fun t => hne _
  obtain ⟨R, hR, -⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (P := fun n => ⟨ρ n, hρ n⟩) hcont.continuousAt h3
  refine ⟨R, inferInstance, fun t => ?_⟩
  rw [congrFun hR t, mul_div_cancel₀ _ (hne _)]

/-- Sums of independent variables with self-decomposable laws have self-decomposable laws. -/
theorem IsSelfDecomposable.conv {μ' : Measure E} (h : IsSelfDecomposable μ)
    (h' : IsSelfDecomposable μ') : IsSelfDecomposable (μ.conv μ') := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  refine isSelfDecomposable_iff_charFun.2 fun c hc => ?_
  obtain ⟨ρ, hρ, h1⟩ := isSelfDecomposable_iff_charFun.1 h c hc
  obtain ⟨ρ', hρ', h2⟩ := isSelfDecomposable_iff_charFun.1 h' c hc
  refine ⟨ρ.conv ρ', inferInstance, fun t => ?_⟩
  simp only [charFun_conv]
  rw [h1, h2]; ring

/-- Affine images of self-decomposable laws are self-decomposable. -/
theorem IsSelfDecomposable.affineLaw (h : IsSelfDecomposable μ) (r : ℝ) (a : E) :
    IsSelfDecomposable (affineLaw μ r a) := by
  have := h.isProbabilityMeasure
  refine isSelfDecomposable_iff_charFun.2 fun c hc => ?_
  obtain ⟨ρ, hρ, h1⟩ := isSelfDecomposable_iff_charFun.1 h c hc
  refine ⟨InfinitelyDivisible.affineLaw ρ r ((1 - c) • a), inferInstance, fun t => ?_⟩
  simp only [charFun_affineLaw, h1 (r • t), smul_comm c r t, real_inner_smul_left,
    real_inner_smul_right]
  have h2 : exp (⟪a, t⟫ * I) = exp ((c * ⟪a, t⟫ : ℝ) * I) * exp (((1 - c) * ⟪a, t⟫ : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [h2]; ring

end InfinitelyDivisible
