/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Exponent
import InfinitelyDivisible.MeasureLimits

/-!
# Existence of laws with a given Lévy–Khintchine exponent

`exists_charFun_eq_exp_levyExponent`: for every drift `b`, nonnegative covariance `C`, and measure `ν`
with `∫ min(1, ‖x‖²) dν < ∞`, there is a probability measure with characteristic function
`exp (levyExponent b C ν)`.

The compound Poisson part is a limit of convolution powers, `convPow`, and small jumps are added by
Lévy's continuity theorem.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The `n`-fold convolution power of a measure. -/
noncomputable def convPow (μ : Measure E) : ℕ → Measure E
  | 0 => Measure.dirac 0
  | n + 1 => (convPow μ n).conv μ

variable [SecondCountableTopology E]

instance isProbabilityMeasure_convPow (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (convPow μ n) := by
  induction n with
  | zero => unfold convPow; infer_instance
  | succ n ih => unfold convPow; infer_instance

theorem charFun_convPow (μ : Measure E) [IsProbabilityMeasure μ] (n : ℕ) (t : E) :
    charFun (convPow μ n) t = charFun μ t ^ n := by
  induction n with
  | zero => simp [convPow]
  | succ n ih => rw [convPow, charFun_conv, ih, pow_succ]

variable [FiniteDimensional ℝ E]

/-- Compound Poisson laws. -/
theorem exists_charFun_compoundPoisson (ν : Measure E) [IsFiniteMeasure ν] :
    ∃ P : ProbabilityMeasure E, ∀ t, charFun (P : Measure E) t =
      exp (∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ν) := by
  set m : ℝ := ν.real univ with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  -- the law that puts mass `ν / k` outside the origin
  let R : ℕ → Measure E := fun k =>
    ENNReal.ofReal (1 - m / k) • Measure.dirac 0 + ENNReal.ofReal (1 / k) • ν
  have hexp : ∀ t : E, Integrable (fun x => exp (⟪x, t⟫ * I)) ν := fun t =>
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by simp)
  have hint : ∀ t : E, ∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ν = ∫ x, exp (⟪x, t⟫ * I) ∂ν - m := by
    intro t
    rw [integral_sub (hexp t) (integrable_const _)]
    simp [hm]
  have hR : ∀ k : ℕ, m < k → IsProbabilityMeasure (R k) ∧
      ∀ t, charFun (R k) t = 1 + (∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ν) / k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := hm0.trans_lt hk
    have h1 : 0 ≤ 1 - m / k := by rw [sub_nonneg, div_le_one hk0]; exact hk.le
    have h2 : (0 : ℝ) ≤ 1 / k := by positivity
    have hνu : ν univ = ENNReal.ofReal m := by rw [hm, ofReal_measureReal]
    constructor
    · constructor
      simp only [R, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, hνu]
      rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_add h1 (by positivity)]
      have : 1 - m / k + 1 / k * m = 1 := by ring
      rw [this, ENNReal.ofReal_one]
    · intro t
      have i1 : Integrable (fun x : E => exp (⟪x, t⟫ * I))
          (ENNReal.ofReal (1 - m / k) • Measure.dirac 0) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have i2 : Integrable (fun x : E => exp (⟪x, t⟫ * I)) (ENNReal.ofReal (1 / k) • ν) :=
        (hexp t).smul_measure ENNReal.ofReal_ne_top
      rw [charFun_apply, integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure,
        integral_dirac, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, hint]
      have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        Complex.real_smul]
      generalize ∫ x : E, exp (⟪x, t⟫ * I) ∂ν = J
      push_cast
      field_simp
      ring
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt m
  have hge : ∀ n : ℕ, m < ((n + k₀ : ℕ) : ℝ) := fun n =>
    hk₀.trans_le (by exact_mod_cast Nat.le_add_left k₀ n)
  let P : ℕ → ProbabilityMeasure E := fun n =>
    ⟨convPow (R (n + k₀)) (n + k₀), by
      have := (hR (n + k₀) (hge n)).1
      infer_instance⟩
  have hlim : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop
      (𝓝 (exp (∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ν))) := by
    intro t
    have h := (Complex.tendsto_one_add_div_pow_exp (∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ν)).comp
      (tendsto_add_atTop_nat k₀)
    refine h.congr fun n => ?_
    have h1 := (hR (n + k₀) (hge n)).1
    change _ = charFun (convPow (R (n + k₀)) (n + k₀)) t
    rw [charFun_convPow, (hR (n + k₀) (hge n)).2 t]
    rfl
  have hcont : Continuous fun t : E => exp (∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ν) := by
    simp_rw [hint, ← charFun_apply]
    have := continuous_charFun (μ := ν)
    fun_prop
  obtain ⟨Q, hQ, -⟩ := exists_probabilityMeasure_of_tendsto_charFun hcont.continuousAt hlim
  exact ⟨Q, congrFun hQ⟩

/-- Centered Gaussian laws with a given covariance form. -/
theorem exists_charFun_gaussian (C : E →L[ℝ] E →L[ℝ] ℝ) (hC : ∀ t, 0 ≤ C t t) :
    ∃ P : ProbabilityMeasure E, ∀ t, charFun (P : Measure E) t = exp (-(C t t : ℂ) / 2) := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let S : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun i j => (C (e i) (e j) + C (e j) (e i)) / 2
  have hquad : ∀ x : Fin (Module.finrank ℝ E) → ℝ,
      x ⬝ᵥ S.mulVec x = C (∑ i, x i • e i) (∑ i, x i • e i) := by
    intro x
    have h1 : C (∑ i, x i • e i) (∑ i, x i • e i) = ∑ i, ∑ j, x i * x j * C (e i) (e j) := by
      have h0 : ∀ y : E, C (∑ i, x i • e i) y = ∑ i, x i * C (e i) y := fun y => by
        change (ContinuousLinearMap.apply ℝ ℝ y) (C (∑ i, x i • e i)) = _
        simp only [map_sum, map_smul]
        rfl
      rw [h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; ring
    have h2 : ∑ i, ∑ j, x i * x j * C (e j) (e i) = ∑ i, ∑ j, x i * x j * C (e i) (e j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h3 : x ⬝ᵥ S.mulVec x = (∑ i, ∑ j, x i * x j * C (e i) (e j) +
        ∑ i, ∑ j, x i * x j * C (e j) (e i)) / 2 := by
      simp only [dotProduct, Matrix.mulVec, S, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h3, h2, h1]; ring
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j
      change star (S j i) = S i j
      simp only [S, star_trivial, add_comm]
    · have := hC (∑ i, x i • e i)
      rw [← hquad] at this
      simpa only [star_trivial] using this
  have hmeas : Measurable e.repr.symm := e.repr.symm.continuous.measurable
  refine ⟨⟨(multivariateGaussian 0 S).map e.repr.symm,
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance⟩, fun t => ?_⟩
  have h1 : charFun ((multivariateGaussian 0 S).map e.repr.symm) t =
      charFun (multivariateGaussian 0 S) (e.repr t) := by
    rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop), charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have : ⟪e.repr.symm x, t⟫ = ⟪x, e.repr t⟫ := by
      rw [← e.repr.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    simp only [this]
  change charFun ((multivariateGaussian 0 S).map e.repr.symm) t = _
  rw [h1, charFun_multivariateGaussian hS, hquad]
  have h2 : ∑ i, (e.repr t) i • e i = t := e.sum_repr t
  rw [h2]
  simp [neg_div]

omit [FiniteDimensional ℝ E] in
theorem exists_charFun_mul {P Q : ProbabilityMeasure E} :
    ∃ R : ProbabilityMeasure E, ∀ t, charFun (R : Measure E) t =
      charFun (P : Measure E) t * charFun (Q : Measure E) t :=
  ⟨⟨(P : Measure E).conv Q, inferInstance⟩, fun t => charFun_conv t⟩

omit [FiniteDimensional ℝ E] in
theorem integrable_radialClip (ν : Measure E) [IsFiniteMeasure ν] : Integrable (radialClip : E → E) ν :=
  Integrable.of_bound continuous_radialClip.aestronglyMeasurable 1 (ae_of_all _ norm_radialClip_le_one)

theorem integral_levyKernel_of_isFiniteMeasure (ν : Measure E) [IsFiniteMeasure ν] (t : E) :
    ∫ x, levyKernel t x ∂ν = ∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ν - ⟪∫ x, radialClip x ∂ν, t⟫ * I := by
  have h1 : Integrable (fun x : E => exp (⟪x, t⟫ * I) - 1) ν :=
    Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x => by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I]; norm_num)
  have h2 : Integrable (fun x : E => ⟪radialClip x, t⟫) ν := (integrable_radialClip ν).inner_const t
  have h3 : Integrable (fun x : E => (⟪radialClip x, t⟫ : ℂ) * I) ν :=
    (integrable_complexOfReal h2).mul_const I
  have h4 : ⟪∫ x, radialClip x ∂ν, t⟫ = ∫ x, ⟪radialClip x, t⟫ ∂ν := by
    rw [real_inner_comm, ← integral_inner (integrable_radialClip ν)]
    exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)
  simp only [levyKernel]
  rw [integral_sub h1 h3, integral_mul_const, integral_complex_ofReal, h4]

theorem exists_charFun_eq_exp_of_isFiniteMeasure (b : E) (C : E →L[ℝ] E →L[ℝ] ℝ)
    (hC : ∀ t, 0 ≤ C t t) (ν : Measure E) [IsFiniteMeasure ν] :
    ∃ P : ProbabilityMeasure E, ∀ t, charFun (P : Measure E) t = exp (levyExponent b C ν t) := by
  obtain ⟨P₁, h₁⟩ := exists_charFun_compoundPoisson ν
  obtain ⟨P₂, h₂⟩ := exists_charFun_gaussian C hC
  obtain ⟨P₃, h₃⟩ := exists_charFun_mul (P := P₁) (Q := P₂)
  obtain ⟨P₄, h₄⟩ := exists_charFun_mul (P := P₃)
    (Q := ⟨Measure.dirac (b - ∫ x, radialClip x ∂ν), inferInstance⟩)
  refine ⟨P₄, fun t => ?_⟩
  rw [h₄, h₃, h₁, h₂]
  change _ * charFun (Measure.dirac (b - ∫ x, radialClip x ∂ν)) t = _
  rw [charFun_dirac, ← Complex.exp_add, ← Complex.exp_add, levyExponent,
    integral_levyKernel_of_isFiniteMeasure, inner_sub_left]
  generalize ∫ x : E, (exp (⟪x, t⟫ * I) - 1) ∂ν = J
  push_cast
  ring_nf

/-- **Existence in the Lévy–Khintchine formula.** -/
theorem exists_charFun_eq_exp_levyExponent (b : E) {C : E →L[ℝ] E →L[ℝ] ℝ}
    (hC : ∀ t, 0 ≤ C t t) {ν : Measure E} (hν : LevyIntegrable ν) :
    ∃ P : ProbabilityMeasure E, ∀ t, charFun (P : Measure E) t = exp (levyExponent b C ν t) := by
  let A : ℕ → Set E := fun n => {x | 1 / ((n : ℝ) + 1) ≤ levyWeight x}
  have hA : ∀ n, MeasurableSet (A n) := fun n =>
    (isClosed_le continuous_const continuous_levyWeight).measurableSet
  have hfin : ∀ n, IsFiniteMeasure (ν.restrict (A n)) := by
    intro n
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact Integrable.measure_ge_lt_top hν (by positivity)
  have hmono : Monotone A := by
    intro m n hmn x hx
    change 1 / ((m : ℝ) + 1) ≤ levyWeight x at hx
    change 1 / ((n : ℝ) + 1) ≤ levyWeight x
    refine le_trans ?_ hx
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    gcongr
  have hU : ⋃ n, A n = {0}ᶜ := by
    ext x
    simp only [mem_iUnion, A, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨n, hn⟩ rfl
      rw [levyWeight_zero] at hn
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (levyWeight_pos hx)
      exact ⟨n, hn.le⟩
  have hker : ∀ t, Tendsto (fun n => levyExponent b C (ν.restrict (A n)) t) atTop
      (𝓝 (levyExponent b C ν t)) := by
    intro t
    have h1 := tendsto_setIntegral_of_monotone (μ := ν) hA hmono
      (f := levyKernel t) (hν.levyKernel t).integrableOn
    have h2 : ∫ x in ⋃ n, A n, levyKernel t x ∂ν = ∫ x, levyKernel t x ∂ν := by
      rw [hU]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      have : x = 0 := by simpa using hx
      rw [this, levyKernel_zero_right]
    rw [h2] at h1
    exact tendsto_const_nhds.add h1
  choose P hP using fun n => exists_charFun_eq_exp_of_isFiniteMeasure b C hC (ν.restrict (A n))
  have hcont : Continuous fun t => exp (levyExponent b C ν t) :=
    Complex.continuous_exp.comp (continuous_levyExponent hν)
  obtain ⟨Q, hQ, -⟩ := exists_probabilityMeasure_of_tendsto_charFun hcont.continuousAt
    (P := P) fun t => by
      simp_rw [hP]
      exact (Complex.continuous_exp.tendsto _).comp (hker t)
  exact ⟨Q, congrFun hQ⟩

end InfinitelyDivisible
