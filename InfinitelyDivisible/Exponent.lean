/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Kernel

/-!
# Lévy–Khintchine exponents

`levyExponent b C ν t = i⟪b, t⟫ − C(t, t)/2 + ∫ (exp(i⟪x, t⟫) − 1 − i⟪radialClip x, t⟫) ν(dx)`.

The main point is `levyExponent_sub_average`: the exponent minus its average over a standard Gaussian
shift is the characteristic function of a finite measure, `levyMass C ν`, whose restriction to the
complement of the origin has density `1 − exp(−‖x‖²/2)` with respect to `ν`. This reduces uniqueness
and convergence of exponents to the corresponding statements about finite measures.

The measure `ν` may charge the origin, on which the exponent does not depend. This allows sums of
laws in place of Lévy measures.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

section Helpers

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

theorem integrable_fun_sub {F : Type*} [NormedAddCommGroup F] {f g : α → F} (hf : Integrable f μ)
    (hg : Integrable g μ) : Integrable (fun x => f x - g x) μ := hf.sub hg

theorem integrable_complexOfReal {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => (f x : ℂ)) μ := hf.ofReal

theorem integrable_half {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun x => (f x : ℂ) / 2) μ := (integrable_complexOfReal hf).div_const 2

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Lévy–Khintchine exponent with drift `b`, Gaussian covariance `C`, and Lévy measure `ν`. -/
noncomputable def levyExponent (b : E) (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) (t : E) : ℂ :=
  ⟪b, t⟫ * I - (C t t : ℂ) / 2 + ∫ x, levyKernel t x ∂ν

/-- The modified covariance `C(s, t) + ∫ ⟪radialClip x, s⟫ ⟪radialClip x, t⟫ ν(dx)`. -/
noncomputable def modifiedCovariance (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) (s t : E) : ℝ :=
  C s t + ∫ x, ⟪radialClip x, s⟫ * ⟪radialClip x, t⟫ ∂ν

/-- A measure for which `min(1, ‖x‖²)` is integrable. -/
def LevyIntegrable (ν : Measure E) : Prop := Integrable levyWeight ν

variable [SecondCountableTopology E] {ν : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ}

omit [SecondCountableTopology E] [InnerProductSpace ℝ E] in
theorem levyIntegrable_of_isFiniteMeasure (ν : Measure E) [IsFiniteMeasure ν] : LevyIntegrable ν :=
  Integrable.of_bound continuous_levyWeight.aestronglyMeasurable 1
    (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (levyWeight_nonneg x)]; exact levyWeight_le_one x)

omit [SecondCountableTopology E] [InnerProductSpace ℝ E] in
theorem LevyIntegrable.gaussWeight (hν : LevyIntegrable ν) : Integrable gaussWeight ν :=
  Integrable.mono hν continuous_gaussWeight.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (levyWeight_nonneg x), Real.norm_of_nonneg (gaussWeight_nonneg x)]
    exact gaussWeight_le_levyWeight x)

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
/-- A continuous function dominated by the Lévy weight is integrable. -/
theorem LevyIntegrable.of_norm_le {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    (hν : LevyIntegrable ν) {f : E → F} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, ‖f x‖ ≤ c * levyWeight x) : Integrable f ν := by
  borelize F
  exact Integrable.mono' (Integrable.const_mul hν c) hf.aestronglyMeasurable (ae_of_all _ hc)

omit [SecondCountableTopology E] in
theorem LevyIntegrable.levyKernel (hν : LevyIntegrable ν) (t : E) :
    Integrable (levyKernel t) ν :=
  hν.of_norm_le (continuous_levyKernel t) (norm_levyKernel_le t)

omit [SecondCountableTopology E] in
theorem LevyIntegrable.modifiedLevyKernel (hν : LevyIntegrable ν) (t : E) : Integrable (modifiedLevyKernel t) ν :=
  hν.of_norm_le (continuous_modifiedLevyKernel t) (norm_modifiedLevyKernel_le t)

omit [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace E] in
theorem norm_inner_radialClip_mul_le (s t x : E) :
    ‖⟪radialClip x, s⟫ * ⟪radialClip x, t⟫‖ ≤ ‖s‖ * ‖t‖ * levyWeight x := by
  rw [norm_mul, ← norm_radialClip_sq]
  calc _ ≤ (‖radialClip x‖ * ‖s‖) * (‖radialClip x‖ * ‖t‖) :=
        mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity)
    _ = _ := by ring

omit [SecondCountableTopology E] in
theorem LevyIntegrable.inner_radialClip_mul (hν : LevyIntegrable ν) (s t : E) :
    Integrable (fun x => ⟪radialClip x, s⟫ * ⟪radialClip x, t⟫) ν :=
  hν.of_norm_le (by fun_prop) (norm_inner_radialClip_mul_le s t)

omit [SecondCountableTopology E] in
theorem LevyIntegrable.one_sub_cos (hν : LevyIntegrable ν) (t : E) :
    Integrable (fun x => 1 - Real.cos ⟪x, t⟫) ν := by
  refine (hν.levyKernel t).re.neg.congr (ae_of_all _ fun x => ?_)
  simp [levyKernel_re]

omit [SecondCountableTopology E] in
/-- The exponent in terms of the modified covariance and the modified kernel. -/
theorem levyExponent_eq_modifiedCovariance (hν : LevyIntegrable ν) (t : E) :
    levyExponent b C ν t = ⟪b, t⟫ * I - (modifiedCovariance C ν t t : ℂ) / 2 + ∫ x, modifiedLevyKernel t x ∂ν := by
  have h1 : ∫ x, modifiedLevyKernel t x ∂ν = ∫ x, levyKernel t x ∂ν +
      ((∫ x, ⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ ∂ν : ℝ) : ℂ) / 2 := by
    have hi : Integrable (fun x => ((⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ : ℝ) : ℂ) / 2) ν :=
      integrable_half (hν.inner_radialClip_mul t t)
    have h2 : ∫ x, ((⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ : ℝ) : ℂ) / 2 ∂ν =
        ((∫ x, ⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ ∂ν : ℝ) : ℂ) / 2 := by
      rw [integral_div, integral_complex_ofReal]
    rw [← h2, ← integral_add (hν.levyKernel t) hi]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [modifiedLevyKernel]; push_cast; ring
  rw [h1, levyExponent, modifiedCovariance]
  push_cast
  ring

omit [BorelSpace E] [SecondCountableTopology E] in
@[simp] theorem levyExponent_zero : levyExponent b C ν 0 = 0 := by simp [levyExponent]

omit [SecondCountableTopology E] in
theorem levyExponent_re (hν : LevyIntegrable ν) (t : E) :
    (levyExponent b C ν t).re = -(C t t / 2 + ∫ x, (1 - Real.cos ⟪x, t⟫) ∂ν) := by
  have h : (∫ x, levyKernel t x ∂ν).re = -∫ x, (1 - Real.cos ⟪x, t⟫) ∂ν := by
    have := integral_re (𝕜 := ℂ) (hν.levyKernel t)
    simp only [RCLike.re_eq_complex_re] at this
    rw [← this, ← integral_neg]
    simp_rw [levyKernel_re]
  have h2 : ((C t t : ℂ) / 2).re = C t t / 2 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [levyExponent, Complex.add_re, Complex.sub_re, h, h2]
  simp
  ring

omit [BorelSpace E] [SecondCountableTopology E] in
theorem integral_one_sub_cos_nonneg (ν : Measure E) (t : E) :
    0 ≤ ∫ x, (1 - Real.cos ⟪x, t⟫) ∂ν :=
  integral_nonneg fun _ => sub_nonneg.2 (Real.cos_le_one _)

omit [SecondCountableTopology E] in
theorem levyExponent_re_nonpos (hν : LevyIntegrable ν) (hC : ∀ t, 0 ≤ C t t) (t : E) :
    (levyExponent b C ν t).re ≤ 0 := by
  rw [levyExponent_re hν]
  linarith [integral_one_sub_cos_nonneg ν t, hC t]

theorem one_sub_cos_two_mul_le (u : ℝ) : 1 - Real.cos (2 * u) ≤ 4 * (1 - Real.cos u) := by
  rw [Real.cos_two_mul]
  nlinarith [sq_nonneg (1 - Real.cos u)]

omit [SecondCountableTopology E] in
/-- Doubling the argument multiplies minus the real part by at most four. -/
theorem neg_levyExponent_re_two_smul_le (hν : LevyIntegrable ν) (t : E) :
    -(levyExponent b C ν ((2 : ℝ) • t)).re ≤ 4 * -(levyExponent b C ν t).re := by
  rw [levyExponent_re hν, levyExponent_re hν, neg_neg, neg_neg, mul_add, ← integral_const_mul]
  refine add_le_add (le_of_eq ?_) (integral_mono (hν.one_sub_cos _)
    ((hν.one_sub_cos t).const_mul 4) fun x => ?_)
  · simp; ring
  · simpa only [inner_smul_right] using one_sub_cos_two_mul_le ⟪x, t⟫

omit [BorelSpace E] [SecondCountableTopology E] in
theorem norm_integral_levyKernel_le (hν : LevyIntegrable ν) (t : E) :
    ‖∫ x, levyKernel t x ∂ν‖ ≤ (3 + 3 * ‖t‖ ^ 2) * ∫ x, levyWeight x ∂ν := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (Integrable.const_mul hν _)
    (ae_of_all _ (norm_levyKernel_le t))

omit [BorelSpace E] [SecondCountableTopology E] in
theorem norm_levyExponent_sub_le (hν : LevyIntegrable ν) (hC : ∀ t, 0 ≤ C t t) (t : E) :
    ‖levyExponent b C ν t - ⟪b, t⟫ * I‖ ≤
      C t t / 2 + (3 + 3 * ‖t‖ ^ 2) * ∫ x, levyWeight x ∂ν := by
  have h : levyExponent b C ν t - ⟪b, t⟫ * I = -((C t t / 2 : ℝ) : ℂ) + ∫ x, levyKernel t x ∂ν := by
    rw [levyExponent]; push_cast; ring
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_integral_levyKernel_le hν t))
  rw [norm_neg, Complex.norm_of_nonneg (by linarith [hC t])]

omit [SecondCountableTopology E] in
/-- The exponent is continuous. -/
theorem continuous_levyExponent (hν : LevyIntegrable ν) : Continuous (levyExponent b C ν) := by
  have h : Continuous fun t => ∫ x, levyKernel t x ∂ν := by
    rw [continuous_iff_continuousAt]
    intro t₀
    refine continuousAt_of_dominated (bound := fun x => (3 + 3 * (‖t₀‖ + 1) ^ 2) * levyWeight x)
      (Eventually.of_forall fun t => (continuous_levyKernel t).aestronglyMeasurable) ?_
      (Integrable.const_mul hν _) (ae_of_all _ fun x => ?_)
    · have : ∀ᶠ t in 𝓝 t₀, ‖t‖ < ‖t₀‖ + 1 :=
        (continuous_norm.tendsto t₀).eventually (gt_mem_nhds (by linarith))
      filter_upwards [this] with t ht
      refine ae_of_all _ fun x => (norm_levyKernel_le t x).trans ?_
      have := levyWeight_nonneg x
      gcongr
    · exact (continuous_levyKernel_uncurry.comp (Continuous.prodMk_left x)).continuousAt
  have h2 : Continuous fun t => (C t t : ℂ) :=
    Complex.continuous_ofReal.comp (C.continuous.clm_apply continuous_id)
  unfold levyExponent
  fun_prop

/-! ### Averages over a Gaussian shift -/

section Gaussian

variable [FiniteDimensional ℝ E]

theorem integrable_norm_sq_stdGaussian : Integrable (fun s : E => ‖s‖ ^ 2) (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable_norm_pow (by norm_num)

theorem integrable_inner_stdGaussian (x : E) : Integrable (fun s : E => ⟪x, s⟫) (stdGaussian E) :=
  (innerSL ℝ x).integrable_comp (IsGaussian.integrable_id (μ := stdGaussian E))

omit [SecondCountableTopology E] in
theorem integral_inner_stdGaussian (x : E) : ∫ s : E, ⟪x, s⟫ ∂(stdGaussian E) = 0 := by
  simpa using integral_strongDual_stdGaussian (innerSL ℝ x)

omit [SecondCountableTopology E] in
theorem integral_cexp_inner_stdGaussian (x : E) :
    ∫ s : E, exp (⟪x, s⟫ * I) ∂(stdGaussian E) = (Real.exp (-(‖x‖ ^ 2 / 2)) : ℂ) := by
  have h := charFun_stdGaussian (E := E) x
  rw [charFun_apply] at h
  simp_rw [real_inner_comm x] at h
  rw [h]; push_cast; ring_nf

theorem integral_levyKernel_add (t x : E) :
    ∫ s, levyKernel (t + s) x ∂(stdGaussian E) =
      levyKernel t x - exp (⟪x, t⟫ * I) * gaussWeight x := by
  have h1 : ∀ s, levyKernel (t + s) x = exp (⟪x, t⟫ * I) * exp (⟪x, s⟫ * I) - 1
      - ⟪radialClip x, t⟫ * I - ⟪radialClip x, s⟫ * I := by
    intro s
    simp only [levyKernel, inner_add_right, ← Complex.exp_add]
    push_cast
    ring_nf
  have hi1 : Integrable (fun s : E => exp (⟪x, s⟫ * I)) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun s => by simp)
  have hi2 : Integrable (fun s : E => (⟪radialClip x, s⟫ : ℂ) * I) (stdGaussian E) :=
    (integrable_inner_stdGaussian (radialClip x)).ofReal.mul_const I
  have h2 : ∫ s : E, (⟪radialClip x, s⟫ : ℂ) * I ∂(stdGaussian E) = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, integral_inner_stdGaussian]; simp
  simp_rw [h1]
  rw [integral_sub (integrable_fun_sub (integrable_fun_sub (hi1.const_mul _) (integrable_const _))
      (integrable_const _)) hi2,
    integral_sub (integrable_fun_sub (hi1.const_mul _) (integrable_const _)) (integrable_const _),
    integral_sub (hi1.const_mul _) (integrable_const _), integral_const_mul,
    integral_cexp_inner_stdGaussian, h2]
  simp only [levyKernel, gaussWeight, integral_const, probReal_univ, one_smul]
  push_cast
  ring

theorem integrable_bilin_stdGaussian (C : E →L[ℝ] E →L[ℝ] ℝ) :
    Integrable (fun s => C s s) (stdGaussian E) := by
  refine Integrable.mono' (integrable_norm_sq_stdGaussian.const_mul ‖C‖)
    (C.continuous.clm_apply continuous_id).aestronglyMeasurable (ae_of_all _ fun s => ?_)
  rw [pow_two, ← mul_assoc]
  exact C.le_opNorm₂ s s

theorem integral_bilin_add_stdGaussian (C : E →L[ℝ] E →L[ℝ] ℝ) (t : E) :
    ∫ s, C (t + s) (t + s) ∂(stdGaussian E) = C t t + ∫ s, C s s ∂(stdGaussian E) := by
  have h1 : ∀ s, C (t + s) (t + s) = C t t + C t s + C.flip t s + C s s := by
    intro s; simp; ring
  have i1 : Integrable (fun s => C t s) (stdGaussian E) :=
    (C t).integrable_comp (IsGaussian.integrable_id (μ := stdGaussian E))
  have i2 : Integrable (fun s => C.flip t s) (stdGaussian E) :=
    (C.flip t).integrable_comp (IsGaussian.integrable_id (μ := stdGaussian E))
  simp_rw [h1]
  rw [integral_add (((integrable_const _).fun_add i1).fun_add i2) (integrable_bilin_stdGaussian C),
    integral_add ((integrable_const _).fun_add i1) i2, integral_add (integrable_const _) i1,
    integral_strongDual_stdGaussian, integral_strongDual_stdGaussian]
  simp

/-- The finite measure `(∫ C(s, s) γ(ds) / 2) δ₀ + (1 − exp(−‖x‖²/2)) ν(dx)`. -/
noncomputable def levyMass (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) : Measure E :=
  ENNReal.ofReal ((∫ s, C s s ∂(stdGaussian E)) / 2) • Measure.dirac 0 +
    ν.withDensity fun x => ENNReal.ofReal (gaussWeight x)

omit [SecondCountableTopology E] in
theorem isFiniteMeasure_levyMass (C : E →L[ℝ] E →L[ℝ] ℝ) (hν : LevyIntegrable ν) :
    IsFiniteMeasure (levyMass C ν) := by
  have : IsFiniteMeasure (ν.withDensity fun x => ENNReal.ofReal (gaussWeight x)) :=
    isFiniteMeasure_withDensity_ofReal hν.gaussWeight.2
  unfold levyMass
  have : IsFiniteMeasure (ENNReal.ofReal ((∫ s, C s s ∂(stdGaussian E)) / 2) •
    (Measure.dirac 0 : Measure E)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

/-- Integrals with respect to `levyMass`. -/
theorem integral_levyMass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hν : LevyIntegrable ν) (hC : ∀ t, 0 ≤ C t t) {f : E → F} (hf : Continuous f)
    [SecondCountableTopology F] {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
    ∫ x, f x ∂(levyMass C ν) =
      ((∫ s, C s s ∂(stdGaussian E)) / 2) • f 0 + ∫ x, gaussWeight x • f x ∂ν := by
  have hfin := isFiniteMeasure_levyMass C hν
  have hi : Integrable f (levyMass C ν) :=
    Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ hc)
  have h0 : 0 ≤ (∫ s, C s s ∂(stdGaussian E)) / 2 :=
    div_nonneg (integral_nonneg fun s => hC s) zero_le_two
  unfold levyMass at hi ⊢
  rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal h0]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul
    (by exact (ENNReal.continuous_ofReal.comp continuous_gaussWeight).measurable)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [ENNReal.toReal_ofReal (gaussWeight_nonneg x)]

theorem integrable_average_levyExponent (hν : LevyIntegrable ν) (hC : ∀ t, 0 ≤ C t t) (t : E) :
    Integrable (fun s => levyExponent b C ν (t + s)) (stdGaussian E) := by
  have hsq : Integrable (fun s : E => ‖t + s‖ ^ 2) (stdGaussian E) := by
    have h : MemLp (fun s : E => t + s) 2 (stdGaussian E) :=
      (memLp_const t).add (IsGaussian.memLp_two_id (μ := stdGaussian E))
    exact h.integrable_norm_pow (by norm_num)
  have hin : Integrable (fun s : E => ⟪b, t + s⟫) (stdGaussian E) := by
    simp_rw [inner_add_right]
    exact (integrable_const _).add (integrable_inner_stdGaussian b)
  have hCi : Integrable (fun s : E => C (t + s) (t + s)) (stdGaussian E) := by
    refine Integrable.mono' (hsq.const_mul ‖C‖) ?_ (ae_of_all _ fun s => ?_)
    · exact ((C.continuous.comp (continuous_const.add continuous_id)).clm_apply
        (continuous_const.add continuous_id)).aestronglyMeasurable
    · rw [pow_two, ← mul_assoc]; exact C.le_opNorm₂ _ _
  have hd : Integrable (fun s => levyExponent b C ν (t + s) - ⟪b, t + s⟫ * I) (stdGaussian E) := by
    refine Integrable.mono' ((hCi.div_const 2).add
      (((integrable_const (3 : ℝ)).add (hsq.const_mul 3)).mul_const (∫ x, levyWeight x ∂ν)))
      ?_ (ae_of_all _ fun s => norm_levyExponent_sub_le hν hC (t + s))
    have := continuous_levyExponent (b := b) (C := C) hν
    exact Continuous.aestronglyMeasurable (by fun_prop)
  simpa using hd.fun_add (hin.ofReal.mul_const I)

/-- **The exponent minus its Gaussian average is the characteristic function of a finite
measure.** -/
theorem levyExponent_sub_average [SFinite ν] (hν : LevyIntegrable ν) (hC : ∀ t, 0 ≤ C t t) (t : E) :
    levyExponent b C ν t - ∫ s, levyExponent b C ν (t + s) ∂(stdGaussian E) =
      charFun (levyMass C ν) t := by
  set γ := stdGaussian E
  have hsq : Integrable (fun s : E => ‖t + s‖ ^ 2) γ := by
    have h : MemLp (fun s : E => t + s) 2 γ :=
      (memLp_const t).add (IsGaussian.memLp_two_id (μ := stdGaussian E))
    exact h.integrable_norm_pow (by norm_num)
  have hin : Integrable (fun s : E => (⟪b, t + s⟫ : ℂ) * I) γ := by
    simp_rw [inner_add_right]
    exact ((integrable_const _).add (integrable_inner_stdGaussian b)).ofReal.mul_const I
  have hCi : Integrable (fun s : E => C (t + s) (t + s)) γ := by
    refine Integrable.mono' (hsq.const_mul ‖C‖) ?_ (ae_of_all _ fun s => ?_)
    · exact ((C.continuous.comp (continuous_const.add continuous_id)).clm_apply
        (continuous_const.add continuous_id)).aestronglyMeasurable
    · rw [pow_two, ← mul_assoc]; exact C.le_opNorm₂ _ _
  have hprod : Integrable (fun p : E × E => levyKernel (t + p.1) p.2) (γ.prod ν) := by
    have hdom : Integrable (fun p : E × E => (3 + 3 * ‖t + p.1‖ ^ 2) * levyWeight p.2) (γ.prod ν) :=
      Integrable.mul_prod ((integrable_const (3 : ℝ)).add (hsq.const_mul 3)) hν
    refine Integrable.mono' hdom ?_ (ae_of_all _ fun p => norm_levyKernel_le _ _)
    exact (continuous_levyKernel_uncurry.comp
      ((continuous_const.add continuous_fst).prodMk continuous_snd)).aestronglyMeasurable
  have hker : Integrable (fun s => ∫ x, levyKernel (t + s) x ∂ν) γ := hprod.integral_prod_left
  have hcf : ∀ x : E, ‖exp (⟪x, t⟫ * I)‖ ≤ 1 := fun x => by simp
  have hgi : Integrable (fun x => exp (⟪x, t⟫ * I) * gaussWeight x) ν := by
    refine hν.of_norm_le (c := 1) (by fun_prop) fun x => ?_
    rw [norm_mul, Complex.norm_of_nonneg (gaussWeight_nonneg x), Complex.norm_exp_ofReal_mul_I]
    exact mul_le_mul_of_nonneg_left (gaussWeight_le_levyWeight x) zero_le_one
  have hswap : ∫ s, ∫ x, levyKernel (t + s) x ∂ν ∂γ =
      ∫ x, levyKernel t x ∂ν - ∫ x, exp (⟪x, t⟫ * I) * gaussWeight x ∂ν := by
    rw [integral_integral_swap hprod, ← integral_sub (hν.levyKernel t) hgi]
    simp_rw [γ, integral_levyKernel_add]
  have hb : ∫ s, (⟪b, t + s⟫ : ℂ) * I ∂γ = ⟪b, t⟫ * I := by
    rw [integral_mul_const, integral_complex_ofReal]
    simp_rw [inner_add_right]
    rw [integral_add (integrable_const _) (integrable_inner_stdGaussian b),
      integral_inner_stdGaussian]
    simp
  have hCa : ∫ s, (C (t + s) (t + s) : ℂ) / 2 ∂γ =
      (C t t : ℂ) / 2 + ((∫ s, C s s ∂γ : ℝ) : ℂ) / 2 := by
    rw [integral_div, integral_complex_ofReal, integral_bilin_add_stdGaussian]
    push_cast; ring
  have hCi2 : Integrable (fun s : E => (C (t + s) (t + s) : ℂ) / 2) γ := integrable_half hCi
  have havg : ∫ s, levyExponent b C ν (t + s) ∂γ = ⟪b, t⟫ * I - ((C t t : ℂ) / 2 +
      ((∫ s, C s s ∂γ : ℝ) : ℂ) / 2) +
      (∫ x, levyKernel t x ∂ν - ∫ x, exp (⟪x, t⟫ * I) * gaussWeight x ∂ν) := by
    unfold levyExponent
    rw [integral_add (integrable_fun_sub hin hCi2) hker, integral_sub hin hCi2, hb, hswap, hCa]
  rw [havg, charFun_apply, integral_levyMass hν hC (by fun_prop) hcf, levyExponent]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.real_smul]
  have : ∀ x : E, (gaussWeight x : ℂ) * exp (⟪x, t⟫ * I) = exp (⟪x, t⟫ * I) * gaussWeight x :=
    fun x => mul_comm _ _
  simp_rw [this]
  push_cast
  ring

end Gaussian

end InfinitelyDivisible
