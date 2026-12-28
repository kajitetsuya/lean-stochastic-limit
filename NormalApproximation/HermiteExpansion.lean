/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import NormalApproximation.EdgeworthCharFun

/-!
# Hermite polynomials times the normal density

`toHermite p` replaces the powers in a polynomial `p` by Hermite polynomials. The function
`toHermite p` times the normal density has the Fourier transform `p (i t) exp (-t² / 2)`
(`integral_exp_mul_hermiteDensity`), which turns the expansion of a characteristic function into an
expansion of densities and distribution functions. `edgeworthDensity` is the density of the
Edgeworth expansion.
-/

open MeasureTheory ProbabilityTheory Finset Filter InfinitelyDivisible
open scoped Topology Polynomial FourierTransform Nat

namespace NormalApproximation

/-- The Hermite polynomial of order `n`, with real coefficients. -/
noncomputable def hermiteReal (n : ℕ) : ℝ[X] := (Polynomial.hermite n).map (Int.castRingHom ℝ)

@[simp]
theorem hermiteReal_zero : hermiteReal 0 = 1 := by simp [hermiteReal]

theorem hermiteReal_succ (n : ℕ) :
    hermiteReal (n + 1) = Polynomial.X * hermiteReal n - Polynomial.derivative (hermiteReal n) := by
  simp [hermiteReal, Polynomial.hermite_succ, Polynomial.derivative_map]

/-- The normal density. -/
theorem gaussianPDFReal_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [gaussianPDFReal]; simp; ring_nf; simp

theorem hasDerivAt_gaussianPDFReal (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have h : HasDerivAt (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)))
      ((√(2 * Real.pi))⁻¹ * (Real.exp (-(x ^ 2 / 2)) * -x)) x := by
    refine HasDerivAt.const_mul _ (HasDerivAt.exp ?_)
    have := (((hasDerivAt_id x).pow 2).div_const 2).neg
    refine this.congr_deriv ?_
    simp
  rw [show gaussianPDFReal 0 1 = fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) from
    funext gaussianPDFReal_eq]
  exact h.congr_deriv (by ring)

theorem continuous_gaussianPDFReal : Continuous (gaussianPDFReal 0 1) := by
  rw [show gaussianPDFReal 0 1 = _ from funext gaussianPDFReal_eq]; fun_prop

theorem integrable_eval_mul_gaussian (p : ℝ[X]) :
    Integrable fun x => p.eval x * gaussianPDFReal 0 1 x := by
  have hpow : ∀ n : ℕ, Integrable fun x : ℝ => x ^ n * gaussianPDFReal 0 1 x := fun n => by
    have h1 : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 1) :=
      integrable_pow_of_memLp' (memLp_id_gaussianReal' n (by simp)) le_rfl
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at h1
    refine ((integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).1 h1).congr (ae_of_all _ fun t => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul, mul_comm]
  simp only [Polynomial.eval_eq_sum_range, sum_mul]
  exact integrable_finsetSum _ fun n _ => ((hpow n).const_mul (p.coeff n)).congr
    (ae_of_all _ fun x => by ring)

theorem exists_abs_eval_mul_gaussian_le (p : ℝ[X]) :
    ∃ C, 0 < C ∧ ∀ x, |p.eval x * gaussianPDFReal 0 1 x| ≤ C := by
  have hpow : ∀ n : ℕ, ∃ C, 0 ≤ C ∧ ∀ x : ℝ, |x ^ n * gaussianPDFReal 0 1 x| ≤ C := fun n => by
    refine ⟨(√(2 * Real.pi))⁻¹ * (n ! : ℕ) * Real.exp 1, by positivity, fun x => ?_⟩
    rw [gaussianPDFReal_eq, abs_mul, abs_pow, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : 0 ≤ (√(2 * Real.pi))⁻¹)]
    have h1 := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
    have hn : (0 : ℝ) < (n ! : ℕ) := by exact_mod_cast n.factorial_pos
    rw [div_le_iff₀ hn] at h1
    have h2 : Real.exp |x| * Real.exp (-(x ^ 2 / 2)) ≤ Real.exp 1 := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    calc _ ≤ (Real.exp |x| * (n ! : ℕ)) * ((√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) := by gcongr
      _ = (√(2 * Real.pi))⁻¹ * (n ! : ℕ) * (Real.exp |x| * Real.exp (-(x ^ 2 / 2))) := by ring
      _ ≤ _ := by gcongr
  choose C hC0 hC using hpow
  refine ⟨∑ n ∈ range (p.natDegree + 1), |p.coeff n| * C n + 1, by
    have : 0 ≤ ∑ n ∈ range (p.natDegree + 1), |p.coeff n| * C n :=
      sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (hC0 n)
    linarith, fun x => ?_⟩
  rw [Polynomial.eval_eq_sum_range, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => ?_).trans (lt_add_one _).le)
  rw [mul_assoc, abs_mul]
  exact mul_le_mul_of_nonneg_left (hC n x) (abs_nonneg _)

theorem hasDerivAt_hermite_mul_gaussian (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x => (hermiteReal n).eval x * gaussianPDFReal 0 1 x)
      (-((hermiteReal (n + 1)).eval x * gaussianPDFReal 0 1 x)) x := by
  refine (((hermiteReal n).hasDerivAt x).mul (hasDerivAt_gaussianPDFReal x)).congr_deriv ?_
  rw [hermiteReal_succ]; simp; ring

theorem tendsto_eval_mul_gaussian (p : ℝ[X]) :
    Tendsto (fun x => p.eval x * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  obtain ⟨C, hC, h⟩ := exists_abs_eval_mul_gaussian_le (Polynomial.X * p)
  have h1 : Tendsto (fun x : ℝ => C * |x|⁻¹) atBot (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_abs_atBot_atTop).const_mul C
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_lt_atBot 0] with x hx
  have h2 := h x
  rw [Polynomial.eval_mul, Polynomial.eval_X, mul_assoc, abs_mul] at h2
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (abs_pos.2 hx.ne)]
  linarith

/-- The distribution function of a Hermite polynomial times the normal density. -/
theorem integral_Iic_hermite_succ (n : ℕ) (x : ℝ) :
    ∫ y in Set.Iic x, (hermiteReal (n + 1)).eval y * gaussianPDFReal 0 1 y =
      -((hermiteReal n).eval x * gaussianPDFReal 0 1 x) := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := x)
    (f := fun x => (hermiteReal n).eval x * gaussianPDFReal 0 1 x)
    (fun y _ => hasDerivAt_hermite_mul_gaussian n y)
    (integrable_eval_mul_gaussian (hermiteReal (n + 1))).neg.integrableOn (tendsto_eval_mul_gaussian _)
  rw [integral_neg, sub_zero] at h
  linarith

/-- The Fourier transform of a Hermite polynomial times the normal density. -/
theorem integral_exp_mul_hermite (n : ℕ) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (t * x * Complex.I) *
        (((hermiteReal n).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) =
      (t * Complex.I) ^ n * Real.exp (-(t ^ 2 / 2)) := by
  induction n with
  | zero =>
    have h := charFun_gaussianReal (μ := 0) (v := 1) t
    rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero] at h
    simp only [hermiteReal_zero, Polynomial.eval_one, one_mul, pow_zero]
    rw [show ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) = Complex.exp (t * (0 : ℝ) * Complex.I -
      ((1 : NNReal) : ℝ) * t ^ 2 / 2) by push_cast; congr 1; simp, ← h]
    exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_comm])
  | succ n ih =>
    have hint : ∀ m, Integrable fun x : ℝ => Complex.exp (t * x * Complex.I) *
        (((hermiteReal m).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) := fun m => by
      have h1 : Integrable fun x : ℝ => (((hermiteReal m).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) :=
        (integrable_eval_mul_gaussian (hermiteReal m)).ofReal
      refine h1.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul h1.1)
        (ae_of_all _ fun x => ?_)
      rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hu : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (t * x * Complex.I))
        (t * Complex.I * Complex.exp (t * x * Complex.I)) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => (t * x * Complex.I : ℂ)) (t * Complex.I) x := by
        have := (((hasDerivAt_id x).ofReal_comp).const_mul (t : ℂ)).mul_const Complex.I
        simpa using this
      exact h1.cexp.congr_deriv (by ring)
    have hv : ∀ x : ℝ, HasDerivAt
        (fun x : ℝ => (((hermiteReal n).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ))
        (-(((hermiteReal (n + 1)).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ)) x := fun x => by
      have := (hasDerivAt_hermite_mul_gaussian n x).ofReal_comp
      rwa [Complex.ofReal_neg] at this
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
      ((hint (n + 1)).neg.congr (ae_of_all _ fun x => by simp))
      (((hint n).const_mul (t * Complex.I)).congr (ae_of_all _ fun x => by simp; ring))
      (hint n)
    simp only [mul_neg, integral_neg, neg_inj, mul_assoc (t * Complex.I : ℂ)] at h
    rw [h, integral_const_mul, ih, pow_succ']; ring

/-- Replace the powers in a polynomial by Hermite polynomials. -/
noncomputable def toHermite (p : ℝ[X]) : ℝ[X] :=
  ∑ m ∈ range (p.natDegree + 1), Polynomial.C (p.coeff m) * hermiteReal m

theorem integral_exp_mul_toHermite (p : ℝ[X]) (t : ℝ) :
    ∫ x : ℝ, Complex.exp (t * x * Complex.I) *
        (((toHermite p).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) =
      Polynomial.aeval (t * Complex.I) p * Real.exp (-(t ^ 2 / 2)) := by
  have hint : ∀ m, Integrable fun x : ℝ => Complex.exp (t * x * Complex.I) *
      (((hermiteReal m).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) := fun m => by
    have h1 : Integrable fun x : ℝ => (((hermiteReal m).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) :=
      (integrable_eval_mul_gaussian (hermiteReal m)).ofReal
    refine h1.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul h1.1)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : ∀ x : ℝ, Complex.exp (t * x * Complex.I) *
      (((toHermite p).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) =
      ∑ m ∈ range (p.natDegree + 1), (p.coeff m : ℂ) * (Complex.exp (t * x * Complex.I) *
        (((hermiteReal m).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ)) := fun x => by
    rw [toHermite, Polynomial.eval_finsetSum, sum_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]; push_cast; ring
  simp only [h1]
  rw [integral_finsetSum _ fun m _ => (hint m).const_mul _, Polynomial.aeval_eq_sum_range, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_exp_mul_hermite, Algebra.smul_def]
  simp [mul_assoc]

/-! ### The Edgeworth expansion of a density -/

/-- The polynomial factor of the Edgeworth expansion of order `J`, at the scale `s = n ^ (-1 / 2)`. -/
noncomputable def edgeworthFactor (μ : Measure ℝ) (J : ℕ) (s : ℝ) : ℝ[X] :=
  ∑ j ∈ range (J + 1), Polynomial.C (s ^ j) * toHermite (edgeworthPoly μ j)

/-- The density of the Edgeworth expansion of order `J`, at the scale `s = n ^ (-1 / 2)`. -/
noncomputable def edgeworthDensity (μ : Measure ℝ) (J : ℕ) (s x : ℝ) : ℝ :=
  (edgeworthFactor μ J s).eval x * gaussianPDFReal 0 1 x

theorem integrable_edgeworthDensity (μ : Measure ℝ) (J : ℕ) (s : ℝ) :
    Integrable (edgeworthDensity μ J s) := integrable_eval_mul_gaussian _

theorem continuous_edgeworthDensity (μ : Measure ℝ) (J : ℕ) (s : ℝ) :
    Continuous (edgeworthDensity μ J s) :=
  (Polynomial.continuous _).mul continuous_gaussianPDFReal

theorem edgeworthDensity_eq_sum (μ : Measure ℝ) (J : ℕ) (s x : ℝ) :
    edgeworthDensity μ J s x =
      ∑ j ∈ range (J + 1), s ^ j * ((toHermite (edgeworthPoly μ j)).eval x * gaussianPDFReal 0 1 x) := by
  rw [edgeworthDensity, edgeworthFactor, Polynomial.eval_finsetSum, sum_mul]
  exact sum_congr rfl fun j _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, mul_assoc]

theorem exists_abs_edgeworthDensity_le (μ : Measure ℝ) (J : ℕ) :
    ∃ C, 0 < C ∧ ∀ s x : ℝ, |s| ≤ 1 → |edgeworthDensity μ J s x| ≤ C := by
  choose C hC0 hC using fun j => exists_abs_eval_mul_gaussian_le (toHermite (edgeworthPoly μ j))
  refine ⟨∑ j ∈ range (J + 1), C j, sum_pos (fun j _ => hC0 j) (by simp), fun s x hs => ?_⟩
  rw [edgeworthDensity_eq_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg s) hs)).trans (hC j x)

/-- The Fourier transform of the Edgeworth density. -/
theorem integral_exp_mul_edgeworthDensity (μ : Measure ℝ) (J : ℕ) (s t : ℝ) :
    ∫ x : ℝ, Complex.exp (t * x * Complex.I) * (edgeworthDensity μ J s x : ℂ) =
      Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J s t := by
  have hint : ∀ j, Integrable fun x : ℝ => Complex.exp (t * x * Complex.I) *
      (((toHermite (edgeworthPoly μ j)).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) := fun j => by
    have h1 : Integrable fun x : ℝ =>
        (((toHermite (edgeworthPoly μ j)).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ) :=
      (integrable_eval_mul_gaussian _).ofReal
    refine h1.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul h1.1)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h1 : ∀ x : ℝ, Complex.exp (t * x * Complex.I) * (edgeworthDensity μ J s x : ℂ) =
      ∑ j ∈ range (J + 1), (s : ℂ) ^ j * (Complex.exp (t * x * Complex.I) *
        (((toHermite (edgeworthPoly μ j)).eval x * gaussianPDFReal 0 1 x : ℝ) : ℂ)) := fun x => by
    rw [edgeworthDensity_eq_sum, Complex.ofReal_sum, mul_sum]
    exact sum_congr rfl fun j _ => by push_cast; ring
  simp only [h1]
  rw [integral_finsetSum _ fun j _ => (hint j).const_mul _, edgeworthSum, mul_sum]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul, integral_exp_mul_toHermite]; ring

/-- Fourier inversion for the Edgeworth density. -/
theorem fourierInversionIntegral_edgeworth (μ : Measure ℝ) (J : ℕ) (s x : ℝ)
    (hi : Integrable fun t : ℝ => (Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J s t : ℂ)) :
    fourierInversionIntegral (fun t : ℝ => (Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J s t : ℂ)) x =
      edgeworthDensity μ J s x := by
  set g : ℝ → ℂ := fun x => (edgeworthDensity μ J s x : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp (continuous_edgeworthDensity μ J s)
  have hgi : Integrable g := (integrable_edgeworthDensity μ J s).ofReal
  have h1 : ∀ w : ℝ, 𝓕 g (-w) = Real.exp (-((2 * Real.pi * w) ^ 2 / 2)) *
      edgeworthSum μ J s (2 * Real.pi * w) := fun w => by
    rw [← integral_exp_mul_edgeworthDensity, Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g, smul_eq_mul]
    congr 2
    simp; ring
  have h2 : Integrable (𝓕 g) := by
    have h3 : Integrable fun w : ℝ => 𝓕 g (-w) := by
      simp only [h1]
      exact hi.comp_mul_left' (by positivity : (2 * Real.pi) ≠ 0)
    simpa using h3.comp_neg
  rw [← fourier_comp_smul]
  have h4 := congrFun (hg.fourierInv_fourier_eq hgi h2) x
  rw [Real.fourierInv_eq_fourier_comp_neg] at h4
  rw [show (edgeworthDensity μ J s x : ℂ) = g x from rfl, ← h4]
  simp only [h1, smul_eq_mul]

end NormalApproximation
