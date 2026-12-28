/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.Smoothing
import NormalApproximation.ExpBounds
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# The Berry–Esseen theorem

For independent centered summands with total variance one and `L = ∑ E|X i| ^ 3`, the distribution
function of the sum differs from the normal one by at most `16 * L`. The summands need not be
identically distributed. See Gnedenko and Kolmogorov (1968), §40; the constant is not optimal.
-/

open MeasureTheory Filter Set InfinitelyDivisible ProbabilityTheory Finset
open scoped Topology Nat

namespace NormalApproximation

/-! ### One summand -/

section One

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem integrable_pow_of_memLp {n : ℕ} (hμ : MemLp id n μ) {j : ℕ} (hj : j ≤ n) :
    Integrable (fun x : ℝ => |x| ^ j) μ :=
  (hμ.mono_exponent (by exact_mod_cast hj)).integrable_norm_pow'

theorem integrable_pow_of_memLp' {n : ℕ} (hμ : MemLp id n μ) {j : ℕ} (hj : j ≤ n) :
    Integrable (fun x : ℝ => x ^ j) μ :=
  (integrable_pow_of_memLp hμ hj).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x => by rw [norm_pow]; rfl)

/-- Lyapunov's inequality between the second and the third absolute moment. -/
theorem sqrt_moment_two_pow_le (h3 : MemLp id (3 : ℕ) μ) :
    √(∫ x, x ^ 2 ∂μ) ^ 3 ≤ ∫ x, |x| ^ 3 ∂μ := by
  set σ := √(∫ x, x ^ 2 ∂μ)
  have hσ : σ ^ 2 = ∫ x, x ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg x)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have i2 := integrable_pow_of_memLp' h3 (show 2 ≤ 3 by norm_num)
  have i3 := integrable_pow_of_memLp h3 (show 3 ≤ 3 by norm_num)
  have h := integral_mono (((i2.const_mul (3 / 2 * σ))).sub (integrable_const (σ ^ 3 / 2))) i3
    fun x => (by
      have h1 : 0 ≤ (|x| - σ) ^ 2 * (2 * |x| + σ) := by positivity
      have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      beta_reduce
      rw [h2]; nlinarith : (fun x => 3 / 2 * σ * x ^ 2 - σ ^ 3 / 2) x ≤ |x| ^ 3)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (i2.const_mul _) (integrable_const _), integral_const_mul, ← hσ,
    integral_const, probReal_univ, one_smul] at h
  linarith

theorem norm_charFun_sub_exp_le (h3 : MemLp id (3 : ℕ) μ) (h0 : ∫ x, x ∂μ = 0) {t : ℝ}
    (ht : (∫ x, |x| ^ 3 ∂μ) * |t| ^ 3 ≤ 1) :
    ‖charFun μ t - (Real.exp (-((∫ x, x ^ 2 ∂μ) * t ^ 2 / 2)) : ℂ)‖ ≤
      7 / 24 * (∫ x, |x| ^ 3 ∂μ) * |t| ^ 3 := by
  set v := ∫ x, x ^ 2 ∂μ
  set β := ∫ x, |x| ^ 3 ∂μ
  have h1 := norm_charFun_sub_sum_le h3 t
  simp only [sum_range_succ, range_zero, sum_empty, pow_zero, pow_one, h0, integral_const,
    probReal_univ] at h1
  have hv : 0 ≤ v := integral_nonneg fun x => sq_nonneg x
  have hσ : √v ^ 3 ≤ β := sqrt_moment_two_pow_le h3
  have hvt : √v * |t| ≤ 1 := by
    have h2 : (√v * |t|) ^ 3 ≤ 1 := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_right hσ (by positivity)).trans ht
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h2
  have hy : (v * t ^ 2) ^ 2 ≤ β * |t| ^ 3 := by
    have h4 : v * t ^ 2 = (√v * |t|) ^ 2 := by rw [mul_pow, Real.sq_sqrt hv, sq_abs]
    rw [h4]
    calc ((√v * |t|) ^ 2) ^ 2 = (√v * |t|) ^ 3 * (√v * |t|) := by ring
      _ ≤ (√v * |t|) ^ 3 * 1 := by gcongr
      _ = √v ^ 3 * |t| ^ 3 := by ring
      _ ≤ _ := by gcongr
  have h5 : |1 - v * t ^ 2 / 2 - Real.exp (-(v * t ^ 2 / 2))| ≤ (v * t ^ 2 / 2) ^ 2 / 2 := by
    have hy0 : 0 ≤ v * t ^ 2 / 2 := by positivity
    generalize v * t ^ 2 / 2 = y at hy0
    have h6 := Real.add_one_le_exp (-y)
    have h7 : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by nlinarith)]
      have h8 := Real.quadratic_le_exp_of_nonneg hy0
      refine le_trans ?_ h8
      rw [inv_le_iff_one_le_mul₀ (by nlinarith)]
      nlinarith [sq_nonneg (y ^ 2)]
    rw [abs_le]; constructor <;> linarith
  have h6 : charFun μ t - (Real.exp (-(v * t ^ 2 / 2)) : ℂ) =
      (charFun μ t - (0 + ((1 : ℝ) • (1 : ℝ) : ℝ) * 1 / (0 ! : ℂ) + (0 : ℝ) * (t * Complex.I) / (1 ! : ℂ) +
        (v : ℝ) * (t * Complex.I) ^ 2 / (2 ! : ℂ))) +
      ((1 - v * t ^ 2 / 2 - Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) := by
    push_cast [Nat.factorial]
    rw [mul_pow, Complex.I_sq]; simp; ring
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  have h7 : ((3 ! : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h7] at h1
  calc _ ≤ |t| ^ 3 * β / 6 + (v * t ^ 2 / 2) ^ 2 / 2 := add_le_add h1 h5
    _ = |t| ^ 3 * β / 6 + (v * t ^ 2) ^ 2 / 8 := by ring
    _ ≤ |t| ^ 3 * β / 6 + β * |t| ^ 3 / 8 := by gcongr
    _ = _ := by ring

/-- A bound for the modulus of a characteristic function, through symmetrization. -/
theorem norm_charFun_sq_le (h3 : MemLp id (3 : ℕ) μ) (h0 : ∫ x, x ∂μ = 0) (t : ℝ) :
    ‖charFun μ t‖ ^ 2 ≤
      Real.exp (-((∫ x, x ^ 2 ∂μ) * t ^ 2) + 4 / 3 * (∫ x, |x| ^ 3 ∂μ) * |t| ^ 3) := by
  set v := ∫ x, x ^ 2 ∂μ
  set β := ∫ x, |x| ^ 3 ∂μ
  have i1 : Integrable (fun x : ℝ => x) μ := by
    simpa using integrable_pow_of_memLp' h3 (show 1 ≤ 3 by norm_num)
  have i2 := integrable_pow_of_memLp' h3 (show 2 ≤ 3 by norm_num)
  have i3 := integrable_pow_of_memLp h3 (show 3 ≤ 3 by norm_num)
  have hc : ∀ f : ℝ → ℝ, Continuous f → (∀ x, |f x| ≤ 1) → Integrable f μ := fun f hf hb =>
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  -- the squared modulus as a double integral
  have hre : charFun μ t = (∫ x, Real.cos (t * x) ∂μ : ℝ) + (∫ x, Real.sin (t * x) ∂μ : ℝ) * Complex.I := by
    have e1 : ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) = ∫ x, (Real.cos (t * x) : ℂ) ∂μ :=
      integral_complex_ofReal.symm
    have e2 : ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) * Complex.I =
        ∫ x, (Real.sin (t * x) : ℂ) * Complex.I ∂μ := by
      rw [integral_mul_const, integral_complex_ofReal]
    have c1 : Integrable (fun x : ℝ => (Real.cos (t * x) : ℂ)) μ :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun x => by rw [Complex.norm_real]; exact Real.abs_cos_le_one _)
    have c2 : Integrable (fun x : ℝ => (Real.sin (t * x) : ℂ) * Complex.I) μ :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun x => by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; exact Real.abs_sin_le_one _)
    rw [e1, e2, ← integral_add c1 c2, charFun_apply_real]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  set A := ∫ x, Real.cos (t * x) ∂μ
  set B := ∫ x, Real.sin (t * x) ∂μ
  have hnorm : ‖charFun μ t‖ ^ 2 = A ^ 2 + B ^ 2 := by
    rw [hre, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have hdouble : A ^ 2 + B ^ 2 = ∫ x, ∫ y, Real.cos (t * (x - y)) ∂μ ∂μ := by
    have h1 : ∀ x, ∫ y, Real.cos (t * (x - y)) ∂μ = Real.cos (t * x) * A + Real.sin (t * x) * B :=
      fun x => by
      simp only [mul_sub, Real.cos_sub]
      rw [integral_add ((hc _ (by fun_prop) fun x => Real.abs_cos_le_one _).const_mul _)
        ((hc _ (by fun_prop) fun x => Real.abs_sin_le_one _).const_mul _), integral_const_mul,
        integral_const_mul]
    simp only [h1]
    rw [integral_add ((hc _ (by fun_prop) fun x => Real.abs_cos_le_one _).mul_const _)
        ((hc _ (by fun_prop) fun x => Real.abs_sin_le_one _).mul_const _), integral_mul_const,
        integral_mul_const]
    ring
  have hbound : ∀ x y : ℝ, Real.cos (t * (x - y)) ≤
      1 - t ^ 2 / 2 * (x ^ 2 - 2 * x * y + y ^ 2) + 2 / 3 * |t| ^ 3 * (|x| ^ 3 + |y| ^ 3) := fun x y => by
    have h1 := cos_le (t * (x - y))
    have h2 : |x - y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
      have h3 : |x - y| ≤ |x| + |y| := abs_sub x y
      calc |x - y| ^ 3 ≤ (|x| + |y|) ^ 3 := by gcongr
        _ ≤ _ := by
          have hx := abs_nonneg x
          have hy := abs_nonneg y
          nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (|x| - |y|))]
    rw [abs_mul, mul_pow] at h1
    have h3 : |t| ^ 3 * |x - y| ^ 3 / 6 ≤ |t| ^ 3 * (4 * (|x| ^ 3 + |y| ^ 3)) / 6 := by gcongr
    calc _ ≤ _ := h1
      _ ≤ 1 - (t * (x - y)) ^ 2 / 2 + |t| ^ 3 * (4 * (|x| ^ 3 + |y| ^ 3)) / 6 := by linarith
      _ = _ := by ring
  have hin : ∀ x, ∫ y, Real.cos (t * (x - y)) ∂μ ≤
      1 - t ^ 2 / 2 * (x ^ 2 + v) + 2 / 3 * |t| ^ 3 * (|x| ^ 3 + β) := fun x => by
    have j1 : Integrable (fun y : ℝ => x ^ 2 - 2 * x * y + y ^ 2) μ :=
      ((integrable_const _).sub (i1.const_mul _)).add i2
    have j2 : Integrable (fun y : ℝ => |x| ^ 3 + |y| ^ 3) μ := (integrable_const _).add i3
    refine (integral_mono (hc _ (by fun_prop) fun y => Real.abs_cos_le_one _)
      (((integrable_const (1 : ℝ)).sub (j1.const_mul (t ^ 2 / 2))).add
        (j2.const_mul (2 / 3 * |t| ^ 3))) (hbound x)).trans_eq ?_
    have e1 : ∫ y, (x ^ 2 - 2 * x * y + y ^ 2) ∂μ = x ^ 2 + v := by
      have := integral_add ((integrable_const (μ := μ) (x ^ 2)).sub (i1.const_mul (2 * x))) i2
      simp only [Pi.sub_apply] at this
      rw [this, integral_sub (integrable_const _) (i1.const_mul _), integral_const_mul, h0,
        integral_const, probReal_univ]
      simp [v]
    have e2 : ∫ y, (|x| ^ 3 + |y| ^ 3) ∂μ = |x| ^ 3 + β := by
      rw [integral_add (integrable_const _) i3, integral_const, probReal_univ]; simp [β]
    have := integral_add ((integrable_const (μ := μ) (1 : ℝ)).sub (j1.const_mul (t ^ 2 / 2)))
      (j2.const_mul (2 / 3 * |t| ^ 3))
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [this, integral_sub (integrable_const _) (j1.const_mul _), integral_const_mul,
      integral_const_mul, e1, e2, integral_const, probReal_univ]
    simp
  have hout : ∫ x, ∫ y, Real.cos (t * (x - y)) ∂μ ∂μ ≤
      1 - t ^ 2 / 2 * (v + v) + 2 / 3 * |t| ^ 3 * (β + β) := by
    have j1 : Integrable (fun x : ℝ => x ^ 2 + v) μ := i2.add (integrable_const _)
    have j2 : Integrable (fun x : ℝ => |x| ^ 3 + β) μ := i3.add (integrable_const _)
    have j3 : Integrable (fun x => ∫ y, Real.cos (t * (x - y)) ∂μ) μ := by
      have h1 : Integrable (fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2))) (μ.prod μ) :=
        (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
          (ae_of_all _ fun p => Real.abs_cos_le_one _)
      exact h1.integral_prod_left
    refine (integral_mono j3 (((integrable_const (1 : ℝ)).sub (j1.const_mul (t ^ 2 / 2))).add
        (j2.const_mul (2 / 3 * |t| ^ 3))) hin).trans_eq ?_
    have := integral_add ((integrable_const (μ := μ) (1 : ℝ)).sub (j1.const_mul (t ^ 2 / 2)))
      (j2.const_mul (2 / 3 * |t| ^ 3))
    simp only [Pi.sub_apply] at this
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [this, integral_sub (integrable_const _) (j1.const_mul _), integral_const_mul,
      integral_const_mul, integral_add i2 (integrable_const _), integral_add i3 (integrable_const _),
      integral_const, integral_const, integral_const, probReal_univ]
    simp [v, β]
  rw [hnorm, hdouble]
  refine hout.trans (le_trans (le_of_eq ?_) (Real.add_one_le_exp _))
  ring

end One

/-! ### Products -/

theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → ℂ} {c : ι → ℝ}
    (hc : ∀ i ∈ s, 0 < c i) (ha : ∀ i ∈ s, ‖a i‖ ≤ c i) (hb : ∀ i ∈ s, ‖b i‖ ≤ c i) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ * ((∏ j ∈ s, c j) / c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [prod_insert hk, prod_insert hk, sum_insert hk, prod_insert hk]
    have hck := hc k (mem_insert_self k s)
    have h1 := ih (fun i hi => hc i (mem_insert_of_mem hi)) (fun i hi => ha i (mem_insert_of_mem hi))
      (fun i hi => hb i (mem_insert_of_mem hi))
    have h2 : ‖∏ i ∈ s, a i‖ ≤ ∏ i ∈ s, c i := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => ha i (mem_insert_of_mem hi)
    have h3 : a k * ∏ i ∈ s, a i - b k * ∏ i ∈ s, b i =
        (a k - b k) * ∏ i ∈ s, a i + b k * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, mul_div_cancel_left₀ _ hck.ne']
    refine add_le_add (by gcongr) ?_
    calc ‖b k‖ * _ ≤ c k * ∑ i ∈ s, ‖a i - b i‖ * ((∏ j ∈ s, c j) / c i) := by
          gcongr
          exact hb k (mem_insert_self k s)
      _ = _ := by rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; ring

/-! ### The normal limit -/

/-- The distribution function of a normal law grows at most linearly. -/
theorem gaussianReal_Ioc_le (x y : ℝ) (hxy : x ≤ y) :
    (gaussianReal 0 1).real (Ioc x y) ≤ (√(2 * Real.pi))⁻¹ * (y - x) := by
  have h1 : ∀ z, gaussianPDFReal 0 1 z ≤ (√(2 * Real.pi))⁻¹ := fun z => by
    rw [gaussianPDFReal]
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)).trans_eq (by simp)
    have := sq_nonneg (z - 0)
    simp only [NNReal.coe_one, mul_one]
    linarith
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun z => gaussianPDFReal_nonneg 0 1 z)]
  refine (setIntegral_mono (integrable_gaussianPDFReal 0 1).integrableOn
    (integrableOn_const (C := (√(2 * Real.pi))⁻¹) (by simp)) h1).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hxy, mul_comm]

theorem integral_sq_mul_exp :
    Integrable (fun t : ℝ => t ^ 2 * Real.exp (-(t ^ 2 / 3))) ∧
      ∫ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 3)) = 3 / 2 * √(3 * Real.pi) := by
  set v : NNReal := 3 / 2
  have hv : v ≠ 0 := by simp [v]
  have hv' : (v : ℝ) = 3 / 2 := by simp [v]
  have hpdf : ∀ t : ℝ, t ^ 2 * Real.exp (-(t ^ 2 / 3)) = √(3 * Real.pi) * (gaussianPDFReal 0 v t * t ^ 2) :=
    fun t => by
    rw [gaussianPDFReal, hv', show 2 * Real.pi * (3 / 2) = 3 * Real.pi by ring, sub_zero,
      show -t ^ 2 / (2 * (3 / 2)) = -(t ^ 2 / 3) by ring]
    have : √(3 * Real.pi) ≠ 0 := by positivity
    field_simp
  have h1 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h2 : ∫ t, t ^ 2 ∂(gaussianReal 0 v) = 3 / 2 := by
    have := variance_id_gaussianReal (μ := 0) (v := v)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at this
    simpa [hv'] using this
  have h3 : Integrable fun t => gaussianPDFReal 0 v t * t ^ 2 := by
    rw [gaussianReal_of_var_ne_zero 0 hv] at h1
    have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 v)
      (ae_of_all _ fun x => gaussianPDF_lt_top)).1 h1
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul]
  simp only [hpdf]
  refine ⟨h3.const_mul _, ?_⟩
  rw [integral_const_mul]
  have h4 := integral_gaussianReal_eq_integral_smul (μ := 0) hv (f := fun t : ℝ => t ^ 2)
  simp only [smul_eq_mul] at h4
  rw [← h4, h2]; ring

/-! ### The theorem -/

section Main

variable {ι : Type*} {s : Finset ι} {P : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (P i)]

/-- The characteristic function of the normalized sum is close to the normal one in a range that is
proportional to the inverse of the Lyapunov ratio. -/
theorem norm_prod_charFun_sub_le (h3 : ∀ i ∈ s, MemLp id (3 : ℕ) (P i))
    (h0 : ∀ i ∈ s, ∫ x, x ∂(P i) = 0) (h1 : ∑ i ∈ s, ∫ x, x ^ 2 ∂(P i) = 1) {t : ℝ}
    (ht : 4 * (∑ i ∈ s, ∫ x, |x| ^ 3 ∂(P i)) * |t| ≤ 1) :
    ‖∏ i ∈ s, charFun (P i) t - (Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤
      2 * (∑ i ∈ s, ∫ x, |x| ^ 3 ∂(P i)) * |t| ^ 3 * Real.exp (-(t ^ 2 / 3)) := by
  set v : ι → ℝ := fun i => ∫ x, x ^ 2 ∂(P i)
  set β : ι → ℝ := fun i => ∫ x, |x| ^ 3 ∂(P i)
  set L := ∑ i ∈ s, β i
  have hβ0 : ∀ i, 0 ≤ β i := fun i => integral_nonneg fun x => by positivity
  have hv0 : ∀ i, 0 ≤ v i := fun i => integral_nonneg fun x => by positivity
  have hL0 : 0 ≤ L := sum_nonneg fun i _ => hβ0 i
  set c : ι → ℝ := fun i => Real.exp (-(v i * t ^ 2 / 2) + 2 / 3 * β i * |t| ^ 3)
  have hc : ∀ i ∈ s, ‖charFun (P i) t‖ ≤ c i := fun i hi => by
    have h2 := norm_charFun_sq_le (h3 i hi) (h0 i hi) t
    refine le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le (h2.trans_eq ?_)
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have hprodc : ∏ i ∈ s, c i ≤ Real.exp (-(t ^ 2 / 3)) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have : ∑ i ∈ s, (-(v i * t ^ 2 / 2) + 2 / 3 * β i * |t| ^ 3) =
        -((∑ i ∈ s, v i) * t ^ 2 / 2) + 2 / 3 * L * |t| ^ 3 := by
      rw [sum_add_distrib, sum_neg_distrib, ← sum_div, ← sum_mul, ← sum_mul, ← mul_sum]
    rw [this, h1]
    have h2 : 4 * L * |t| * t ^ 2 ≤ 1 * t ^ 2 := by gcongr
    have h4 : |t| ^ 3 = |t| * t ^ 2 := by rw [pow_succ', sq_abs]
    rw [h4]; nlinarith
  rcases le_total (L * |t| ^ 3) 1 with hcase | hcase
  · have hexp : (Real.exp (-(t ^ 2 / 2)) : ℂ) = ∏ i ∈ s, (Real.exp (-(v i * t ^ 2 / 2)) : ℂ) := by
      rw [← Complex.ofReal_prod, ← Real.exp_sum]
      congr 2
      rw [sum_neg_distrib, ← sum_div, ← sum_mul, h1, one_mul]
    rw [hexp]
    refine (norm_prod_sub_prod_le s (c := c) (fun i _ => Real.exp_pos _) hc fun i _ => ?_).trans ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine Real.exp_le_exp.2 ?_
      have : 0 ≤ 2 / 3 * β i * |t| ^ 3 := by have := hβ0 i; positivity
      linarith
    · have hi : ∀ i ∈ s, ‖charFun (P i) t - (Real.exp (-(v i * t ^ 2 / 2)) : ℂ)‖ *
          ((∏ j ∈ s, c j) / c i) ≤ 2 * β i * |t| ^ 3 * Real.exp (-(t ^ 2 / 3)) := fun i hi => by
        have hβi : β i * |t| ^ 3 ≤ 1 := by
          refine le_trans ?_ hcase
          gcongr
          exact single_le_sum (f := β) (fun j _ => hβ0 j) hi
        have h2 := norm_charFun_sub_exp_le (h3 i hi) (h0 i hi) hβi
        have hvt : v i * t ^ 2 ≤ 1 := by
          have h4 := sqrt_moment_two_pow_le (h3 i hi)
          have h5 : (√(v i) * |t|) ^ 3 ≤ 1 := by
            rw [mul_pow]; exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans hβi
          have h6 := (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 h5
          have h7 : v i * t ^ 2 = (√(v i) * |t|) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hv0 i), sq_abs]
          rw [h7]; exact pow_le_one₀ (by positivity) h6
        have h4 : (∏ j ∈ s, c j) / c i ≤ Real.exp (-(t ^ 2 / 3)) * 2 := by
          have h5 : (c i)⁻¹ ≤ 2 := by
            simp only [c]
            rw [← Real.exp_neg]
            have h6 : 0 ≤ 2 / 3 * β i * |t| ^ 3 := by have := hβ0 i; positivity
            calc Real.exp _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
              _ ≤ 2 := by
                have h7 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
                  rw [← Real.exp_natCast_mul]
                  norm_num
                  linarith [Real.exp_one_lt_d9]
                exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h7
          rw [div_eq_mul_inv]
          have : 0 < c i := Real.exp_pos _
          gcongr
        have hE := (Real.exp_pos (-(t ^ 2 / 3))).le
        have hb : 0 ≤ β i * |t| ^ 3 := by have := hβ0 i; positivity
        calc _ ≤ 7 / 24 * β i * |t| ^ 3 * (Real.exp (-(t ^ 2 / 3)) * 2) := by
              have : 0 ≤ (∏ j ∈ s, c j) / c i :=
                div_nonneg (prod_nonneg fun j _ => (Real.exp_pos _).le) (Real.exp_pos _).le
              have := hβ0 i
              gcongr
          _ ≤ _ := by nlinarith [mul_nonneg hb hE]
      refine (sum_le_sum hi).trans_eq ?_
      rw [← sum_mul, ← sum_mul, ← mul_sum]
  · have h2 : ‖∏ i ∈ s, charFun (P i) t‖ ≤ Real.exp (-(t ^ 2 / 3)) := by
      rw [norm_prod]
      exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) hc).trans hprodc
    have h4 : ‖(Real.exp (-(t ^ 2 / 2)) : ℂ)‖ ≤ Real.exp (-(t ^ 2 / 3)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg t])
    have hE := (Real.exp_pos (-(t ^ 2 / 3))).le
    refine (norm_sub_le _ _).trans ((add_le_add h2 h4).trans ?_)
    nlinarith

/-- **Berry–Esseen theorem**, in terms of characteristic functions: `μ` is the law of a sum of
independent centered variables with laws `P i` and total variance one. -/
theorem berryEsseen_of_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ∀ t, charFun μ t = ∏ i ∈ s, charFun (P i) t)
    (h3 : ∀ i ∈ s, MemLp id (3 : ℕ) (P i)) (h0 : ∀ i ∈ s, ∫ x, x ∂(P i) = 0)
    (h1 : ∑ i ∈ s, ∫ x, x ^ 2 ∂(P i) = 1) (x : ℝ) :
    |μ.real (Iic x) - (gaussianReal 0 1).real (Iic x)| ≤ 16 * ∑ i ∈ s, ∫ x, |x| ^ 3 ∂(P i) := by
  set L := ∑ i ∈ s, ∫ x, |x| ^ 3 ∂(P i)
  have hpi := Real.pi_pos
  have hL : 0 < L := by
    have hL0 : 0 ≤ L := sum_nonneg fun i _ => integral_nonneg fun x => by positivity
    refine hL0.lt_of_ne fun hz => ?_
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => integral_nonneg fun x => by positivity).1 hz.symm
    have h4 : ∑ i ∈ s, ∫ x, x ^ 2 ∂(P i) = 0 := sum_eq_zero fun i hi => by
      have h5 := sqrt_moment_two_pow_le (h3 i hi)
      rw [h2 i hi] at h5
      have h6 : √(∫ x, x ^ 2 ∂(P i)) = 0 := by
        by_contra hne
        have : 0 < √(∫ x, x ^ 2 ∂(P i)) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)
        have : 0 < √(∫ x, x ^ 2 ∂(P i)) ^ 3 := by positivity
        linarith
      exact (Real.sqrt_eq_zero (integral_nonneg fun x => sq_nonneg x)).1 h6
    rw [h4] at h1; exact zero_ne_one h1
  set T := (4 * L)⁻¹
  have hT : 0 < T := by positivity
  have hg : ∀ t, charFun (gaussianReal 0 1) t = (Real.exp (-(t ^ 2 / 2)) : ℂ) := fun t => by
    rw [charFun_gaussianReal]; push_cast; congr 1; ring
  have hb : ∀ t ∈ Icc (-T) T, ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / |t| ≤
      2 * L * (t ^ 2 * Real.exp (-(t ^ 2 / 3))) := fun t ht => by
    rw [hμ, hg]
    have h2 : 4 * L * |t| ≤ 1 := by
      have := abs_le.2 ht
      calc 4 * L * |t| ≤ 4 * L * T := by gcongr
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have h4 := norm_prod_charFun_sub_le h3 h0 h1 h2
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · rw [div_le_iff₀ (abs_pos.2 ht0)]
      refine h4.trans_eq ?_
      rw [pow_succ |t|, sq_abs]; ring
  obtain ⟨hi, hval⟩ := integral_sq_mul_exp
  have hmeas : AEStronglyMeasurable (fun t => ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / |t|) volume :=
    ((continuous_charFun.sub continuous_charFun).norm.measurable.div
      continuous_abs.measurable).aestronglyMeasurable
  have hint : IntegrableOn (fun t => ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / |t|) (Icc (-T) T) := by
    refine (hi.const_mul (2 * L)).integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb t ht
  have h2 := abs_sub_le_of_charFun (μ := μ) (ν := gaussianReal 0 1) (m := (√(2 * Real.pi))⁻¹)
    (by positivity) (fun x y hxy => (gaussianReal_Ioc_le x y hxy).trans
      (le_add_of_nonneg_left measureReal_nonneg)) hT hint x
  refine h2.trans ?_
  have h4 : ∫ t in Icc (-T) T, ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / |t| ≤
      2 * L * (3 / 2 * √(3 * Real.pi)) := by
    rw [← hval, ← integral_const_mul]
    refine (setIntegral_mono_on hint (hi.const_mul _).integrableOn measurableSet_Icc hb).trans ?_
    exact setIntegral_le_integral (hi.const_mul _) (ae_of_all _ fun t => by positivity)
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hs1 : √(3 * Real.pi) ≤ 3.08 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num; linarith
  have hs2 : (2.5 : ℝ) ≤ √(2 * Real.pi) := by
    rw [Real.le_sqrt' (by norm_num)]; norm_num; linarith
  have h5 : Real.pi⁻¹ * (2 * L * (3 / 2 * √(3 * Real.pi))) ≤ 3 * L := by
    rw [inv_mul_le_iff₀ hpi]; nlinarith
  have h6 : 24 * (√(2 * Real.pi))⁻¹ / (Real.pi * T) ≤ 13 * L := by
    have h7 : (√(2 * Real.pi))⁻¹ ≤ 0.4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num at hs2 ⊢; linarith
    have h8 : 24 * (√(2 * Real.pi))⁻¹ / (Real.pi * T) = 96 * (√(2 * Real.pi))⁻¹ * L / Real.pi := by
      simp only [T]; field_simp; ring
    rw [h8, div_le_iff₀ hpi]
    nlinarith [mul_le_mul_of_nonneg_right h7 hL.le]
  calc _ ≤ Real.pi⁻¹ * (2 * L * (3 / 2 * √(3 * Real.pi))) +
        24 * (√(2 * Real.pi))⁻¹ / (Real.pi * T) := by gcongr
    _ ≤ _ := by linarith

end Main

theorem iIndepFun_standardize {Ω ι : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {X : ι → Ω → ℝ}
    (hX : iIndepFun X ρ) (a : ι → ℝ) (σ : ℝ) : iIndepFun (fun i ω => (X i ω - a i) / σ) ρ := by
  have h : ∀ g : ι → ℝ → ℝ, (∀ i, Measurable (g i)) → iIndepFun (fun i => g i ∘ X i) ρ :=
    fun g hg => hX.comp g hg
  exact h (fun i y => (y - a i) / σ) fun i => by fun_prop

/-- **Berry–Esseen theorem** for independent random variables that need not be identically
distributed. -/
theorem berryEsseen {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (hX : iIndepFun X ρ) (h3 : ∀ i, MemLp (X i) 3 ρ)
    (hvar : 0 < ∑ i, Var[X i; ρ]) (x : ℝ) :
    |ρ.real {ω | ∑ i, (X i ω - ρ[X i]) ≤ x * √(∑ i, Var[X i; ρ])} -
        (gaussianReal 0 1).real (Iic x)| ≤
      16 * (∑ i, ∫ ω, |X i ω - ρ[X i]| ^ 3 ∂ρ) / √(∑ i, Var[X i; ρ]) ^ 3 := by
  set σ := √(∑ i, Var[X i; ρ])
  have hσ : 0 < σ := Real.sqrt_pos.2 hvar
  set Y : ι → Ω → ℝ := fun i ω => (X i ω - ρ[X i]) / σ
  have hXm : ∀ i, AEMeasurable (X i) ρ := fun i => (MemLp.aestronglyMeasurable (h3 i)).aemeasurable
  have hYm : ∀ i, AEMeasurable (Y i) ρ := fun i => ((hXm i).sub_const _).div_const _
  have hYL : ∀ i, MemLp (Y i) 3 ρ := fun i => by
    have := ((h3 i).sub (memLp_const (ρ[X i]))).mul_const σ⁻¹
    exact this.ae_eq (ae_of_all _ fun ω => by simp only [Y, div_eq_mul_inv, Pi.sub_apply])
  have hYi : iIndepFun Y ρ := iIndepFun_standardize hX _ σ
  have hP : ∀ i, IsProbabilityMeasure (ρ.map (Y i)) := fun i => Measure.isProbabilityMeasure_map_iff (hYm i) |>.2 inferInstance
  have hSm : AEMeasurable (∑ i, Y i) ρ := Finset.aemeasurable_sum _ fun i _ => hYm i
  have hS : IsProbabilityMeasure (ρ.map (∑ i, Y i)) := Measure.isProbabilityMeasure_map_iff hSm |>.2 inferInstance
  have key := berryEsseen_of_charFun (s := Finset.univ) (P := fun i => ρ.map (Y i))
    (μ := ρ.map (∑ i, Y i)) (fun t => by
      rw [hYi.charFun_map_sum_eq_prod hYm, Finset.prod_apply]) (fun i _ => by
      rw [memLp_map_measure_iff aestronglyMeasurable_id (hYm i)]; exact_mod_cast hYL i) (fun i _ => by
      rw [integral_map (hYm i) (by fun_prop)]
      simp only [Y]
      rw [integral_div, integral_sub ((h3 i).integrable (by norm_num)) (integrable_const _)]
      simp) (by
      have h1 : ∀ i, ∫ x, x ^ 2 ∂(ρ.map (Y i)) = Var[X i; ρ] / σ ^ 2 := fun i => by
        rw [integral_map (hYm i) (by fun_prop), variance_eq_integral (hXm i), ← integral_div]
        simp only [Y, div_pow]
      simp only [h1]
      rw [← sum_div, Real.sq_sqrt hvar.le, div_self hvar.ne']) x
  have e1 : (ρ.map (∑ i, Y i)).real (Iic x) = ρ.real {ω | ∑ i, (X i ω - ρ[X i]) ≤ x * σ} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hSm measurableSet_Iic, measureReal_def]
    congr 2
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Finset.sum_apply, Y, mem_ofPred_eq]
    rw [← sum_div, div_le_iff₀ hσ]
  have e2 : ∀ i, ∫ x, |x| ^ 3 ∂(ρ.map (Y i)) = (∫ ω, |X i ω - ρ[X i]| ^ 3 ∂ρ) / σ ^ 3 := fun i => by
    rw [integral_map (hYm i) (by fun_prop), ← integral_div]
    simp only [Y, abs_div, abs_of_pos hσ, div_pow]
  rw [e1] at key
  simp only [e2] at key
  rwa [← sum_div, ← mul_div_assoc] at key

/-- **Berry–Esseen theorem** for independent and identically distributed random variables. -/
theorem berryEsseen_iid {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X ρ) (hid : ∀ i, IdentDistrib (X i) (X 0) ρ ρ)
    (h3 : MemLp (X 0) 3 ρ) (hvar : 0 < Var[X 0; ρ]) {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    |ρ.real {ω | ∑ i ∈ range n, (X i ω - ρ[X 0]) ≤ x * √(n * Var[X 0; ρ])} -
        (gaussianReal 0 1).real (Iic x)| ≤
      16 * (∫ ω, |X 0 ω - ρ[X 0]| ^ 3 ∂ρ) / (√Var[X 0; ρ] ^ 3 * √n) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hE : ∀ i, ρ[X i] = ρ[X 0] := fun i => (hid i).integral_eq
  have hV : ∀ i, Var[X i; ρ] = Var[X 0; ρ] := fun i => (hid i).variance_eq
  have h3' : ∀ i, ∫ ω, |X i ω - ρ[X 0]| ^ 3 ∂ρ = ∫ ω, |X 0 ω - ρ[X 0]| ^ 3 ∂ρ := fun i =>
    ((hid i).comp (u := fun y : ℝ => |y - ρ[X 0]| ^ 3) (by fun_prop)).integral_eq
  have hXn : iIndepFun (fun i : Fin n => X i) ρ := hX.precomp Fin.val_injective
  have hL : ∀ i : Fin n, MemLp (X i) 3 ρ := fun i => (hid i).memLp_iff.2 h3
  have hS : ∑ i : Fin n, Var[X i; ρ] = n * Var[X 0; ρ] := by
    simp only [hV, sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : 0 < ∑ i : Fin n, Var[X i; ρ] := by rw [hS]; exact mul_pos hn0 hvar
  have h := berryEsseen hXn hL hpos x
  simp only [hE, hV, h3', sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [Finset.sum_range]
  refine h.trans_eq ?_
  have hv := Real.sqrt_pos.2 hvar
  have hns := Real.sqrt_pos.2 hn0
  have hnn : (n : ℝ) = √n ^ 2 := (Real.sq_sqrt hn0.le).symm
  rw [Real.sqrt_mul hn0.le, mul_pow]
  nth_rw 1 [hnn]
  field_simp

end NormalApproximation
