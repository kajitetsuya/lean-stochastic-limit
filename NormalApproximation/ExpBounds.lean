/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Taylor bounds for characteristic functions

`norm_exp_sub_sum_le`: the Taylor polynomial of `exp (i x)` has an error of at most `|x| ^ n / n!`.
`norm_charFun_sub_sum_le` and `norm_charFun_sub_sum_le'` are the consequences for characteristic
functions of laws with finite moments.
-/

open MeasureTheory Finset
open scoped Topology Nat

namespace NormalApproximation

theorem hasDerivAt_exp_sub_sum (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (x * Complex.I) -
      ∑ j ∈ range (n + 1), (x * Complex.I) ^ j / (j ! : ℂ))
      (Complex.I * (Complex.exp (x * Complex.I) - ∑ j ∈ range n, (x * Complex.I) ^ j / (j ! : ℂ))) x := by
  have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).mul_const Complex.I
  have h2 : HasDerivAt (fun x : ℝ => ∑ j ∈ range (n + 1), (x * Complex.I) ^ j / (j ! : ℂ))
      (Complex.I * ∑ j ∈ range n, (x * Complex.I) ^ j / (j ! : ℂ)) x := by
    induction n with
    | zero => simpa using hasDerivAt_const x (1 : ℂ)
    | succ n ih =>
      simp only [sum_range_succ _ (n + 1)]
      rw [sum_range_succ _ n, mul_add]
      refine ih.add ?_
      have h3 := (h1.pow (n + 1)).div_const ((n + 1) ! : ℂ)
      convert! h3 using 1
      have h4 : ((n ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      have h5 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      rw [Nat.factorial_succ]; push_cast at h5 ⊢
      field_simp
  rw [mul_sub]
  convert! h1.cexp.sub h2 using 1
  ring

/-- The Taylor polynomials of `x ↦ exp (i x)` on the real line. -/
theorem norm_exp_sub_sum_le (n : ℕ) (x : ℝ) :
    ‖Complex.exp (x * Complex.I) - ∑ j ∈ range n, (x * Complex.I) ^ j / (j ! : ℂ)‖ ≤
      |x| ^ n / n ! := by
  have hpos : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖Complex.exp (x * Complex.I) - ∑ j ∈ range n, (x * Complex.I) ^ j / (j ! : ℂ)‖ ≤
        x ^ n / n ! := by
    intro n
    induction n with
    | zero => intro x _; simp [Complex.norm_exp_ofReal_mul_I]
    | succ n ih =>
      intro x hx
      have hB : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n + 1) ! : ℝ)) (y ^ n / n !) y :=
        fun y => by
        have := (hasDerivAt_pow (n + 1) y).div_const ((n + 1) ! : ℝ)
        convert! this using 1
        rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
        (f := fun x : ℝ => Complex.exp (x * Complex.I) -
          ∑ j ∈ range (n + 1), (x * Complex.I) ^ j / (j ! : ℂ))
        (fun y _ => (hasDerivAt_exp_sub_sum n y).continuousAt.continuousWithinAt)
        (fun y _ => (hasDerivAt_exp_sub_sum n y).hasDerivWithinAt) ?_ hB (fun y hy => ?_)
        ⟨hx, le_rfl⟩
      · simp [sum_range_succ']
      · rw [norm_mul, Complex.norm_I, one_mul]
        exact ih y hy.1
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hpos n x hx
  · rw [abs_of_nonpos hx]
    have h := hpos n (-x) (by linarith)
    rw [← Complex.norm_conj] at h
    convert h using 2
    simp only [map_sub, map_sum, map_div₀, map_pow, map_mul, Complex.conj_I,
      ← Complex.exp_conj, Complex.conj_natCast, Complex.ofReal_neg]
    simp

theorem cos_le (u : ℝ) : Real.cos u ≤ 1 - u ^ 2 / 2 + |u| ^ 3 / 6 := by
  have h := norm_exp_sub_sum_le 3 u
  have h1 := (Complex.re_le_norm _).trans h
  simp only [sum_range_succ, range_zero, sum_empty, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at h1
  norm_num [Nat.factorial, mul_pow, Complex.I_sq] at h1
  rw [← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_pow, Complex.ofReal_re] at h1
  linarith

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem charFun_sub_sum_eq {n : ℕ} (hμ : MemLp id n μ) (m : ℕ) (hm : m ≤ n + 1) (t : ℝ) :
    charFun μ t - ∑ j ∈ range m, (∫ x, x ^ j ∂μ : ℝ) * (t * Complex.I) ^ j / (j ! : ℂ) =
      ∫ x, (Complex.exp ((t * x : ℝ) * Complex.I) -
        ∑ j ∈ range m, ((t * x : ℝ) * Complex.I) ^ j / (j ! : ℂ)) ∂μ := by
  have hint : ∀ j ∈ range m, Integrable (fun x : ℝ => x ^ j) μ := fun j hj => by
    have hjn : ((j : ℕ) : ENNReal) ≤ n := by
      have := mem_range.1 hj
      exact_mod_cast (by omega : j ≤ n)
    have h1 := (hμ.mono_exponent hjn).integrable_norm_pow'
    refine h1.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
    rw [norm_pow]; rfl
  have hint' : ∀ j ∈ range m, Integrable
      (fun x : ℝ => ((t * x : ℝ) * Complex.I) ^ j / (j ! : ℂ)) μ := fun j hj => by
    refine ((hint j hj).ofReal.const_mul ((t * Complex.I) ^ j / (j ! : ℂ))).congr
      (ae_of_all _ fun x => ?_)
    simp only [Complex.ofReal_mul, Complex.coe_algebraMap, Complex.ofReal_pow]; ring
  have he : Integrable (fun x : ℝ => Complex.exp ((t * x : ℝ) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 : charFun μ t = ∫ x, Complex.exp ((t * x : ℝ) * Complex.I) ∂μ := by
    rw [charFun_apply_real]; simp only [Complex.ofReal_mul]
  have h2 : ∀ j, ((∫ x, x ^ j ∂μ : ℝ) : ℂ) * (t * Complex.I) ^ j / (j ! : ℂ) =
      ∫ x : ℝ, ((t * x : ℝ) * Complex.I) ^ j / (j ! : ℂ) ∂μ := fun j => by
    have h3 : ∀ x : ℝ, ((t * x : ℝ) * Complex.I) ^ j / (j ! : ℂ) =
        ((x ^ j : ℝ) : ℂ) * ((t * Complex.I) ^ j / (j ! : ℂ)) := fun x => by push_cast; ring
    simp only [h3]
    rw [integral_mul_const, integral_complex_ofReal, mul_div_assoc]
  rw [h1, integral_sub he (integrable_finsetSum _ hint'), integral_finsetSum _ hint']
  simp only [h2]

/-- Taylor expansion of the characteristic function with an absolute moment in the error. -/
theorem norm_charFun_sub_sum_le {n : ℕ} (hμ : MemLp id n μ) (t : ℝ) :
    ‖charFun μ t - ∑ j ∈ range n, (∫ x, x ^ j ∂μ : ℝ) * (t * Complex.I) ^ j / (j ! : ℂ)‖ ≤
      |t| ^ n * (∫ x, |x| ^ n ∂μ) / n ! := by
  rw [charFun_sub_sum_eq hμ n (by omega)]
  have hi : Integrable (fun x : ℝ => |x| ^ n) μ := hμ.integrable_norm_pow'
  refine (norm_integral_le_of_norm_le ((hi.const_mul (|t| ^ n)).div_const (n ! : ℝ))
    (ae_of_all _ fun x => ?_)).trans_eq ?_
  · refine (norm_exp_sub_sum_le n (t * x)).trans_eq ?_
    rw [abs_mul, mul_pow]
  · rw [integral_div, integral_const_mul]

end NormalApproximation
