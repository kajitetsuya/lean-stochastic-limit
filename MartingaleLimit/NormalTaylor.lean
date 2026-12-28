/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

/-!
# An expansion of the normal distribution function in space and time

For the standard normal distribution function `Φ`, the function `(s, r) ↦ Φ ((c - s) / √r)` solves the
backward heat equation. A step `x` in space and a decrease `τ` of the remaining variance change it by a
polynomial in `x` and `τ` with bounded coefficients, up to an error of order `|x| ^ p + τ ^ (p / 2)`,
for `2 < p ≤ 4`. After scaling, the step is `Φ (z) → Φ ((z - y) / √(1 - η))`. The expansion holds for all
sizes of the step, since it is trivial for large ones.

This is the analytic part of the rate of convergence in the martingale central limit theorem.

## Main results

* `hasDerivAt_normalCDF`: the derivative of `Φ` is the density.
* `exists_normalCDF_expansion`: the expansion.
* `abs_normalCDF_sub_le`, `abs_normalCDF_div_sub_le`: elementary continuity bounds.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace MartingaleLimit

/-- The standard normal distribution function. -/
noncomputable def normalCDF (x : ℝ) : ℝ := (gaussianReal 0 1).real (Iic x)

/-- The standard normal density. -/
noncomputable def normalPDF (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

theorem normalPDF_eq (x : ℝ) : normalPDF x = (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := by
  simp [normalPDF, gaussianPDFReal]

theorem continuous_normalPDF : Continuous normalPDF := by
  simp only [funext normalPDF_eq]; fun_prop

theorem normalPDF_nonneg (x : ℝ) : 0 ≤ normalPDF x := gaussianPDFReal_nonneg 0 1 x

theorem normalCDF_nonneg (x : ℝ) : 0 ≤ normalCDF x := measureReal_nonneg

theorem normalCDF_le_one (x : ℝ) : normalCDF x ≤ 1 := measureReal_le_one

theorem normalCDF_mono : Monotone normalCDF := fun _ _ h =>
  measureReal_mono (Iic_subset_Iic.2 h)

theorem normalPDF_le_one (x : ℝ) : normalPDF x ≤ 1 := by
  rw [normalPDF_eq]
  have h1 : (√(2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (Real.exp_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- `x ^ (2 n) φ(x) ≤ 2 ^ n n!`. -/
theorem pow_mul_normalPDF_le (n : ℕ) (x : ℝ) : (x ^ 2) ^ n * normalPDF x ≤ 2 ^ n * n.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (x ^ 2 / 2) (by positivity) n
  have h2 : (√(2 * Real.pi))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith [Real.two_le_pi]))
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [normalPDF_eq]
  rw [div_le_iff₀ hf, div_pow, div_le_iff₀ (by positivity)] at h1
  have h3 : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h4 : (x ^ 2) ^ n * Real.exp (-x ^ 2 / 2) ≤ 2 ^ n * n.factorial := by
    calc _ ≤ Real.exp (x ^ 2 / 2) * n.factorial * 2 ^ n * Real.exp (-x ^ 2 / 2) := by gcongr
      _ = (Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) * (2 ^ n * n.factorial) := by ring
      _ = _ := by rw [h3, one_mul]
  calc _ = (√(2 * Real.pi))⁻¹ * ((x ^ 2) ^ n * Real.exp (-x ^ 2 / 2)) := by ring
    _ ≤ 1 * (2 ^ n * n.factorial) := by gcongr
    _ = _ := one_mul _

theorem abs_mul_normalPDF_le (x : ℝ) : |x * normalPDF x| ≤ 2 := by
  have h1 := pow_mul_normalPDF_le 1 x
  have h2 := normalPDF_nonneg x
  have h3 := normalPDF_le_one x
  norm_num at h1
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h2 (sq_nonneg (x - 1)), mul_nonneg h2 (sq_nonneg (x + 1))]

theorem abs_sq_mul_normalPDF_le (x : ℝ) : |(x ^ 2 - 1) * normalPDF x| ≤ 2 := by
  have h1 := pow_mul_normalPDF_le 1 x
  have h2 := normalPDF_nonneg x
  have h3 := normalPDF_le_one x
  norm_num at h1
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h2 (sq_nonneg x)]

theorem abs_cube_mul_normalPDF_le (x : ℝ) : |x ^ 3 * normalPDF x| ≤ 5 := by
  have h1 := pow_mul_normalPDF_le 1 x
  have h2 := pow_mul_normalPDF_le 2 x
  have h3 := normalPDF_nonneg x
  norm_num [Nat.factorial] at h1 h2
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg h3 (sq_nonneg (x ^ 2 - x)), mul_nonneg h3 (sq_nonneg (x ^ 2 + x))]

theorem hasDerivAt_normalCDF (x : ℝ) : HasDerivAt normalCDF (normalPDF x) x := by
  have hint : Integrable normalPDF := integrable_gaussianPDFReal 0 1
  have h1 : ∀ y, normalCDF y = ∫ t in Iic y, normalPDF t := fun y => by
    rw [normalCDF, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg fun t => gaussianPDFReal_nonneg 0 1 t)]
    rfl
  have h2 : normalCDF = fun y => (∫ t in Iic x, normalPDF t) + ∫ t in x..y, normalPDF t := by
    funext y
    rw [h1, intervalIntegral.integral_Iic_sub_Iic hint.integrableOn hint.integrableOn |>.symm]
    ring
  rw [h2]
  exact (intervalIntegral.integral_hasDerivAt_right (continuous_normalPDF.intervalIntegrable _ _)
    (continuous_normalPDF.stronglyMeasurableAtFilter _ _) continuous_normalPDF.continuousAt).const_add _

theorem hasDerivAt_normalPDF (x : ℝ) : HasDerivAt normalPDF (-(x * normalPDF x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
      ((√(2 * Real.pi))⁻¹ * (Real.exp (-x ^ 2 / 2) * (-(2 * x) / 2))) x := by
    have h2 := (((hasDerivAt_pow 2 x).neg.div_const 2).exp).const_mul (√(2 * Real.pi))⁻¹
    simpa using h2
  rw [funext normalPDF_eq]
  convert h1 using 1
  ring

theorem hasDerivAt_normalPDF_one (x : ℝ) :
    HasDerivAt (fun x => -(x * normalPDF x)) ((x ^ 2 - 1) * normalPDF x) x := by
  convert ((hasDerivAt_id x).mul (hasDerivAt_normalPDF x)).neg using 1
  · rfl
  · simp only [id_eq]; ring

theorem hasDerivAt_normalPDF_two (x : ℝ) :
    HasDerivAt (fun x => (x ^ 2 - 1) * normalPDF x) ((3 * x - x ^ 3) * normalPDF x) x := by
  convert ((hasDerivAt_pow 2 x).sub_const 1).mul (hasDerivAt_normalPDF x) using 1
  simp; ring

/-- A function with derivative at most `M` between `z` and `z + h`. -/
private theorem abs_sub_le_of_deriv {f f' : ℝ → ℝ} {z h M : ℝ}
    (hf : ∀ θ, |θ| ≤ |h| → HasDerivAt f (f' θ) (z + θ)) (hM : ∀ θ, |θ| ≤ |h| → |f' θ| ≤ M) :
    |f (z + h) - f z| ≤ M * |h| := by
  have hconv : Convex ℝ (Icc (-|h|) |h|) := convex_Icc _ _
  have h1 := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun θ => f (z + θ)) (f' := f')
    (C := M) (x := 0) (y := h) (fun θ hθ => ((hf θ (abs_le.2 hθ)).comp_const_add z θ).hasDerivWithinAt)
    (fun θ hθ => hM θ (abs_le.2 hθ)) ⟨by simp, abs_nonneg h⟩ (abs_le.1 le_rfl)
  simpa [Real.norm_eq_abs] using h1

private theorem hasDerivAt_shift {f : ℝ → ℝ} {f' z θ : ℝ} (h : HasDerivAt f f' (z + θ)) :
    HasDerivAt (fun θ => f (z + θ)) f' θ := h.comp_const_add z θ

/-- Taylor's formula of the first order with a bound for the second derivative. -/
private theorem taylor_one {f f1 f2 : ℝ → ℝ} {M : ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (hM : ∀ x, |f2 x| ≤ M) (z h : ℝ) :
    |f (z + h) - f z - h * f1 z| ≤ M * h ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have key := abs_sub_le_of_deriv (f := fun x => f x - (x - z) * f1 z) (f' := fun θ => f1 (z + θ) - f1 z)
    (z := z) (h := h) (M := M * |h|) (fun θ _ => by
      simpa using (h1 (z + θ)).fun_sub (((hasDerivAt_id (z + θ)).sub_const z).mul_const (f1 z)))
    fun θ hθ => (abs_sub_le_of_deriv (f' := fun θ => f2 (z + θ)) (fun θ _ => h2 _)
      fun θ _ => hM _).trans (by gcongr)
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr 1; ring
  · rw [mul_assoc, ← sq, sq_abs]

/-- Taylor's formula of the third order with a bound for the fourth derivative. -/
private theorem taylor_three {f f1 f2 f3 f4 : ℝ → ℝ} {M : ℝ} (h1 : ∀ x, HasDerivAt f (f1 x) x)
    (h2 : ∀ x, HasDerivAt f1 (f2 x) x) (h3 : ∀ x, HasDerivAt f2 (f3 x) x)
    (h4 : ∀ x, HasDerivAt f3 (f4 x) x) (hM : ∀ x, |f4 x| ≤ M) (z h : ℝ) :
    |f (z + h) - f z - h * f1 z - h ^ 2 / 2 * f2 z - h ^ 3 / 6 * f3 z| ≤ M * h ^ 4 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hid : ∀ x, HasDerivAt (fun x => x - z) 1 x := fun x => (hasDerivAt_id x).sub_const z
  have hsq : ∀ x, HasDerivAt (fun x => (x - z) ^ 2 / 2) (x - z) x := fun x => by
    convert ((hid x).pow 2).div_const 2 using 1; simp
  have hcb : ∀ x, HasDerivAt (fun x => (x - z) ^ 3 / 6) ((x - z) ^ 2 / 2) x := fun x => by
    convert ((hid x).pow 3).div_const 6 using 1; simp; ring
  -- the remainder of `f1`
  have s2 : ∀ h, |f1 (z + h) - f1 z - h * f2 z - h ^ 2 / 2 * f3 z| ≤ M * |h| ^ 3 := fun h => by
    have key := abs_sub_le_of_deriv (f := fun x => f1 x - (x - z) * f2 z - (x - z) ^ 2 / 2 * f3 z)
      (f' := fun θ => f2 (z + θ) - f2 z - θ * f3 z) (z := z) (h := h) (M := M * h ^ 2) (fun θ _ => by
        simpa using ((h2 (z + θ)).fun_sub ((hid (z + θ)).mul_const (f2 z))).fun_sub
          ((hsq (z + θ)).mul_const (f3 z)))
      fun θ hθ => (taylor_one h3 h4 hM z θ).trans (by
        have := sq_le_sq.2 hθ; gcongr)
    refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
    · congr 1; ring
    · rw [← sq_abs h]; ring
  have key := abs_sub_le_of_deriv
    (f := fun x => f x - (x - z) * f1 z - (x - z) ^ 2 / 2 * f2 z - (x - z) ^ 3 / 6 * f3 z)
    (f' := fun θ => f1 (z + θ) - f1 z - θ * f2 z - θ ^ 2 / 2 * f3 z) (z := z) (h := h)
    (M := M * |h| ^ 3) (fun θ _ => by
      simpa using (((h1 (z + θ)).fun_sub ((hid (z + θ)).mul_const (f1 z))).fun_sub
        ((hsq (z + θ)).mul_const (f2 z))).fun_sub ((hcb (z + θ)).mul_const (f3 z)))
    fun θ hθ => (s2 θ).trans (by gcongr)
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr 1; ring
  · rw [show M * |h| ^ 3 * |h| = M * (|h| ^ 2) ^ 2 by ring, sq_abs]; ring

/-- The expansion in the variance. -/
private theorem abs_normalCDF_div_sqrt_sub_le (w : ℝ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    |normalCDF (w / √(1 - η)) - normalCDF w - η * (w * normalPDF w / 2)| ≤ 11 * η ^ 2 := by
  set x : ℝ → ℝ := fun θ => w / √(1 - θ) with hx
  have hρ : ∀ θ, |θ| ≤ |η| → 1 / 2 ≤ 1 - θ := fun θ hθ => by
    rw [abs_of_nonneg h0] at hθ; linarith [le_abs_self θ]
  have hxd : ∀ θ, |θ| ≤ |η| → HasDerivAt x (x θ / (2 * (1 - θ))) θ := fun θ hθ => by
    have h2 : 0 < 1 - θ := by linarith [hρ θ hθ]
    have h3 := Real.sqrt_pos.2 h2
    have h4 : HasDerivAt (fun θ : ℝ => 1 - θ) (-1) θ := by
      simpa using (hasDerivAt_id θ).const_sub 1
    have h5 := (hasDerivAt_const θ w).div (h4.sqrt h2.ne') h3.ne'
    convert h5 using 1
    have h6 := Real.sq_sqrt h2.le
    simp only [hx]
    field_simp
    rw [h6]; ring
  set G1 : ℝ → ℝ := fun θ => x θ * normalPDF (x θ) / (2 * (1 - θ)) with hG1
  have hG : ∀ θ, |θ| ≤ |η| → HasDerivAt (fun θ => normalCDF (x θ)) (G1 θ) θ := fun θ hθ => by
    convert (hasDerivAt_normalCDF (x θ)).comp θ (hxd θ hθ) using 1
    · rfl
    · simp only [hG1]; ring
  have hG' : ∀ θ, |θ| ≤ |η| → HasDerivAt G1 (((x θ * normalPDF (x θ)) * 3 -
      x θ ^ 3 * normalPDF (x θ)) / (4 * (1 - θ) ^ 2)) θ := fun θ hθ => by
    have h2 : 0 < 1 - θ := by linarith [hρ θ hθ]
    have h3 := ((hasDerivAt_normalPDF_one (x θ)).neg.comp θ (hxd θ hθ))
    have h4 : HasDerivAt (fun θ : ℝ => 2 * (1 - θ)) (2 * -1) θ := by
      simpa using ((hasDerivAt_id θ).const_sub 1).const_mul 2
    have h5 := h3.div h4 (by positivity)
    convert h5 using 1
    · funext θ
      simp only [hG1, Pi.div_apply, Function.comp_apply, Pi.neg_apply, neg_neg]
    · simp only [Function.comp_apply, Pi.neg_apply]
      field_simp
      ring
  have hbd : ∀ θ, |θ| ≤ |η| → |((x θ * normalPDF (x θ)) * 3 - x θ ^ 3 * normalPDF (x θ)) /
      (4 * (1 - θ) ^ 2)| ≤ 11 := fun θ hθ => by
    have h2 := hρ θ hθ
    have h3 : 1 ≤ 4 * (1 - θ) ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * (1 - θ) ^ 2)]
    refine (div_le_self (abs_nonneg _) h3).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul _ (3 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_mul_normalPDF_le (x θ), abs_cube_mul_normalPDF_le (x θ)]
  have key := abs_sub_le_of_deriv (f := fun θ => normalCDF (x θ) - θ * G1 0)
    (f' := fun θ => G1 θ - G1 0) (z := 0) (h := η) (M := 11 * |η|) (fun θ hθ => by
      rw [zero_add]
      simpa using (hG θ hθ).fun_sub ((hasDerivAt_id θ).mul_const (G1 0)))
    fun θ hθ => by
      have h2 := abs_sub_le_of_deriv (f := G1) (z := 0) (h := θ) (M := 11) (fun θ' hθ' => by
        rw [zero_add]; exact hG' θ' (hθ'.trans hθ)) fun θ' hθ' => hbd θ' (hθ'.trans hθ)
      rw [zero_add] at h2
      exact h2.trans (by gcongr)
  have hx0 : x 0 = w := by simp [hx]
  simp only [zero_add, zero_mul, sub_zero, hG1, hx0, mul_one] at key
  refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
  · congr 1; ring
  · rw [mul_assoc, ← sq, sq_abs]

/-- The expansion for small steps. -/
private theorem abs_expansion_small (z y : ℝ) {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    |normalCDF ((z - y) / √(1 - η)) - normalCDF z + y * normalPDF z +
      (y ^ 2 - η) / 2 * (z * normalPDF z) + (y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z)| ≤
      11 * η ^ 2 + 11 * y ^ 4 + 11 * η * y ^ 2 := by
  have hb : ∀ x, |(3 * x - x ^ 3) * normalPDF x| ≤ 11 := fun x => by
    rw [sub_mul]
    refine (abs_sub _ _).trans ?_
    rw [mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_mul_normalPDF_le x, abs_cube_mul_normalPDF_le x]
  have hA := abs_normalCDF_div_sqrt_sub_le (z - y) h0 h1
  have hB := taylor_three hasDerivAt_normalCDF hasDerivAt_normalPDF hasDerivAt_normalPDF_one
    hasDerivAt_normalPDF_two hb z (-y)
  have hC := taylor_one hasDerivAt_normalPDF_one hasDerivAt_normalPDF_two hb z (-y)
  rw [← sub_eq_add_neg] at hB hC
  have hC' : |η / 2 * (-((z - y) * normalPDF (z - y)) - -(z * normalPDF z) -
      -y * ((z ^ 2 - 1) * normalPDF z))| ≤ 11 * η * y ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ η / 2)]
    calc _ ≤ η / 2 * (11 * (-y) ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg h0 (sq_nonneg y)]
  have e : normalCDF ((z - y) / √(1 - η)) - normalCDF z + y * normalPDF z +
      (y ^ 2 - η) / 2 * (z * normalPDF z) + (y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z) =
      (normalCDF ((z - y) / √(1 - η)) - normalCDF (z - y) - η * ((z - y) * normalPDF (z - y) / 2)) +
      (normalCDF (z - y) - normalCDF z - -y * normalPDF z - (-y) ^ 2 / 2 * -(z * normalPDF z) -
        (-y) ^ 3 / 6 * ((z ^ 2 - 1) * normalPDF z)) -
      η / 2 * (-((z - y) * normalPDF (z - y)) - -(z * normalPDF z) -
        -y * ((z ^ 2 - 1) * normalPDF z)) := by ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hA (hB.trans_eq ?_))) hC')
  ring

/-- **Expansion of the normal distribution function in space and time.** For `2 < p ≤ 4` there are
`ϑ ∈ {0, 1}`, with `ϑ = 0` unless `p ≥ 3`, such that a step `y` in space and a relative
decrease `η` of the variance change `Φ (z)` to `Φ ((z - y) / √(1 - η))` as stated. The bound also holds
for steps that are not small; `√` is zero for negative numbers, and only `0 ≤ Φ ≤ 1` is used then. -/
theorem exists_normalCDF_expansion {p : ℝ} (hp : 2 < p) (hp4 : p ≤ 4) :
    ∃ ϑ : ℝ, (ϑ ≠ 0 → 3 ≤ p) ∧ ∀ z y η : ℝ, 0 ≤ η →
      |normalCDF ((z - y) / √(1 - η)) - normalCDF z + y * normalPDF z +
        (y ^ 2 - η) / 2 * (z * normalPDF z) +
          ϑ * ((y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z))| ≤
        200 * (|y| ^ p + η ^ (p / 2)) := by
  classical
  refine ⟨if 3 ≤ p then 1 else 0, fun h => by
    by_contra h'; exact h (by simp [h']), fun z y η hη => ?_⟩
  set ϑ : ℝ := if 3 ≤ p then 1 else 0 with hϑ
  set e := √η with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hee : η = e ^ 2 := (Real.sq_sqrt hη).symm
  set M := max |y| e with hM
  have hyM : |y| ≤ M := le_max_left _ _
  have heM : e ≤ M := le_max_right _ _
  have hM0 : 0 ≤ M := he0.trans heM
  have hMp : M ^ p ≤ |y| ^ p + η ^ (p / 2) := by
    have h1 : η ^ (p / 2) = e ^ p := by
      rw [he, Real.sqrt_eq_rpow, ← Real.rpow_mul hη]; congr 1; ring
    rw [h1]
    rcases max_cases |y| e with h | h <;> rw [hM, h.1]
    · linarith [Real.rpow_nonneg he0 p]
    · linarith [Real.rpow_nonneg (abs_nonneg y) p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hMp (by norm_num))
  have hy2 : y ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
  have hη2 : η ≤ M ^ 2 := by rw [hee]; gcongr
  have hP := abs_mul_normalPDF_le z
  have hP2 := abs_sq_mul_normalPDF_le z
  have hcub : |(y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z)| ≤ 2 * M ^ 3 := by
    rw [abs_mul]
    have h1 : |y ^ 3 / 6 - η * y / 2| ≤ M ^ 3 := by
      have h2 : |y ^ 3 / 6| ≤ M ^ 3 / 6 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; gcongr
      have h3 : |η * y / 2| ≤ M ^ 3 / 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg hη, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc _ ≤ M ^ 2 * M / 2 := by gcongr
          _ = _ := by ring
      refine (abs_sub _ _).trans ?_
      have : 0 ≤ M ^ 3 := by positivity
      linarith
    calc _ ≤ M ^ 3 * 2 := mul_le_mul h1 hP2 (abs_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  rcases le_or_gt M (1 / 2) with hs | hs
  · -- small steps
    have hη1 : η ≤ 1 / 2 := by nlinarith
    have h1 := abs_expansion_small z y hη hη1
    have h2 : 11 * η ^ 2 + 11 * y ^ 4 + 11 * η * y ^ 2 ≤ 33 * M ^ 4 := by
      have h3 : η ^ 2 ≤ (M ^ 2) ^ 2 := by gcongr
      have h4 : y ^ 4 ≤ (M ^ 2) ^ 2 := by
        rw [show y ^ 4 = (y ^ 2) ^ 2 by ring]; gcongr
      have h5 : η * y ^ 2 ≤ M ^ 2 * M ^ 2 := by gcongr
      nlinarith
    have hpow : ∀ k : ℕ, p ≤ k → M ^ k ≤ M ^ p := fun k hk => by
      rcases hM0.eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by linarith), zero_pow (by
          rintro rfl; norm_num at hk; linarith)]
      · rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge h (by linarith) hk
    have h4 := hpow 4 (by exact_mod_cast hp4)
    by_cases h3 : 3 ≤ p
    · simp only [hϑ, h3, ite_true, one_mul]
      refine (h1.trans h2).trans ?_
      have : 0 ≤ M ^ p := Real.rpow_nonneg hM0 p
      linarith
    · simp only [hϑ, h3, ite_false, zero_mul, add_zero]
      have h5 := hpow 3 (by push_cast; linarith)
      have h6 := abs_sub (normalCDF ((z - y) / √(1 - η)) - normalCDF z + y * normalPDF z +
        (y ^ 2 - η) / 2 * (z * normalPDF z) + (y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z))
        ((y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z))
      rw [add_sub_cancel_right] at h6
      have : 0 ≤ M ^ p := Real.rpow_nonneg hM0 p
      linarith
  · -- large steps
    have hpow : ∀ k : ℕ, (k : ℝ) ≤ p → M ^ k ≤ 16 * M ^ p := fun k hk => by
      have h1 : 1 ≤ 2 * M := by linarith
      calc M ^ k ≤ (2 * M) ^ k := by gcongr; linarith
        _ = (2 * M) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 * M) ^ p := Real.rpow_le_rpow_of_exponent_le h1 hk
        _ = 2 ^ p * M ^ p := Real.mul_rpow two_pos.le hM0
        _ ≤ 2 ^ (4 : ℝ) * M ^ p := by gcongr; norm_num
        _ = _ := by norm_num
    have b0 := hpow 0 (by push_cast; linarith)
    have b1 := hpow 1 (by push_cast; linarith)
    have b2 := hpow 2 (by push_cast; linarith)
    have a0 : |normalCDF ((z - y) / √(1 - η)) - normalCDF z| ≤ 1 := abs_le.2
      ⟨by linarith [normalCDF_nonneg ((z - y) / √(1 - η)), normalCDF_le_one z],
        by linarith [normalCDF_nonneg z, normalCDF_le_one ((z - y) / √(1 - η))]⟩
    have a1 : |y * normalPDF z| ≤ M := by
      rw [abs_mul, abs_of_nonneg (normalPDF_nonneg z)]
      calc _ ≤ M * 1 := mul_le_mul hyM (normalPDF_le_one z) (normalPDF_nonneg z) hM0
        _ = M := mul_one M
    have a2 : |(y ^ 2 - η) / 2 * (z * normalPDF z)| ≤ M ^ 2 := by
      rw [abs_mul]
      have h1 : |(y ^ 2 - η) / 2| ≤ M ^ 2 / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
        exact abs_le.2 ⟨by linarith [sq_nonneg y], by linarith⟩
      calc _ ≤ M ^ 2 / 2 * 2 := mul_le_mul h1 hP (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have a3 : |ϑ * ((y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z))| ≤ 32 * M ^ p := by
      by_cases h3 : 3 ≤ p
      · simp only [hϑ, h3, ite_true, one_mul]
        linarith [hpow 3 (by exact_mod_cast h3)]
      · simp only [hϑ, h3, ite_false, zero_mul, abs_zero]
        have : 0 ≤ M ^ p := Real.rpow_nonneg hM0 p
        linarith
    have t := (abs_add_le (normalCDF ((z - y) / √(1 - η)) - normalCDF z + y * normalPDF z +
      (y ^ 2 - η) / 2 * (z * normalPDF z)) (ϑ * ((y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z)))).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a0 a1)) a2)) a3)
    refine t.trans ?_
    rw [pow_zero] at b0
    rw [pow_one] at b1
    have : 0 ≤ M ^ p := Real.rpow_nonneg hM0 p
    linarith

/-- The normal distribution function is Lipschitz with constant one. -/
theorem abs_normalCDF_sub_le (x y : ℝ) : |normalCDF y - normalCDF x| ≤ |y - x| := by
  have h := abs_sub_le_of_deriv (f := normalCDF) (f' := fun θ => normalPDF (x + θ)) (z := x) (h := y - x)
    (M := 1) (fun θ _ => hasDerivAt_normalCDF _) fun θ _ => by
      rw [abs_of_nonneg (normalPDF_nonneg _)]; exact normalPDF_le_one _
  simpa using h

/-- A small change of the variance changes the distribution function little, uniformly. -/
theorem abs_normalCDF_div_sub_le (c : ℝ) {σ : ℝ} (hσ : 1 ≤ σ) :
    |normalCDF (c / σ) - normalCDF c| ≤ 2 * (σ - 1) := by
  have h0 : 0 < σ := by linarith
  have hd : ∀ θ ∈ Icc 1 σ, HasDerivWithinAt (fun θ => normalCDF (c / σ * θ))
      (normalPDF (c / σ * θ) * (c / σ)) (Icc 1 σ) θ := fun θ _ =>
    ((hasDerivAt_normalCDF (c / σ * θ)).comp θ (by
      simpa using (hasDerivAt_id θ).const_mul (c / σ))).hasDerivWithinAt
  have hb : ∀ θ ∈ Icc 1 σ, ‖normalPDF (c / σ * θ) * (c / σ)‖ ≤ 2 := fun θ hθ => by
    have h1 := abs_mul_normalPDF_le (c / σ * θ)
    have h2 : 0 < θ := by linarith [hθ.1]
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    rw [abs_mul, abs_mul, abs_of_pos h2] at h1
    refine le_trans ?_ h1
    have h3 : |c / σ| * |normalPDF (c / σ * θ)| * 1 ≤ |c / σ| * |normalPDF (c / σ * θ)| * θ := by
      gcongr; exact hθ.1
    linarith
  have key := (convex_Icc 1 σ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (right_mem_Icc.2 hσ) (left_mem_Icc.2 hσ)
  rw [mul_one, div_mul_cancel₀ c h0.ne', Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm 1 σ,
    abs_of_nonneg (by linarith : 0 ≤ σ - 1)] at key
  exact key

/-- The normal distribution is symmetric. -/
theorem normalCDF_neg (x : ℝ) : normalCDF (-x) = 1 - normalCDF x := by
  have h1 : (gaussianReal 0 1).map (fun y => -y) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h2 : normalCDF (-x) = (gaussianReal 0 1).real (Ici x) := by
    rw [normalCDF, ← h1, map_measureReal_apply measurable_neg measurableSet_Iic, h1]
    congr 1
    ext y; simp
  rw [h2, normalCDF, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic, measureReal_def,
    measureReal_def, measure_congr Ioi_ae_eq_Ici]

/-- Chebyshev's bound for the tail of the normal distribution. -/
theorem one_sub_normalCDF_le {x : ℝ} (hx : 0 < x) : 1 - normalCDF x ≤ 1 / x ^ 2 := by
  have h1 := meas_ge_le_variance_div_sq (μ := gaussianReal 0 1) (X := id) (memLp_id_gaussianReal 2) hx
  simp only [variance_id_gaussianReal, id_eq, integral_id_gaussianReal] at h1
  have h2 : 1 - normalCDF x = (gaussianReal 0 1).real (Ioi x) := by
    rw [normalCDF, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
  rw [h2, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono fun y hy => ?_).trans
    (h1.trans_eq (by simp)))
  change x ≤ |y - 0|
  rw [sub_zero]
  exact (le_of_lt hy).trans (le_abs_self y)

end MartingaleLimit
