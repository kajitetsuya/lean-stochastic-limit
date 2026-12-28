/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# The Lévy–Khintchine kernel

Truncation, weights, and elementary bounds for the integrand of the Lévy–Khintchine formula in an
inner product space.

* `radialClip x = x / max(1, ‖x‖)` is the (continuous) truncation function.
* `levyWeight x = min(1, ‖x‖²)` is the weight that a Lévy measure integrates, and
  `gaussWeight x = 1 − exp(−‖x‖²/2)` is an equivalent weight, which arises when exponents are
  averaged over a standard Gaussian variable.
* `levyKernel t x = exp(i⟪x, t⟫) − 1 − i⟪radialClip x, t⟫` is the integrand of the Lévy–Khintchine
  formula, and `modifiedLevyKernel t x = levyKernel t x + ⟪radialClip x, t⟫²/2` is `o(‖x‖²)` at the origin.
-/

open Complex (I exp)
open Filter Topology Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The truncation `x / max(1, ‖x‖)`, the projection to the closed unit ball. -/
noncomputable def radialClip (x : E) : E := (max 1 ‖x‖)⁻¹ • x

/-- The weight `min(1, ‖x‖²)`. -/
noncomputable def levyWeight (x : E) : ℝ := min 1 (‖x‖ ^ 2)

/-- The weight `1 − exp(−‖x‖²/2)`. -/
noncomputable def gaussWeight (x : E) : ℝ := 1 - Real.exp (-(‖x‖ ^ 2 / 2))

/-- The integrand `exp(i⟪x, t⟫) − 1 − i⟪radialClip x, t⟫` of the Lévy–Khintchine formula. -/
noncomputable def levyKernel (t x : E) : ℂ := exp (⟪x, t⟫ * I) - 1 - ⟪radialClip x, t⟫ * I

/-- The modified integrand `exp(i⟪x, t⟫) − 1 − i⟪radialClip x, t⟫ + ⟪radialClip x, t⟫²/2`. -/
noncomputable def modifiedLevyKernel (t x : E) : ℂ := levyKernel t x + (⟪radialClip x, t⟫ : ℂ) ^ 2 / 2

/-! ### Truncation -/

omit [InnerProductSpace ℝ E] in
theorem one_le_max_norm (x : E) : 1 ≤ max 1 ‖x‖ := le_max_left _ _

omit [InnerProductSpace ℝ E] in
theorem max_norm_pos (x : E) : 0 < max 1 ‖x‖ := one_pos.trans_le (one_le_max_norm x)

theorem radialClip_of_norm_le {x : E} (hx : ‖x‖ ≤ 1) : radialClip x = x := by simp [radialClip, max_eq_left hx]

@[simp] theorem radialClip_zero : radialClip (0 : E) = 0 := by simp [radialClip]

theorem norm_radialClip (x : E) : ‖radialClip x‖ = (max 1 ‖x‖)⁻¹ * ‖x‖ := by
  rw [radialClip, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (max_norm_pos x).le)]

theorem norm_radialClip_le_one (x : E) : ‖radialClip x‖ ≤ 1 := by
  rw [norm_radialClip, inv_mul_le_iff₀ (max_norm_pos x), mul_one]
  exact le_max_right _ _

theorem norm_radialClip_le (x : E) : ‖radialClip x‖ ≤ ‖x‖ := by
  rw [norm_radialClip]
  exact mul_le_of_le_one_left (norm_nonneg x) (inv_le_one_of_one_le₀ (one_le_max_norm x))

theorem radialClip_neg (x : E) : radialClip (-x) = -radialClip x := by simp [radialClip]

@[fun_prop]
theorem continuous_radialClip : Continuous (radialClip : E → E) :=
  ((continuous_const.max continuous_norm).inv₀ fun x => (max_norm_pos x).ne').smul continuous_id

/-- The truncation is Lipschitz. -/
theorem norm_radialClip_sub_le (x y : E) : ‖radialClip x - radialClip y‖ ≤ 2 * ‖x - y‖ := by
  have hx := max_norm_pos x
  have hy := max_norm_pos y
  have h1 : radialClip x - radialClip y =
      (max 1 ‖x‖)⁻¹ • (x - y) + ((max 1 ‖x‖)⁻¹ - (max 1 ‖y‖)⁻¹) • y := by
    simp only [radialClip, smul_sub, sub_smul]; abel
  have h2 : ‖(max 1 ‖x‖)⁻¹ • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_max_norm x))
  have h3 : ‖((max 1 ‖x‖)⁻¹ - (max 1 ‖y‖)⁻¹) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, inv_sub_inv hx.ne' hy.ne', Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos hx hy), div_mul_eq_mul_div, div_le_iff₀ (mul_pos hx hy)]
    have h4 : |max 1 ‖y‖ - max 1 ‖x‖| ≤ ‖x - y‖ := by
      rw [max_comm 1 ‖y‖, max_comm 1 ‖x‖]
      exact (abs_max_sub_max_le_abs _ _ _).trans
        ((abs_norm_sub_norm_le y x).trans (norm_sub_rev y x).le)
    have h5 : ‖y‖ ≤ max 1 ‖x‖ * max 1 ‖y‖ :=
      (le_max_right 1 ‖y‖).trans (le_mul_of_one_le_left hy.le (one_le_max_norm x))
    exact mul_le_mul h4 h5 (norm_nonneg _) (norm_nonneg _)
  rw [h1]
  linarith [norm_add_le ((max 1 ‖x‖)⁻¹ • (x - y)) (((max 1 ‖x‖)⁻¹ - (max 1 ‖y‖)⁻¹) • y)]

/-! ### Weights -/

omit [InnerProductSpace ℝ E] in
theorem levyWeight_nonneg (x : E) : 0 ≤ levyWeight x := le_min zero_le_one (sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem levyWeight_le_one (x : E) : levyWeight x ≤ 1 := min_le_left _ _

omit [InnerProductSpace ℝ E] in
theorem levyWeight_le_sq (x : E) : levyWeight x ≤ ‖x‖ ^ 2 := min_le_right _ _

omit [InnerProductSpace ℝ E] in
@[simp] theorem levyWeight_zero : levyWeight (0 : E) = 0 := by simp [levyWeight]

omit [InnerProductSpace ℝ E] in
theorem levyWeight_of_norm_le {x : E} (hx : ‖x‖ ≤ 1) : levyWeight x = ‖x‖ ^ 2 :=
  min_eq_right (pow_le_one₀ (norm_nonneg x) hx)

omit [InnerProductSpace ℝ E] in
theorem levyWeight_of_one_le {x : E} (hx : 1 ≤ ‖x‖) : levyWeight x = 1 :=
  min_eq_left (one_le_pow₀ hx)

theorem norm_radialClip_sq (x : E) : ‖radialClip x‖ ^ 2 = levyWeight x := by
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [radialClip_of_norm_le hx, levyWeight_of_norm_le hx]
  · rw [levyWeight_of_one_le hx, norm_radialClip, max_eq_right hx,
      inv_mul_cancel₀ (one_pos.trans_le hx).ne', one_pow]

omit [InnerProductSpace ℝ E] in
theorem levyWeight_pos {x : E} (hx : x ≠ 0) : 0 < levyWeight x :=
  lt_min one_pos (pow_pos (norm_pos_iff.2 hx) 2)

omit [InnerProductSpace ℝ E] in
@[fun_prop]
theorem continuous_levyWeight : Continuous (levyWeight : E → ℝ) :=
  continuous_const.min (continuous_norm.pow 2)

omit [InnerProductSpace ℝ E] in
@[fun_prop]
theorem continuous_gaussWeight : Continuous (gaussWeight : E → ℝ) := by
  unfold gaussWeight; fun_prop

omit [InnerProductSpace ℝ E] in
@[simp] theorem gaussWeight_zero : gaussWeight (0 : E) = 0 := by simp [gaussWeight]

omit [InnerProductSpace ℝ E] in
theorem gaussWeight_nonneg (x : E) : 0 ≤ gaussWeight x := by
  have : Real.exp (-(‖x‖ ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [sq_nonneg ‖x‖])
  unfold gaussWeight; linarith

omit [InnerProductSpace ℝ E] in
theorem gaussWeight_pos {x : E} (hx : x ≠ 0) : 0 < gaussWeight x := by
  have h := pow_pos (norm_pos_iff.2 hx) 2
  have : Real.exp (-(‖x‖ ^ 2 / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold gaussWeight; linarith

omit [InnerProductSpace ℝ E] in
theorem gaussWeight_le_levyWeight (x : E) : gaussWeight x ≤ levyWeight x := by
  refine le_min ?_ ?_
  · unfold gaussWeight; linarith [Real.exp_pos (-(‖x‖ ^ 2 / 2))]
  · unfold gaussWeight; linarith [Real.add_one_le_exp (-(‖x‖ ^ 2 / 2)), sq_nonneg ‖x‖]

omit [InnerProductSpace ℝ E] in
theorem levyWeight_le_gaussWeight (x : E) : levyWeight x ≤ 3 * gaussWeight x := by
  set v := ‖x‖ ^ 2 / 2 with hv
  have hv0 : 0 ≤ v := by positivity
  have h1 : Real.exp (-v) * (1 + v) ≤ 1 := by
    have := Real.add_one_le_exp v
    calc Real.exp (-v) * (1 + v) ≤ Real.exp (-v) * Real.exp v := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos (-v)
  have h2 : ‖x‖ ^ 2 = 2 * v := by rw [hv]; ring
  unfold gaussWeight
  rw [← hv]
  rcases le_total (‖x‖ ^ 2) 1 with h | h
  · refine (levyWeight_le_sq x).trans ?_
    rw [h2] at h ⊢
    nlinarith
  · refine (levyWeight_le_one x).trans ?_
    rw [h2] at h
    nlinarith

/-! ### Kernels -/

@[simp] theorem levyKernel_zero_right (t : E) : levyKernel t 0 = 0 := by simp [levyKernel]

@[simp] theorem levyKernel_zero_left (x : E) : levyKernel 0 x = 0 := by simp [levyKernel]

@[simp] theorem modifiedLevyKernel_zero_right (t : E) : modifiedLevyKernel t 0 = 0 := by simp [modifiedLevyKernel]

theorem continuous_levyKernel_uncurry : Continuous fun p : E × E => levyKernel p.1 p.2 := by
  unfold levyKernel; fun_prop

@[fun_prop]
theorem continuous_levyKernel (t : E) : Continuous (levyKernel t) := by
  unfold levyKernel; fun_prop

@[fun_prop]
theorem continuous_modifiedLevyKernel (t : E) : Continuous (modifiedLevyKernel t) := by
  unfold modifiedLevyKernel; fun_prop

theorem levyKernel_re (t x : E) : (levyKernel t x).re = -(1 - Real.cos ⟪x, t⟫) := by
  simp [levyKernel, Complex.exp_ofReal_mul_I_re]

/-- Third-order Taylor bound for `x ↦ e^{ix}`. -/
theorem norm_cexp_sub_taylor_three_le (x : ℝ) (hx : |x| ≤ 1) :
    ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ |x| ^ 3 := by
  have hn : ‖(x : ℂ) * I‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hn]; exact hx) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + x * I - (x : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [Nat.factorial, Nat.succ_eq_add_one]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsum, hn] at h
  have heq : exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2 =
      exp (x * I) - (1 + x * I - (x : ℂ) ^ 2 / 2) := by ring
  rw [heq]
  refine h.trans ?_
  have h3 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  norm_num
  nlinarith

/-- `|e^{ix} − 1 − ix| ≤ 2x²`. -/
theorem norm_cexp_sub_taylor_two_le (x : ℝ) : ‖exp (x * I) - 1 - x * I‖ ≤ 2 * x ^ 2 := by
  have h1 : ‖exp (x * I) - 1‖ ≤ |x| := by
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    rwa [mul_comm, Real.norm_eq_abs] at this
  rcases le_or_gt |x| 1 with hx | hx
  · have h := norm_cexp_sub_taylor_three_le x hx
    have h2 : ‖(x : ℂ) ^ 2 / 2‖ = x ^ 2 / 2 := by simp
    have h3 : exp (x * I) - 1 - x * I =
      (exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2) - (x : ℂ) ^ 2 / 2 := by ring
    rw [h3]
    refine (norm_sub_le _ _).trans ?_
    rw [h2]
    have : |x| ^ 3 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x, sq_nonneg |x|]
    nlinarith [sq_nonneg x]
  · refine (norm_sub_le _ _).trans ?_
    have h2 : ‖(x : ℂ) * I‖ = |x| := by simp
    rw [h2]
    have : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    linarith

theorem abs_inner_radialClip_le (t x : E) : |⟪radialClip x, t⟫| ≤ ‖t‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact mul_le_of_le_one_left (norm_nonneg t) (norm_radialClip_le_one x)

theorem inner_radialClip_sq_le (t x : E) : ⟪radialClip x, t⟫ ^ 2 ≤ ‖t‖ ^ 2 * levyWeight x := by
  rw [← norm_radialClip_sq, ← sq_abs, ← mul_pow, mul_comm ‖t‖]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

theorem norm_levyKernel_le (t x : E) : ‖levyKernel t x‖ ≤ (3 + 3 * ‖t‖ ^ 2) * levyWeight x := by
  have ht := norm_nonneg t
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [levyKernel, radialClip_of_norm_le hx, levyWeight_of_norm_le hx]
    refine (norm_cexp_sub_taylor_two_le _).trans ?_
    have h : ⟪x, t⟫ ^ 2 ≤ ‖t‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← sq_abs, ← mul_pow, mul_comm ‖t‖]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    nlinarith [sq_nonneg ‖x‖, sq_nonneg (‖t‖ * ‖x‖)]
  · rw [levyWeight_of_one_le hx, mul_one, levyKernel]
    have h1 : ‖exp (⟪x, t⟫ * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have h2 : ‖(⟪radialClip x, t⟫ : ℂ) * I‖ ≤ ‖t‖ := by simpa using abs_inner_radialClip_le t x
    calc _ ≤ ‖exp (⟪x, t⟫ * I)‖ + ‖(1 : ℂ)‖ + ‖(⟪radialClip x, t⟫ : ℂ) * I‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ 1 + 1 + ‖t‖ := by rw [h1, norm_one]; gcongr
      _ ≤ _ := by nlinarith [sq_nonneg (‖t‖ - 1)]

theorem norm_modifiedLevyKernel_le (t x : E) : ‖modifiedLevyKernel t x‖ ≤ (3 + 4 * ‖t‖ ^ 2) * levyWeight x := by
  have h1 : ‖(⟪radialClip x, t⟫ : ℂ) ^ 2 / 2‖ = ⟪radialClip x, t⟫ ^ 2 / 2 := by simp
  refine (norm_add_le _ _).trans ?_
  rw [h1]
  have := norm_levyKernel_le t x
  have := inner_radialClip_sq_le t x
  have := mul_nonneg (sq_nonneg ‖t‖) (levyWeight_nonneg x)
  linarith

/-- The modified kernel is of third order at the origin. -/
theorem norm_modifiedLevyKernel_le_cube (t x : E) (hx : ‖x‖ ≤ 1) (hxt : ‖x‖ * ‖t‖ ≤ 1) :
    ‖modifiedLevyKernel t x‖ ≤ ‖t‖ ^ 3 * ‖x‖ * levyWeight x := by
  have h0 : |⟪x, t⟫| ≤ ‖x‖ * ‖t‖ := abs_real_inner_le_norm x t
  rw [modifiedLevyKernel, levyKernel, radialClip_of_norm_le hx, levyWeight_of_norm_le hx]
  refine (norm_cexp_sub_taylor_three_le _ (h0.trans hxt)).trans ?_
  calc |⟪x, t⟫| ^ 3 ≤ (‖x‖ * ‖t‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) h0 3
    _ = _ := by ring

/-- The modified kernel divided by the Gaussian weight; this function is continuous and bounded. -/
noncomputable def modifiedKernelRatio (t x : E) : ℂ := modifiedLevyKernel t x / gaussWeight x

theorem norm_modifiedKernelRatio_le (t x : E) : ‖modifiedKernelRatio t x‖ ≤ 3 * (3 + 4 * ‖t‖ ^ 2) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [modifiedKernelRatio]; positivity
  have hw := gaussWeight_pos hx
  rw [modifiedKernelRatio, norm_div, Complex.norm_of_nonneg hw.le, div_le_iff₀ hw]
  refine (norm_modifiedLevyKernel_le t x).trans ?_
  have := levyWeight_le_gaussWeight x
  calc _ ≤ (3 + 4 * ‖t‖ ^ 2) * (3 * gaussWeight x) := by gcongr
    _ = _ := by ring

theorem continuous_modifiedKernelRatio (t : E) : Continuous (modifiedKernelRatio t) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · have h0 : modifiedKernelRatio t 0 = 0 := by simp [modifiedKernelRatio]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : E => 3 * ‖t‖ ^ 3 * ‖x‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun x : E => 3 * ‖t‖ ^ 3 * ‖x‖ := by fun_prop
      simpa using this.tendsto 0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    have h1 : ∀ᶠ x : E in 𝓝 0, ‖x‖ < 1 := by
      have : Continuous fun x : E => ‖x‖ := continuous_norm
      exact (this.tendsto 0).eventually (gt_mem_nhds (by simp))
    have h2 : ∀ᶠ x : E in 𝓝 0, ‖x‖ * ‖t‖ < 1 := by
      have : Continuous fun x : E => ‖x‖ * ‖t‖ := by fun_prop
      exact (this.tendsto 0).eventually (gt_mem_nhds (by simp))
    filter_upwards [h1, h2] with x hx1 hx2
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0]
    have hw := gaussWeight_pos hx
    rw [modifiedKernelRatio, norm_div, Complex.norm_of_nonneg hw.le, div_le_iff₀ hw]
    refine (norm_modifiedLevyKernel_le_cube t x hx1.le hx2.le).trans ?_
    have := levyWeight_le_gaussWeight x
    calc _ ≤ ‖t‖ ^ 3 * ‖x‖ * (3 * gaussWeight x) := by gcongr
      _ = _ := by ring
  · unfold modifiedKernelRatio
    refine (continuous_modifiedLevyKernel t).continuousAt.div ?_ ?_
    · exact (Complex.continuous_ofReal.comp continuous_gaussWeight).continuousAt
    · exact_mod_cast (gaussWeight_pos hx).ne'

theorem modifiedKernelRatio_mul (t x : E) : modifiedKernelRatio t x * gaussWeight x = modifiedLevyKernel t x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact div_mul_cancel₀ _ (by exact_mod_cast (gaussWeight_pos hx).ne')

end InfinitelyDivisible
