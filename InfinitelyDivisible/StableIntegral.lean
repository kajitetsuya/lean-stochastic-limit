/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Polar

/-!
# The integrals behind the characteristic functions of stable laws

For `z` in the closed right half-plane:

* `integral_compensated_zero`: `∫ (exp(-z r) - 1) α r^(-α-1) dr = -Γ(1-α) z^α` for `0 < α < 1`;
* `integral_compensated_id`: `∫ (exp(-z r) - 1 + z r) α r^(-α-1) dr = -Γ(1-α) z^α` for `1 < α < 2`;
* `integral_compensated_min`: `∫ (exp(-z r) - 1 + z min(1, r)) r^(-2) dr = z log z + κ z` for `α = 1`,
  where `κ` is the value of the integral at `z = 1`.

Each identity is proved for real `z` by a change of variables, extended to the open half-plane by the
identity theorem for analytic functions, and extended to the imaginary axis by dominated convergence.
The case of the imaginary axis gives characteristic functions, and the case of positive real `z` gives
Laplace transforms.
-/

open Filter Topology Set MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

theorem norm_exp_sub_one_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1‖ ≤ 2 ∧ ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := by
  have h1 : ‖Complex.exp w - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one]
    have := Real.exp_le_one_iff.2 hw
    linarith
  refine ⟨h1, ?_⟩
  rcases le_total ‖w‖ 1 with h | h
  · exact Complex.norm_exp_sub_one_le h
  · linarith

theorem norm_exp_sub_one_sub_le_of_re_nonpos {w : ℂ} (hw : w.re ≤ 0) :
    ‖Complex.exp w - 1 - w‖ ≤ 3 * ‖w‖ ^ 2 := by
  rcases le_total ‖w‖ 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le h
    nlinarith [sq_nonneg ‖w‖]
  · have h1 := (norm_sub_le (Complex.exp w - 1) w).trans
      (add_le_add_left (norm_exp_sub_one_le_of_re_nonpos hw).1 _)
    nlinarith

/-- A compensator for the integrand `exp(-z r) - 1`: it is zero or the identity on `[0, 1]`, which
gives an integrand of order `r^p` at zero, and it grows at most like `r^q`. -/
structure IsCompensator (c : ℝ → ℝ) (p q : ℝ) : Prop where
  continuous : Continuous c
  near : (∀ r, 0 ≤ r → r ≤ 1 → c r = 0) ∧ p = 1 ∨ (∀ r, 0 ≤ r → r ≤ 1 → c r = r) ∧ p = 2
  far : ∀ r, 1 ≤ r → |c r| ≤ r ^ q
  nonneg : 0 ≤ q

/-- The compensated integrand. -/
noncomputable def compensatedExpKernel (c : ℝ → ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  Complex.exp (-(z * r)) - 1 + z * c r

/-- Its derivative in `z`. -/
noncomputable def compensatedExpKernelDeriv (c : ℝ → ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  -(r * Complex.exp (-(z * r))) + c r

variable {c : ℝ → ℝ} {p q α : ℝ}

theorem re_neg_mul_nonpos {z : ℂ} (hz : 0 ≤ z.re) {r : ℝ} (hr : 0 ≤ r) : (-(z * r)).re ≤ 0 := by
  simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have := mul_nonneg hz hr; linarith

theorem norm_mul_ofReal {z : ℂ} {r : ℝ} (hr : 0 ≤ r) : ‖-(z * r)‖ = ‖z‖ * r := by
  rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]

theorem IsCompensator.continuous_kernel (h : IsCompensator c p q) (z : ℂ) :
    Continuous (compensatedExpKernel c z) := by
  have := h.continuous
  unfold compensatedExpKernel; fun_prop

theorem IsCompensator.norm_kernel_le_near (h : IsCompensator c p q) {R : ℝ} {z : ℂ}
    (hz : 0 ≤ z.re) (hR : ‖z‖ ≤ R) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ‖compensatedExpKernel c z r‖ ≤ (3 * R ^ 2 + 2 * R + 2) * r ^ p := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hR
  have hw := re_neg_mul_nonpos hz hr.le
  rcases h.near with ⟨h0, rfl⟩ | ⟨h0, rfl⟩
  · rw [compensatedExpKernel, h0 r hr.le hr1, Complex.ofReal_zero, mul_zero, add_zero, Real.rpow_one]
    refine (norm_exp_sub_one_le_of_re_nonpos hw).2.trans ?_
    rw [norm_mul_ofReal hr.le]
    have h1 : ‖z‖ * r ≤ R * r := by gcongr
    nlinarith [mul_nonneg (sq_nonneg R) hr.le]
  · rw [compensatedExpKernel, h0 r hr.le hr1, Real.rpow_two]
    have h1 := norm_exp_sub_one_sub_le_of_re_nonpos hw
    rw [sub_neg_eq_add, norm_mul_ofReal hr.le] at h1
    refine h1.trans ?_
    have h2 : (‖z‖ * r) ^ 2 ≤ R ^ 2 * r ^ 2 := by rw [mul_pow]; gcongr
    nlinarith [mul_nonneg hR0 (sq_nonneg r), sq_nonneg r]

theorem IsCompensator.norm_kernel_le_far (h : IsCompensator c p q) {R : ℝ} {z : ℂ}
    (hz : 0 ≤ z.re) (hR : ‖z‖ ≤ R) {r : ℝ} (hr1 : 1 ≤ r) :
    ‖compensatedExpKernel c z r‖ ≤ (3 * R ^ 2 + 2 * R + 2) * r ^ q := by
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hR
  have hr : 0 ≤ r := zero_le_one.trans hr1
  have h1 : 1 ≤ r ^ q := Real.one_le_rpow hr1 h.nonneg
  have h2 : ‖z * (c r : ℂ)‖ ≤ R * r ^ q := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hR (h.far r hr1) (abs_nonneg _) hR0
  have h3 := (norm_add_le (Complex.exp (-(z * r)) - 1) (z * c r)).trans
    (add_le_add (norm_exp_sub_one_le_of_re_nonpos (re_neg_mul_nonpos hz hr)).1 h2)
  refine h3.trans ?_
  nlinarith [mul_nonneg (sq_nonneg R) (zero_le_one.trans h1), mul_nonneg hR0 (zero_le_one.trans h1)]

theorem IsCompensator.integrable_kernel (h : IsCompensator c p q) (hα : 0 < α) (hp : α < p)
    (hq : q < α) {z : ℂ} (hz : 0 ≤ z.re) : Integrable (compensatedExpKernel c z) (stableRadialMeasure α) :=
  integrable_stableRadialMeasure hα (h.continuous_kernel z) hp hq
    (fun _ hr hr1 => h.norm_kernel_le_near hz le_rfl hr hr1)
    fun _ hr1 => h.norm_kernel_le_far hz le_rfl hr1

/-- A dominating function: `K r^p` up to one and `K r^q` afterwards. -/
theorem exists_dominating (hα : 0 < α) (hp : α < p) (hq : q < α) (hp0 : 0 < p) (hq0 : 0 ≤ q)
    (K : ℝ) (hK : 0 ≤ K) : ∃ g : ℝ → ℝ, Integrable g (stableRadialMeasure α) ∧
      (∀ r, 0 < r → r ≤ 1 → K * r ^ p ≤ g r) ∧ ∀ r, 1 ≤ r → K * r ^ q ≤ g r := by
  have hc : Continuous fun r : ℝ => K * ((min 1 |r|) ^ p * (max 1 |r|) ^ q) := by
    refine continuous_const.mul (Continuous.mul ?_ ?_)
    · exact (by fun_prop : Continuous fun r : ℝ => min 1 |r|).rpow_const fun _ => Or.inr hp0.le
    · exact (by fun_prop : Continuous fun r : ℝ => max 1 |r|).rpow_const fun _ => Or.inr hq0
  have e1 : ∀ r : ℝ, 0 < r → r ≤ 1 → (min 1 |r|) ^ p * (max 1 |r|) ^ q = r ^ p := by
    intro r hr hr1
    rw [abs_of_pos hr, min_eq_right hr1, max_eq_left hr1, Real.one_rpow, mul_one]
  have e2 : ∀ r : ℝ, 1 ≤ r → (min 1 |r|) ^ p * (max 1 |r|) ^ q = r ^ q := by
    intro r hr1
    rw [abs_of_nonneg (zero_le_one.trans hr1), min_eq_left hr1, max_eq_right hr1, Real.one_rpow,
      one_mul]
  refine ⟨_, integrable_stableRadialMeasure (K := K) hα hc hp hq (fun r hr hr1 => ?_) (fun r hr1 => ?_),
    fun r hr hr1 => ?_, fun r hr1 => ?_⟩
  · rw [e1 r hr hr1, Real.norm_of_nonneg (by positivity)]
  · have : 0 < r := one_pos.trans_le hr1
    rw [e2 r hr1, Real.norm_of_nonneg (by positivity)]
  · rw [e1 r hr hr1]
  · rw [e2 r hr1]

theorem IsCompensator.p_pos (h : IsCompensator c p q) : 0 < p := by
  rcases h.near with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num

/-- The compensated integral is continuous on the closed right half-plane. -/
theorem IsCompensator.continuousOn_integral (h : IsCompensator c p q) (hα : 0 < α) (hp : α < p)
    (hq : q < α) :
    ContinuousOn (fun z => ∫ r, compensatedExpKernel c z r ∂(stableRadialMeasure α)) {z : ℂ | 0 ≤ z.re} := by
  intro z₀ hz₀
  obtain ⟨g, hg, h0, h1⟩ := exists_dominating hα hp hq h.p_pos h.nonneg
    (3 * (‖z₀‖ + 1) ^ 2 + 2 * (‖z₀‖ + 1) + 2) (by positivity)
  refine tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun z => (h.continuous_kernel z).aestronglyMeasurable) ?_ hg
    (Eventually.of_forall fun r => ?_)
  · have hb : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.re}] z₀, ‖z‖ ≤ ‖z₀‖ + 1 :=
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually (Iic_mem_nhds (by linarith)))
    filter_upwards [self_mem_nhdsWithin, hb] with z hz hzb
    filter_upwards [ae_stableRadialMeasure_pos α] with r hr
    rcases le_total r 1 with hr1 | hr1
    · exact (h.norm_kernel_le_near hz hzb hr hr1).trans (h0 r hr hr1)
    · exact (h.norm_kernel_le_far hz hzb hr1).trans (h1 r hr1)
  · exact (Continuous.tendsto (f := fun z : ℂ => compensatedExpKernel c z r)
      (by unfold compensatedExpKernel; fun_prop) z₀).mono_left nhdsWithin_le_nhds

theorem hasDerivAt_compensatedExpKernel (c : ℝ → ℝ) (z : ℂ) (r : ℝ) :
    HasDerivAt (fun z => compensatedExpKernel c z r) (compensatedExpKernelDeriv c z r) z := by
  have h1 : HasDerivAt (fun z : ℂ => -(z * r)) (-(1 * (r : ℂ))) z := ((hasDerivAt_id z).mul_const _).neg
  have h2 := (h1.cexp.sub_const 1).add ((hasDerivAt_id z).mul_const (c r : ℂ))
  exact h2.congr_deriv (by rw [compensatedExpKernelDeriv]; ring)

theorem mul_exp_neg_le {ε : ℝ} (hε : 0 < ε) (r : ℝ) : r * Real.exp (-(ε * r)) ≤ 1 / ε := by
  have h1 : ε * r ≤ Real.exp (ε * r) := by linarith [Real.add_one_le_exp (ε * r)]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hε]
  linarith

/-- The compensated integral is holomorphic in the open right half-plane. -/
theorem IsCompensator.analyticOnNhd_integral (h : IsCompensator c p q) (hα : 0 < α) (hp : α < p)
    (hq : q < α) : AnalyticOnNhd ℂ (fun z => ∫ r, compensatedExpKernel c z r ∂(stableRadialMeasure α))
      {z : ℂ | 0 < z.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun z₀ hz₀ => ?_) hopen
  have hz₀ : 0 < z₀.re := hz₀
  set ε := z₀.re / 2 with hε
  have hε0 : 0 < ε := by positivity
  set R := ‖z₀‖ + 1
  obtain ⟨g, hg, h0, h1⟩ := exists_dominating hα hp hq h.p_pos h.nonneg
    (1 / ε + 1 + 2 * R) (by positivity)
  let s : Set ℂ := {z | ε < z.re} ∩ {z | ‖z‖ < R}
  have hs : s ∈ 𝓝 z₀ := by
    refine IsOpen.mem_nhds ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)) ⟨?_, ?_⟩
    · change ε < z₀.re; linarith
    · change ‖z₀‖ < ‖z₀‖ + 1; linarith
  have hc := h.continuous
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := compensatedExpKernel c)
    (F' := compensatedExpKernelDeriv c) (bound := g) hs
    (Eventually.of_forall fun z => (h.continuous_kernel z).aestronglyMeasurable)
    (h.integrable_kernel hα hp hq hz₀.le)
    (Continuous.aestronglyMeasurable (by unfold compensatedExpKernelDeriv; fun_prop)) ?_ hg
    (Eventually.of_forall fun r z _ => hasDerivAt_compensatedExpKernel c z r)).2.differentiableAt
      |>.differentiableWithinAt
  filter_upwards [ae_stableRadialMeasure_pos α] with r hr z hz
  have hzε : ε < z.re := hz.1
  have hzR : ‖z‖ ≤ R := le_of_lt hz.2
  have hw := re_neg_mul_nonpos (hε0.trans hzε).le hr.le
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hzR
  rcases le_total r 1 with hr1 | hr1
  · refine le_trans ?_ (h0 r hr hr1)
    rcases h.near with ⟨hc0, rfl⟩ | ⟨hc0, rfl⟩
    · rw [compensatedExpKernelDeriv, hc0 r hr.le hr1, Complex.ofReal_zero, add_zero, norm_neg, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp, Real.rpow_one]
      have h2 := Real.exp_le_one_iff.2 hw
      have h3 : 0 ≤ 1 / ε := by positivity
      nlinarith [mul_nonneg hr.le h3, mul_nonneg hr.le hR0]
    · have h2 : compensatedExpKernelDeriv c z r = -(r * (Complex.exp (-(z * r)) - 1)) := by
        rw [compensatedExpKernelDeriv, hc0 r hr.le hr1]; ring
      rw [h2, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.rpow_two]
      have h3 := (norm_exp_sub_one_le_of_re_nonpos hw).2
      rw [norm_mul_ofReal hr.le] at h3
      have h4 : ‖z‖ * r ≤ R * r := by gcongr
      have h5 : r * ‖Complex.exp (-(z * r)) - 1‖ ≤ r * (2 * (R * r)) := by gcongr; linarith
      have h6 : 0 ≤ (1 / ε + 1) * r ^ 2 := by positivity
      nlinarith
  · refine le_trans ?_ (h1 r hr1)
    have h2 : ‖compensatedExpKernelDeriv c z r‖ ≤ 1 / ε + r ^ q := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_exp]
        refine le_trans ?_ (mul_exp_neg_le hε0 r)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hr.le
        simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        have := mul_le_mul_of_nonneg_right hzε.le hr.le
        linarith
      · rw [Complex.norm_real]; exact h.far r hr1
    have h3 : 1 ≤ r ^ q := Real.one_le_rpow hr1 h.nonneg
    have h4 : 0 ≤ 1 / ε := by positivity
    nlinarith [mul_nonneg hR0 (zero_le_one.trans h3), mul_le_mul_of_nonneg_left h3 h4]

/-- **Extension from the real axis to the closed half-plane.** -/
theorem IsCompensator.integral_eq (h : IsCompensator c p q) (hα : 0 < α) (hp : α < p) (hq : q < α)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re})
    (hreal : ∀ x : ℝ, 1 < x → ∫ r, compensatedExpKernel c x r ∂(stableRadialMeasure α) = G x) {z : ℂ}
    (hz : 0 ≤ z.re) (hGc : ContinuousAt G z) : ∫ r, compensatedExpKernel c z r ∂(stableRadialMeasure α) = G z := by
  have hpre : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : ∃ᶠ w in 𝓝[≠] (2 : ℂ), (∫ r, compensatedExpKernel c w r ∂(stableRadialMeasure α)) = G w := by
    have hlim : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact_mod_cast (Complex.continuous_ofReal.tendsto (2 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx : (2 : ℝ) < x := hx
        change (x : ℂ) ≠ 2
        exact_mod_cast hx.ne'
    refine hlim.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx : (2 : ℝ) < x := hx
    exact hreal x (by linarith)
  have hEq := (h.analyticOnNhd_integral hα hp hq).eqOn_of_preconnected_of_frequently_eq hG hpre
    (z₀ := 2) (by simp) h2
  -- approach the boundary along `z + ε`
  have hu : Tendsto (fun n : ℕ => z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 z) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [Function.comp_def] using this.const_add z
  have hre : ∀ n : ℕ, 0 < (z + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)).re := fun n => by
    rw [Complex.add_re, Complex.ofReal_re]
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have l1 := (h.continuousOn_integral hα hp hq z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hu, Eventually.of_forall fun n => (hre n).le⟩)
  exact tendsto_nhds_unique l1 ((hGc.tendsto.comp hu).congr fun n => (hEq (hre n)).symm)

/-! ### Values on the real axis -/

theorem integral_comp_mul_stableRadialMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hα : 0 < α) {x : ℝ} (hx : 0 < x) {g : ℝ → F} (hg : Continuous g) :
    ∫ r, g (x * r) ∂(stableRadialMeasure α) = (x ^ α) • ∫ r, g r ∂(stableRadialMeasure α) := by
  have h1 := integral_map (μ := stableRadialMeasure α) (measurable_const_mul x).aemeasurable
    (f := g) (by
      rw [map_mul_stableRadialMeasure hα hx]
      exact hg.stronglyMeasurable.aestronglyMeasurable)
  rw [← h1, map_mul_stableRadialMeasure hα hx, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-- Integration by parts for the radial measure. -/
theorem integral_stableRadialMeasure_by_parts (hα : 0 < α) {g g' : ℝ → ℝ}
    (hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt g (g' r) r) (hg : Integrable g (stableRadialMeasure α))
    (hg' : IntegrableOn (fun r => g' r * r ^ (-α)) (Ioi 0))
    (h0 : Tendsto (fun r => g r * r ^ (-α)) (𝓝[>] 0) (𝓝 0))
    (h1 : Tendsto (fun r => g r * r ^ (-α)) atTop (𝓝 0)) :
    ∫ r, g r ∂(stableRadialMeasure α) = ∫ r in Ioi 0, g' r * r ^ (-α) := by
  have hv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt (fun r : ℝ => -(r ^ (-α))) (α * r ^ (-α - 1)) r := by
    intro r hr
    have := (Real.hasDerivAt_rpow_const (p := -α) (Or.inl (ne_of_gt hr))).neg
    convert this using 1; ring
  have hint : IntegrableOn (g * fun r => α * r ^ (-α - 1)) (Ioi 0) := by
    have h2 := hg
    rw [stableRadialMeasure, integrable_withDensity_iff_integrable_smul' (measurable_radialDensity α)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
    refine (integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioi).1 h2
    have hr : 0 < r := hr
    simp only [Pi.mul_apply, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_comm]
  have hint' : IntegrableOn (g' * fun r => -(r ^ (-α))) (Ioi 0) := by
    refine hg'.neg.congr (Eventually.of_forall fun r => ?_)
    simp
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hd hv hint hint' (a' := 0) (b' := 0)
    (by simpa [Pi.mul_def] using h0.neg) (by simpa [Pi.mul_def] using h1.neg)
  rw [integral_stableRadialMeasure hα]
  simp only [smul_eq_mul]
  calc _ = ∫ r in Ioi 0, g r * (α * r ^ (-α - 1)) := by simp only [mul_comm]
    _ = _ := by
      rw [key, sub_zero, zero_sub, ← integral_neg]
      simp

theorem tendsto_rpow_zero_right {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun r : ℝ => r ^ β) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto
  rw [Real.zero_rpow hβ.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem exp_neg_sub_one_bounds {r : ℝ} (hr : 0 ≤ r) :
    -1 ≤ Real.exp (-r) - 1 ∧ -r ≤ Real.exp (-r) - 1 ∧ Real.exp (-r) - 1 ≤ 0 ∧
      Real.exp (-r) - 1 + r ≤ r ^ 2 := by
  refine ⟨by linarith [Real.exp_pos (-r)], by linarith [Real.add_one_le_exp (-r)],
    by linarith [Real.exp_le_one_iff.2 (neg_nonpos.2 hr)], ?_⟩
  rcases le_total r 1 with h | h
  · have := Real.abs_exp_sub_one_sub_id_le (x := -r) (by rwa [abs_neg, abs_of_nonneg hr])
    rw [neg_sq] at this
    linarith [le_abs_self (Real.exp (-r) - 1 - -r)]
  · have : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hr)
    nlinarith

theorem integral_exp_neg_sub_one (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ r, (Real.exp (-r) - 1) ∂(stableRadialMeasure α) = -Real.Gamma (1 - α) := by
  have hint : IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ (1 - α - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (by linarith)
  rw [integral_stableRadialMeasure_by_parts hα0 (g' := fun r => -Real.exp (-r))]
  · rw [Real.Gamma_eq_integral (by linarith), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [show 1 - α - 1 = -α by ring]; ring
  · intro r _
    have := ((hasDerivAt_neg r).exp).sub_const 1
    convert this using 1; ring
  · refine integrable_stableRadialMeasure (K := 1) (p := 1) (q := 0) hα0 (by fun_prop) hα1 hα0
      (fun r hr _ => ?_) fun r hr => ?_
    · obtain ⟨-, h2, h3, -⟩ := exp_neg_sub_one_bounds hr.le
      rw [Real.norm_eq_abs, abs_of_nonpos h3, Real.rpow_one]; linarith
    · obtain ⟨h1, -, h3, -⟩ := exp_neg_sub_one_bounds (zero_le_one.trans hr)
      rw [Real.norm_eq_abs, abs_of_nonpos h3, Real.rpow_zero]; linarith
  · refine hint.neg.congr (Eventually.of_forall fun r => ?_)
    simp only [Pi.neg_apply]; rw [show 1 - α - 1 = -α by ring]; ring
  · refine squeeze_zero_norm' ?_ (tendsto_rpow_zero_right (show 0 < 1 - α by linarith))
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    obtain ⟨-, h2, h3, -⟩ := exp_neg_sub_one_bounds hr.le
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonpos h3, Real.norm_of_nonneg (by positivity),
      sub_eq_add_neg 1 α, Real.rpow_add hr, Real.rpow_one]
    gcongr; linarith
  · refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop hα0)
    filter_upwards [eventually_gt_atTop 0] with r hr
    obtain ⟨h1, -, h3, -⟩ := exp_neg_sub_one_bounds hr.le
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonpos h3, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (by linarith)

theorem integral_exp_neg_sub_one_add (hα0 : 1 < α) (hα1 : α < 2) :
    ∫ r, (Real.exp (-r) - 1 + r) ∂(stableRadialMeasure α) = -Real.Gamma (1 - α) := by
  have hβ : 0 < α - 1 := by linarith
  have hα : 0 < α := by linarith
  have h1int : Integrable (fun r : ℝ => Real.exp (-r) - 1) (stableRadialMeasure (α - 1)) := by
    refine integrable_stableRadialMeasure (K := 1) (p := 1) (q := 0) hβ (by fun_prop) (by linarith) hβ
      (fun r hr _ => ?_) fun r hr => ?_
    · obtain ⟨-, h2, h3, -⟩ := exp_neg_sub_one_bounds hr.le
      rw [Real.norm_eq_abs, abs_of_nonpos h3, Real.rpow_one]; linarith
    · obtain ⟨h1, -, h3, -⟩ := exp_neg_sub_one_bounds (zero_le_one.trans hr)
      rw [Real.norm_eq_abs, abs_of_nonpos h3, Real.rpow_zero]; linarith
  have hint : IntegrableOn (fun r : ℝ => (1 - Real.exp (-r)) * r ^ (-α)) (Ioi 0) := by
    have h2 := h1int
    rw [stableRadialMeasure, integrable_withDensity_iff_integrable_smul' (measurable_radialDensity _)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h2
    refine (integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioi).1 (h2.const_mul (-(α - 1)⁻¹))
    have hr : 0 < r := hr
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), show -(α - 1) - 1 = -α by ring]
    field_simp; ring
  rw [integral_stableRadialMeasure_by_parts hα (g' := fun r => 1 - Real.exp (-r))]
  · have h2 := integral_exp_neg_sub_one hβ (by linarith)
    rw [integral_stableRadialMeasure hβ] at h2
    have h3 : ∫ r in Ioi (0 : ℝ), (1 - Real.exp (-r)) * r ^ (-α) =
        -(α - 1)⁻¹ * ∫ r in Ioi (0 : ℝ), ((α - 1) * r ^ (-(α - 1) - 1)) • (Real.exp (-r) - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
      simp only [smul_eq_mul]
      rw [show -(α - 1) - 1 = -α by ring]
      field_simp; ring
    have h4 : Real.Gamma (1 - (α - 1)) = (1 - α) * Real.Gamma (1 - α) := by
      rw [show 1 - (α - 1) = (1 - α) + 1 by ring, Real.Gamma_add_one (by linarith)]
    rw [h3, h2, h4]
    field_simp; ring
  · intro r _
    exact ((((hasDerivAt_neg r).exp).sub_const 1).add (hasDerivAt_id r)).congr_deriv (by ring)
  · refine integrable_stableRadialMeasure (K := 1) (p := 2) (q := 1) hα (by fun_prop) hα1 hα0
      (fun r hr _ => ?_) fun r hr => ?_
    · obtain ⟨-, h2, h3, h4⟩ := exp_neg_sub_one_bounds hr.le
      rw [Real.norm_of_nonneg (by linarith), Real.rpow_two]; linarith
    · obtain ⟨h1, h2, h3, -⟩ := exp_neg_sub_one_bounds (zero_le_one.trans hr)
      rw [Real.norm_of_nonneg (by linarith), Real.rpow_one]; linarith
  · exact hint
  · refine squeeze_zero_norm' ?_ (tendsto_rpow_zero_right (show 0 < 2 - α by linarith))
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr : 0 < r := hr
    obtain ⟨-, h2, h3, h4⟩ := exp_neg_sub_one_bounds hr.le
    rw [norm_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity),
      sub_eq_add_neg 2 α, Real.rpow_add hr, Real.rpow_two]
    gcongr
  · refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop hβ)
    filter_upwards [eventually_gt_atTop 0] with r hr
    obtain ⟨h1, h2, h3, -⟩ := exp_neg_sub_one_bounds hr.le
    rw [norm_mul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by positivity),
      show -(α - 1) = 1 + -α by ring, Real.rpow_add hr, Real.rpow_one]
    gcongr; linarith

theorem integral_min_sub_min {x : ℝ} (hx : 1 < x) :
    ∫ r, (min x r - min 1 r) ∂(stableRadialMeasure 1) = Real.log x := by
  have hx0 : 0 < x := one_pos.trans hx
  rw [integral_stableRadialMeasure one_pos]
  have e1 : ∀ r ∈ Ioc (1 : ℝ) x, (1 * r ^ (-1 - 1 : ℝ)) • (min x r - min 1 r) = r⁻¹ - (r ^ 2)⁻¹ := by
    intro r hr
    have hr0 : 0 < r := one_pos.trans hr.1
    rw [min_eq_right hr.2, min_eq_left hr.1.le, show (-1 - 1 : ℝ) = -2 by norm_num,
      Real.rpow_neg hr0.le, Real.rpow_two, smul_eq_mul]
    field_simp
  have e2 : ∀ r ∈ Ioi x, (1 * r ^ (-1 - 1 : ℝ)) • (min x r - min 1 r) =
      (x - 1) * r ^ (-2 : ℝ) := by
    intro r hr
    have hr : x < r := hr
    rw [min_eq_left hr.le, min_eq_left (hx.trans hr).le, show (-1 - 1 : ℝ) = -2 by norm_num,
      smul_eq_mul]
    ring
  have e0 : ∀ r ∈ Ioc (0 : ℝ) 1, (1 * r ^ (-1 - 1 : ℝ)) • (min x r - min 1 r) = 0 := by
    intro r hr
    rw [min_eq_right (hr.2.trans hx.le), min_eq_right hr.2, sub_self, smul_zero]
  have hcont : ContinuousOn (fun r : ℝ => r⁻¹ - (r ^ 2)⁻¹) (uIcc 1 x) := by
    rw [uIcc_of_le hx.le]
    refine ContinuousOn.sub (continuousOn_id.inv₀ fun r hr => ?_)
      ((continuousOn_id.pow 2).inv₀ fun r hr => ?_)
    · exact (one_pos.trans_le hr.1).ne'
    · exact pow_ne_zero 2 (one_pos.trans_le hr.1).ne'
  have i1 : IntegrableOn (fun r : ℝ => (1 * r ^ (-1 - 1 : ℝ)) • (min x r - min 1 r)) (Ioc 1 x) :=
    (integrableOn_congr_fun e1 measurableSet_Ioc).2
      (hcont.intervalIntegrable.1)
  have i2 : IntegrableOn (fun r : ℝ => (1 * r ^ (-1 - 1 : ℝ)) • (min x r - min 1 r)) (Ioi x) :=
    (integrableOn_congr_fun e2 measurableSet_Ioi).2
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul _)
  have i0 : IntegrableOn (fun r : ℝ => (1 * r ^ (-1 - 1 : ℝ)) • (min x r - min 1 r)) (Ioc 0 1) :=
    (integrableOn_congr_fun e0 measurableSet_Ioc).2 integrableOn_zero
  have i12 : IntegrableOn (fun r : ℝ => (1 * r ^ (-1 - 1 : ℝ)) • (min x r - min 1 r)) (Ioi 1) := by
    rw [← Ioc_union_Ioi_eq_Ioi hx.le]; exact i1.union i2
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi i0 i12, ← Ioc_union_Ioi_eq_Ioi hx.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2,
    setIntegral_congr_fun measurableSet_Ioc e0, setIntegral_congr_fun measurableSet_Ioc e1,
    setIntegral_congr_fun measurableSet_Ioi e2, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hx0, ← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => Real.log r + r⁻¹)
      (fun r hr => ?_) hcont.intervalIntegrable]
  · rw [show (-2 + 1 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    simp only [integral_zero, Real.log_one, inv_one]
    field_simp; ring
  · rw [uIcc_of_le hx.le] at hr
    have hr0 : r ≠ 0 := (one_pos.trans_le hr.1).ne'
    have := (Real.hasDerivAt_log hr0).add (hasDerivAt_inv hr0)
    convert this using 1

/-! ### The three integrals -/

theorem isCompensator_zero : IsCompensator (fun _ => 0) 1 0 :=
  ⟨continuous_const, Or.inl ⟨fun _ _ _ => rfl, rfl⟩, fun r _ => by simp, le_rfl⟩

theorem isCompensator_id : IsCompensator (fun r => r) 2 1 :=
  ⟨continuous_id, Or.inr ⟨fun _ _ _ => rfl, rfl⟩, fun r hr => by
    rw [abs_of_nonneg (zero_le_one.trans hr), Real.rpow_one], zero_le_one⟩

theorem isCompensator_min : IsCompensator (fun r => min 1 r) 2 0 :=
  ⟨by fun_prop, Or.inr ⟨fun _ _ hr => min_eq_right hr, rfl⟩, fun r hr => by
    rw [min_eq_left hr, abs_one, Real.rpow_zero], le_rfl⟩

theorem slitPlane_of_re_pos {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane := Or.inl hz

theorem slitPlane_of_re_nonneg {z : ℂ} (hz : 0 ≤ z.re) (h0 : z ≠ 0) : z ∈ Complex.slitPlane := by
  rcases hz.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr fun him => h0 (Complex.ext h.symm him)

theorem analyticOnNhd_cpow (β a : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => β * z ^ a) {z : ℂ | 0 < z.re} := fun _ hz =>
  analyticAt_const.mul (analyticAt_id.cpow analyticAt_const (slitPlane_of_re_pos hz))

theorem integral_compensatedExpKernel_of_pos {c₀ : ℝ → ℝ} (hc₀ : Continuous c₀) (hα : 0 < α)
    (hhom : ∀ x r : ℝ, 0 < x → x * c₀ r = c₀ (x * r)) {x : ℝ} (hx : 0 < x) :
    ∫ r, compensatedExpKernel c₀ x r ∂(stableRadialMeasure α) =
      ((∫ r, (Real.exp (-r) - 1 + c₀ r) ∂(stableRadialMeasure α) : ℝ) : ℂ) * (x : ℂ) ^ (α : ℂ) := by
  have h1 : ∀ r, compensatedExpKernel c₀ x r = ((Real.exp (-(x * r)) - 1 + c₀ (x * r) : ℝ) : ℂ) := fun r => by
    rw [← hhom x r hx, compensatedExpKernel]; push_cast; ring_nf
  simp only [h1]
  rw [integral_complex_ofReal,
    integral_comp_mul_stableRadialMeasure hα hx (g := fun r => Real.exp (-r) - 1 + c₀ r) (by fun_prop),
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow hx.le, mul_comm]

/-- The integral without compensation, for `0 < α < 1`. -/
theorem integral_compensated_zero (hα0 : 0 < α) (hα1 : α < 1) {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ r : ℝ, (Complex.exp (-(z * r)) - 1) ∂(stableRadialMeasure α) =
      -(Real.Gamma (1 - α) : ℂ) * z ^ (α : ℂ) := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.2 hα0.ne')]
  have h1 := isCompensator_zero.integral_eq (α := α) hα0 (by simpa using hα1) (by simpa using hα0)
    (G := fun z => -(Real.Gamma (1 - α) : ℂ) * z ^ (α : ℂ)) (analyticOnNhd_cpow _ _)
    (fun x hx => ?_) hz
    (continuousAt_const.mul (continuousAt_id.cpow continuousAt_const (slitPlane_of_re_nonneg hz h0)))
  · simpa [compensatedExpKernel] using h1
  · rw [integral_compensatedExpKernel_of_pos continuous_const hα0 (by simp) (one_pos.trans hx)]
    simp only [add_zero]
    rw [integral_exp_neg_sub_one hα0 hα1, Complex.ofReal_neg]

/-- The integral with full compensation, for `1 < α < 2`. -/
theorem integral_compensated_id (hα0 : 1 < α) (hα1 : α < 2) {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ r : ℝ, (Complex.exp (-(z * r)) - 1 + z * r) ∂(stableRadialMeasure α) =
      -(Real.Gamma (1 - α) : ℂ) * z ^ (α : ℂ) := by
  have hα : 0 < α := by linarith
  rcases eq_or_ne z 0 with rfl | h0
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.2 hα.ne')]
  have h1 := isCompensator_id.integral_eq (α := α) hα hα1 hα0
    (G := fun z => -(Real.Gamma (1 - α) : ℂ) * z ^ (α : ℂ)) (analyticOnNhd_cpow _ _)
    (fun x hx => ?_) hz
    (continuousAt_const.mul (continuousAt_id.cpow continuousAt_const (slitPlane_of_re_nonneg hz h0)))
  · simpa [compensatedExpKernel] using h1
  · rw [integral_compensatedExpKernel_of_pos (c₀ := fun r => r) continuous_id hα (by simp) (one_pos.trans hx)]
    rw [integral_exp_neg_sub_one_add hα0 hα1, Complex.ofReal_neg]

/-- The constant `∫ (exp(-r) - 1 + min(1, r)) r^(-2) dr`. -/
noncomputable def cauchyConst : ℝ := ∫ r, (Real.exp (-r) - 1 + min 1 r) ∂(stableRadialMeasure 1)

/-- The integral for `α = 1`. -/
theorem integral_compensated_min {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ r : ℝ, (Complex.exp (-(z * r)) - 1 + z * (min 1 r : ℝ)) ∂(stableRadialMeasure 1) =
      z * Complex.log z + cauchyConst * z := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  have hs := slitPlane_of_re_nonneg hz h0
  have h1 := isCompensator_min.integral_eq (α := 1) one_pos one_lt_two one_pos
    (G := fun z => z * Complex.log z + cauchyConst * z)
    (fun w hw => (analyticAt_id.mul (analyticAt_clog (slitPlane_of_re_pos hw))).add
      (analyticAt_const.mul analyticAt_id)) (fun x hx => ?_) hz
    ((continuousAt_id.mul (continuousAt_clog hs)).add (continuousAt_const.mul continuousAt_id))
  · simpa only [compensatedExpKernel] using h1
  · have hx0 : 0 < x := one_pos.trans hx
    have e1 : ∀ r, compensatedExpKernel (fun r => min 1 r) x r =
        ((Real.exp (-(x * r)) - 1 + min x (x * r) : ℝ) : ℂ) := fun r => by
      have : x * min 1 r = min x (x * r) := by rw [mul_min_of_nonneg _ _ hx0.le, mul_one]
      rw [← this, compensatedExpKernel]; push_cast; ring_nf
    have i1 : Integrable (fun r : ℝ => Real.exp (-r) - 1 + min 1 r) (stableRadialMeasure 1) := by
      have := (isCompensator_min.integrable_kernel (α := 1) one_pos one_lt_two one_pos
        (z := 1) (by simp)).re
      refine this.congr (Eventually.of_forall fun r => ?_)
      have e : compensatedExpKernel (fun r => min 1 r) 1 r = ((Real.exp (-r) - 1 + min 1 r : ℝ) : ℂ) := by
        rw [compensatedExpKernel]; push_cast; ring_nf
      simp only [e]; exact Complex.ofReal_re _
    have i2 : Integrable (fun r : ℝ => min x r - min 1 r) (stableRadialMeasure 1) := by
      refine integrable_stableRadialMeasure (K := x) (p := 2) (q := 0) one_pos (by fun_prop) one_lt_two
        one_pos (fun r hr hr1 => ?_) fun r hr => ?_
      · rw [min_eq_right hr1, min_eq_right (hr1.trans hx.le), sub_self, norm_zero]; positivity
      · rw [min_eq_left hr, Real.rpow_zero, mul_one, Real.norm_of_nonneg]
        · linarith [min_le_left x r]
        · linarith [le_min hx.le hr]
    simp only [e1]
    rw [integral_complex_ofReal, integral_comp_mul_stableRadialMeasure one_pos hx0
      (g := fun r => Real.exp (-r) - 1 + min x r) (by fun_prop), Real.rpow_one]
    have e2 : ∫ r, (Real.exp (-r) - 1 + min x r) ∂(stableRadialMeasure 1) = cauchyConst + Real.log x := by
      rw [← integral_min_sub_min hx, cauchyConst, ← integral_add i1 i2]
      congr 1; funext r; ring
    rw [e2, smul_eq_mul]
    push_cast [Complex.ofReal_log hx0.le]
    ring

end InfinitelyDivisible
