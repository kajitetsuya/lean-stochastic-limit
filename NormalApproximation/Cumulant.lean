/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.FormalExp
import NormalApproximation.BerryEsseen

/-!
# Cumulants

The cumulants of a law on the line are defined from its moments through the formal logarithm of the
moment series, so that they need as many moments as their order and no exponential moment.
`charFun_sub_exp_cumulant_isLittleO` says that the characteristic function agrees with the
exponential of the cumulant polynomial up to an error of smaller order than the last cumulant used.
-/

open MeasureTheory Finset PowerSeries Filter Asymptotics
open scoped Topology Nat

namespace NormalApproximation

variable {μ : Measure ℝ}

/-- The formal power series `∑ (∫ x ^ n ∂μ) X ^ n / n!`. -/
noncomputable def momentSeries (μ : Measure ℝ) : ℝ⟦X⟧ := PowerSeries.mk fun n => (∫ x, x ^ n ∂μ) / n !

/-- The formal logarithm of the moment series. -/
noncomputable def cumulantSeries (μ : Measure ℝ) : ℝ⟦X⟧ := logOf (momentSeries μ)

/-- The cumulant of order `n` of a law on the line, as a polynomial of the moments up to order `n`. -/
noncomputable def cumulant (μ : Measure ℝ) (n : ℕ) : ℝ := n ! * coeff n (cumulantSeries μ)

theorem coeff_cumulantSeries (μ : Measure ℝ) (n : ℕ) :
    coeff n (cumulantSeries μ) = cumulant μ n / n ! := by
  rw [cumulant, mul_div_cancel_left₀]
  exact_mod_cast n.factorial_ne_zero

theorem coeff_momentSeries (μ : Measure ℝ) (n : ℕ) :
    coeff n (momentSeries μ) = (∫ x, x ^ n ∂μ) / n ! := coeff_mk _ _

section Probability

variable [IsProbabilityMeasure μ]

theorem constantCoeff_momentSeries : constantCoeff (momentSeries μ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_momentSeries]; simp

theorem constantCoeff_cumulantSeries : constantCoeff (cumulantSeries μ) = 0 :=
  constantCoeff_logOf constantCoeff_momentSeries

theorem exp_subst_cumulantSeries : (exp ℝ).subst (cumulantSeries μ) = momentSeries μ :=
  exp_subst_logOf constantCoeff_momentSeries

/-- The recursion between moments and cumulants. -/
theorem moment_succ_eq (n : ℕ) :
    ∫ x, x ^ (n + 1) ∂μ =
      ∑ i ∈ range (n + 1), n.choose i * cumulant μ (i + 1) * ∫ x, x ^ (n - i) ∂μ := by
  have h := coeff_succ_exp_subst (constantCoeff_cumulantSeries (μ := μ)) n
  rw [exp_subst_cumulantSeries] at h
  simp only [coeff_momentSeries, coeff_cumulantSeries] at h
  have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ∫ x, x ^ (n + 1) ∂μ = n ! * ((n + 1) * ((∫ x, x ^ (n + 1) ∂μ) / (n + 1)!)) := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [h1, h, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := by simp at hi; omega
  rw [Nat.cast_choose ℝ hi', Nat.factorial_succ]
  have h2 : (i ! : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h3 : ((n - i)! : ℝ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h4 : (i : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

theorem cumulant_zero : cumulant μ 0 = 0 := by
  rw [cumulant, coeff_zero_eq_constantCoeff_apply, constantCoeff_cumulantSeries, mul_zero]

theorem cumulant_one : cumulant μ 1 = ∫ x, x ∂μ := by
  have h := moment_succ_eq (μ := μ) 0
  simpa using h.symm

theorem cumulant_two (h0 : ∫ x, x ∂μ = 0) : cumulant μ 2 = ∫ x, x ^ 2 ∂μ := by
  have h := moment_succ_eq (μ := μ) 1
  simp [sum_range_succ, cumulant_one, h0] at h
  exact h.symm

/-- The third cumulant of a centered law is its third moment. -/
theorem cumulant_three (h0 : ∫ x, x ∂μ = 0) : cumulant μ 3 = ∫ x, x ^ 3 ∂μ := by
  have h := moment_succ_eq (μ := μ) 2
  simp [sum_range_succ, cumulant_one, h0] at h
  exact h.symm

/-- The fourth cumulant of a centered law is its excess fourth moment. -/
theorem cumulant_four (h0 : ∫ x, x ∂μ = 0) :
    cumulant μ 4 = ∫ x, x ^ 4 ∂μ - 3 * (∫ x, x ^ 2 ∂μ) ^ 2 := by
  have h := moment_succ_eq (μ := μ) 3
  simp [sum_range_succ, cumulant_one, h0, cumulant_two h0] at h
  linarith

/-- The cumulant polynomial `∑ κ_v (i u) ^ v / v!` up to the order `k`. -/
noncomputable def cumulantPoly (μ : Measure ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  ∑ v ∈ range (k + 1), ((cumulant μ v / v ! : ℝ) : ℂ) * (u * Complex.I) ^ v

/-- The characteristic function of a law with a finite moment of order `k` is the exponential of the
cumulant polynomial of order `k` up to an error `o(u ^ k)`. -/
theorem charFun_sub_exp_cumulant_isLittleO {k : ℕ} (hk : MemLp id k μ) :
    (fun u : ℝ => charFun μ u - Complex.exp (cumulantPoly μ k u)) =o[𝓝 0] fun u => u ^ k := by
  have h1 : (fun u : ℝ => charFun μ u - ∑ j ∈ range (k + 1),
      (((∫ x, x ^ j ∂μ) / j ! : ℝ) : ℂ) * (u * Complex.I) ^ j) =o[𝓝 0] fun u => u ^ k := by
    have h := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun hk)
    simp only [sub_zero, taylorWithinEval_charFun_zero hk] at h
    refine h.congr_left fun u => ?_
    congr 1
    refine sum_congr rfl fun j _ => ?_
    push_cast
    rw [div_eq_mul_inv]; ring
  set B : ℂ⟦X⟧ := (cumulantSeries μ).map Complex.ofRealHom
  have hBc : ∀ v, coeff v B = ((cumulant μ v / v ! : ℝ) : ℂ) := fun v => by
    rw [coeff_map, coeff_cumulantSeries]; rfl
  have hB : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hBc, cumulant_zero]; simp
  have hBe : ∀ j, coeff j ((exp ℂ).subst B) = (((∫ x, x ^ j ∂μ) / j ! : ℝ) : ℂ) := fun j => by
    rw [← map_coeff_exp_subst Complex.ofRealHom constantCoeff_cumulantSeries,
      exp_subst_cumulantSeries, coeff_momentSeries]; rfl
  set M := ∑ v ∈ range (k + 1), ‖coeff v B‖
  have h2 : (fun u : ℝ => Complex.exp (cumulantPoly μ k u) - ∑ j ∈ range (k + 1),
      (((∫ x, x ^ j ∂μ) / j ! : ℝ) : ℂ) * (u * Complex.I) ^ j) =O[𝓝 0] fun u => u ^ (k + 1) := by
    have hcont : Continuous (cumulantPoly μ k) := by unfold cumulantPoly; fun_prop
    have hb : ∀ᶠ u in 𝓝 (0 : ℝ), ‖cumulantPoly μ k u‖ < ‖cumulantPoly μ k 0‖ + 1 :=
      hcont.norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    refine IsBigO.of_bound ((k + 2) * (M * (1 + M) ^ k) * Real.exp (‖cumulantPoly μ k 0‖ + 1)) ?_
    filter_upwards [hb, Metric.ball_mem_nhds (0 : ℝ) one_pos] with u hu hu1
    have hu1' : |u| ≤ 1 := by
      have : |u| < 1 := by simpa using hu1
      exact this.le
    have h := norm_exp_sub_sum_coeff_le hB k (s := u * Complex.I) (by simpa using hu1') le_rfl
    have hP : ∑ v ∈ range (k + 1), coeff v B * (u * Complex.I) ^ v = cumulantPoly μ k u :=
      sum_congr rfl fun v _ => by rw [hBc]
    rw [hP, sum_congr rfl fun j _ => by rw [hBe]] at h
    refine h.trans ?_
    have hn : ‖(u * Complex.I : ℂ)‖ = |u| := by simp
    have hM : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
    rw [hn, norm_pow, Real.norm_eq_abs]
    have := Real.exp_le_exp.2 hu.le
    calc _ ≤ (k + 2) * |u| ^ (k + 1) * (M * (1 + M) ^ k) * Real.exp (‖cumulantPoly μ k 0‖ + 1) := by
          gcongr
      _ = _ := by ring
  have h3 : (fun u : ℝ => u ^ (k + 1)) =o[𝓝 0] fun u : ℝ => u ^ k :=
    isLittleO_pow_pow k.lt_succ_self
  refine (h1.sub (h2.trans_isLittleO h3)).congr_left fun u => by ring

/-- For a standardized law the cumulant polynomial starts with `-u² / 2`. -/
theorem cumulantPoly_eq (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) (J : ℕ) (u : ℝ) :
    cumulantPoly μ (J + 2) u = -(u ^ 2 / 2 : ℝ) + ∑ v ∈ range J,
      ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) * (u * Complex.I) ^ (v + 3) := by
  have h2 : (u * Complex.I) ^ 2 = -(u : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [cumulantPoly, show J + 2 + 1 = J + 1 + 1 + 1 by ring, sum_range_succ', sum_range_succ',
    sum_range_succ']
  simp only [zero_add, add_assoc, Nat.reduceAdd, cumulant_zero, cumulant_one, h0, cumulant_two h0,
    h1, h2, zero_div, Complex.ofReal_zero, zero_mul, add_zero]
  push_cast
  simp [Nat.factorial]
  ring

end Probability

end NormalApproximation
