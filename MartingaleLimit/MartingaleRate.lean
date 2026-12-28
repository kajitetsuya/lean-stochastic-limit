/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.RateMoments

/-!
# Rates of convergence in the martingale central limit theorem

This file proves the bound of Heyde and Brown (1970) (the uniform form of Hall
and Heyde (1980), Theorem 3.9): for martingale
differences `X j`, `j < K`, with `2 < p ≤ 4` moments, the Kolmogorov distance between the law of `∑ X j`
and the standard normal law is at most
`C_p (∑ E|X j| ^ p + E|∑ E[X j ^ 2 | ℱ j] - 1| ^ (p / 2)) ^ (1 / (p + 1))`.

The original proof embeds the martingale in a Brownian motion. The proof here is Lindeberg's replacement
argument along a stopped random clock:

* The function `Φ ((c - s) / √r)` solves the backward heat equation. It is evaluated at the partial sums
  `s` and the remaining time `r` of the clock with the steps `(X j ^ 2 + 2 v j) / 3`, stopped when it
  exceeds one. With these steps, every term of the expansion up to the third order has mean zero.
* The remaining time is at least of order `a ^ 2` while the clock runs, and the expansion holds for steps
  of every size, so the total error is of order `a ^ (-p) ∑ E|X j| ^ p`.
* At the end, the remaining time is of order `a ^ 2`, unless the clock is far from one. So the function is
  close to the indicator of `S ≤ t`, except where `S` is within a few multiples of `a` of `t`. The
  probability of that is bounded by a small multiple of the Kolmogorov distance itself.

## Main results

* `abs_measureReal_sum_le_sub_normalCDF_le`: the bound, with the constant `martingaleRateConst p`.
* `abs_measureReal_sum_le_sub_normalCDF_le_of_sum_sq`: the bound with the sum of squares in place of the
  sum of the conditional variances.
* `abs_measureReal_sum_le_mul_sub_normalCDF_le`: the bound for `∑ X j / σ`.

Haeusler (1988) has the same bound for every `p > 2`. The present argument stops at `p = 4`.
Theorem 3.9 of Hall and Heyde is nonuniform: it has a factor that decays in the argument of the
distribution function. That form is not proved here.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {p : ℝ}

/-- The clock with the steps `mixedStep`. -/
noncomputable def mixedClock (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, mixedStep X ℱ μ j ω

/-- One while the clock is at most one, and zero afterwards. -/
noncomputable def clockLeOneIndicator (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (k : ℕ) (ω : Ω) : ℝ :=
  if mixedClock X ℱ μ k ω ≤ 1 then 1 else 0

/-- The partial sums stopped when the clock exceeds one. -/
noncomputable def stoppedSum (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, clockLeOneIndicator X ℱ μ j ω * X j ω

/-- The clock stopped when it exceeds one. -/
noncomputable def stoppedClock (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, clockLeOneIndicator X ℱ μ j ω * mixedStep X ℱ μ j ω

/-- The probability that the stopped sum plus an independent normal variable with the remaining variance
`R - stoppedClock` is at most `c`, given the past. -/
noncomputable def smoothedCDF (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (c R : ℝ) (k : ℕ)
    (ω : Ω) : ℝ :=
  normalCDF ((c - stoppedSum X ℱ μ k ω) / √(R - stoppedClock X ℱ μ k ω))

theorem clockLeOneIndicator_eq_zero_or_one (k : ℕ) (ω : Ω) : clockLeOneIndicator X ℱ μ k ω = 0 ∨ clockLeOneIndicator X ℱ μ k ω = 1 := by
  unfold clockLeOneIndicator; split_ifs <;> simp

theorem stoppedClock_eq_of_clockLeOneIndicator {k : ℕ} {ω : Ω} (h : clockLeOneIndicator X ℱ μ k ω = 1) :
    stoppedClock X ℱ μ k ω ≤ 1 := by
  have h1 : mixedClock X ℱ μ k ω ≤ 1 := by
    by_contra h2; simp [clockLeOneIndicator, h2] at h
  have h2 := sum_clockLeOneIndicator_steps_eq (fun j => mixedStep_nonneg (X := X) (ℱ := ℱ) (μ := μ) j ω)
    (fun j => mixedStep X ℱ μ j ω) h1
  refine le_trans (le_of_eq ?_) h1
  simp only [stoppedClock, clockLeOneIndicator, ite_mul, one_mul, zero_mul]
  exact h2

section Measurability

theorem measurable_mixedClock (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (k : ℕ) :
    Measurable[ℱ k] (mixedClock X ℱ μ k) :=
  Finset.measurable_fun_sum _ fun j hj => ((stronglyMeasurable_mixedStep hXm j).mono
    (ℱ.mono (show j + 1 ≤ k from Finset.mem_range.1 hj))).measurable

theorem measurable_clockLeOneIndicator (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (k : ℕ) :
    Measurable[ℱ k] (clockLeOneIndicator X ℱ μ k) :=
  Measurable.ite (measurableSet_le (measurable_mixedClock hXm k) measurable_const) measurable_const
    measurable_const

theorem measurable_stoppedSum (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (k : ℕ) :
    Measurable[ℱ k] (stoppedSum X ℱ μ k) :=
  Finset.measurable_fun_sum _ fun j hj =>
    ((measurable_clockLeOneIndicator hXm j).mono (ℱ.mono (Finset.mem_range.1 hj).le) le_rfl).mul
      ((hXm j).measurable.mono (ℱ.mono (show j + 1 ≤ k from Finset.mem_range.1 hj)) le_rfl)

theorem measurable_stoppedClock (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (k : ℕ) :
    Measurable[ℱ k] (stoppedClock X ℱ μ k) :=
  Finset.measurable_fun_sum _ fun j hj =>
    ((measurable_clockLeOneIndicator hXm j).mono (ℱ.mono (Finset.mem_range.1 hj).le) le_rfl).mul
      ((stronglyMeasurable_mixedStep hXm j).measurable.mono
        (ℱ.mono (show j + 1 ≤ k from Finset.mem_range.1 hj)) le_rfl)

theorem measurable_smoothedCDF (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (c R : ℝ) (k : ℕ) :
    Measurable[ℱ k] (smoothedCDF X ℱ μ c R k) :=
  normalCDF_mono.measurable.comp (((measurable_stoppedSum hXm k).const_sub c).div
    ((measurable_stoppedClock hXm k).const_sub R).sqrt)

theorem integrable_smoothedCDF [IsProbabilityMeasure μ] (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (c R : ℝ) (k : ℕ) : Integrable (smoothedCDF X ℱ μ c R k) μ :=
  Integrable.of_bound ((measurable_smoothedCDF hXm c R k).mono (ℱ.le k) le_rfl).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [smoothedCDF, Real.norm_of_nonneg (normalCDF_nonneg _)]; exact normalCDF_le_one _)

end Measurability

/-- A function with conditional mean zero is orthogonal to measurable functions. -/
theorem integral_mul_eq_zero_of_condExp [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {G Y : Ω → ℝ} (hG : Measurable[m] G) (hGY : Integrable (fun ω => G ω * Y ω) μ) (hY : Integrable Y μ)
    (h0 : μ[Y | m] =ᵐ[μ] 0) : ∫ ω, G ω * Y ω ∂μ = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := m) hG.stronglyMeasurable hGY hY
  change ∫ ω, (G * Y) ω ∂μ = 0
  rw [← integral_condExp hm, integral_congr_ae (h1.trans (h0.mono fun ω hω => by
    rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero] : _ =ᵐ[μ] fun _ => (0 : ℝ)))]
  simp

/-- The property of the constants in `exists_normalCDF_expansion`. -/
def IsNormalCDFExpansion (p ϑ C : ℝ) : Prop :=
  0 ≤ C ∧ (ϑ ≠ 0 → 3 ≤ p) ∧ ∀ z y η : ℝ, 0 ≤ η →
    |normalCDF ((z - y) / √(1 - η)) - normalCDF z + y * normalPDF z +
      (y ^ 2 - η) / 2 * (z * normalPDF z) +
        ϑ * ((y ^ 3 / 6 - η * y / 2) * ((z ^ 2 - 1) * normalPDF z))| ≤
      C * (|y| ^ p + η ^ (p / 2))

/-- **One step of the Lindeberg argument.** -/
theorem abs_integral_smoothedCDF_succ_sub_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {ϑ C : ℝ}
    (hE : IsNormalCDFExpansion p ϑ C) (c : ℝ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    |∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω ∂μ -
      ∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω ∂μ| ≤
      3 * C / a ^ p * ∫ ω, |X k ω| ^ p ∂μ := by
  obtain ⟨hC, hϑ, hexp⟩ := hE
  have hp0 : 0 < p := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1p' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set I := clockLeOneIndicator X ℱ μ k with hI
  set v := condVarPos X ℱ μ k with hv
  set τ := mixedStep X ℱ μ k with hτ
  set r : Ω → ℝ := fun ω => 1 + 2 * a ^ 2 - stoppedClock X ℱ μ k ω with hr
  set z : Ω → ℝ := fun ω => (c - stoppedSum X ℱ μ k ω) / √(r ω) with hz
  have hIm : Measurable[ℱ k] I := measurable_clockLeOneIndicator hXm k
  have hvm : Measurable[ℱ k] v := (stronglyMeasurable_condVarPos k).measurable
  have hrm : Measurable[ℱ k] r := (measurable_stoppedClock hXm k).const_sub _
  have hzm : Measurable[ℱ k] z := ((measurable_stoppedSum hXm k).const_sub c).div hrm.sqrt
  have hφm : Measurable normalPDF := continuous_normalPDF.measurable
  have hφz : Measurable[ℱ k] fun ω => normalPDF (z ω) := hφm.comp hzm
  have hr1 : ∀ ω, I ω = 1 → 2 * a ^ 2 ≤ r ω := fun ω h => by
    have := stoppedClock_eq_of_clockLeOneIndicator h
    simp only [hr]; linarith
  have hsq : ∀ ω, I ω = 1 → a ≤ √(r ω) := fun ω h =>
    Real.le_sqrt_of_sq_le (by nlinarith [hr1 ω h, sq_nonneg a])
  -- the predictable coefficients
  set A : Ω → ℝ := fun ω => I ω * normalPDF (z ω) / √(r ω) with hA
  set B : Ω → ℝ := fun ω => I ω * (z ω * normalPDF (z ω)) / (3 * r ω) with hB
  set D : Ω → ℝ := fun ω => -(I ω * v ω * ((z ω ^ 2 - 1) * normalPDF (z ω)) / (3 * (r ω * √(r ω))))
    with hD
  have hAm : Measurable[ℱ k] A := (hIm.mul hφz).div hrm.sqrt
  have hBm : Measurable[ℱ k] B := (hIm.mul (hzm.mul hφz)).div (hrm.const_mul 3)
  have hDm : Measurable[ℱ k] D :=
    (((hIm.mul hvm).mul (((hzm.pow_const 2).sub_const 1).mul hφz)).div
      ((hrm.mul hrm.sqrt).const_mul 3)).neg
  have hAb : ∀ ω, |A ω| ≤ 1 / a := fun ω => by
    rcases clockLeOneIndicator_eq_zero_or_one (X := X) (ℱ := ℱ) (μ := μ) k ω with h | h
    · simp only [hA, hI, h]; simp [ha.le]
    · have h1 := hsq ω h
      have h2 : I ω = 1 := h
      simp only [hA, h2, one_mul]
      rw [abs_div, abs_of_nonneg (normalPDF_nonneg _), abs_of_pos (ha.trans_le h1)]
      exact div_le_div₀ zero_le_one (normalPDF_le_one _) ha h1
  have hBb : ∀ ω, |B ω| ≤ 1 / a ^ 2 := fun ω => by
    rcases clockLeOneIndicator_eq_zero_or_one (X := X) (ℱ := ℱ) (μ := μ) k ω with h | h
    · simp only [hB, hI, h]; simp; positivity
    · have h1 := hr1 ω h
      have h2 : I ω = 1 := h
      have h3 : 0 < a ^ 2 := by positivity
      simp only [hB, h2, one_mul]
      rw [abs_div, abs_of_pos (by linarith : 0 < 3 * r ω), div_le_div_iff₀ (by linarith) h3]
      nlinarith [abs_mul_normalPDF_le (z ω)]
  have hDb : ∀ ω, |D ω| ≤ v ω / a ^ 3 := fun ω => by
    have hv0 : 0 ≤ v ω := condVarPos_nonneg k ω
    rcases clockLeOneIndicator_eq_zero_or_one (X := X) (ℱ := ℱ) (μ := μ) k ω with h | h
    · simp only [hD, hI, h]; simp; positivity
    · have h1 := hr1 ω h
      have h2 : I ω = 1 := h
      have h3 := hsq ω h
      have h4 : a ^ 3 ≤ r ω * √(r ω) := by
        calc a ^ 3 = a ^ 2 * a := by ring
          _ ≤ r ω * √(r ω) := mul_le_mul (by nlinarith [sq_nonneg a]) h3 ha.le
              (by nlinarith [sq_nonneg a])
      have h5 : 0 < a ^ 3 := by positivity
      simp only [hD, h2, one_mul]
      rw [abs_neg, abs_div, abs_mul, abs_of_nonneg hv0,
        abs_of_pos (by linarith : 0 < 3 * (r ω * √(r ω))), div_le_div_iff₀ (by linarith) h5]
      calc _ ≤ v ω * 2 * a ^ 3 := by gcongr; exact abs_sq_mul_normalPDF_le _
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h4 hv0, mul_nonneg hv0 h5.le]
  -- the linear terms have mean zero
  have hXi : Integrable (X k) μ := (hX k).integrable h1p'
  have hsqi : Integrable (fun ω => X k ω ^ 2) μ := (memLp_sq_half hp0 (hX k)).integrable h1p
  have hvi : Integrable v μ := (memLp_condVarPos hp.le hX k).integrable h1p
  have hYi : Integrable (fun ω => X k ω ^ 2 - v ω) μ := hsqi.sub hvi
  have hY0 : μ[fun ω => X k ω ^ 2 - v ω | ℱ k] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub hsqi hvi (ℱ k), condVarPos_ae_eq (X := X) (ℱ := ℱ) (μ := μ) k]
      with ω h5 h6
    refine h5.trans ?_
    rw [Pi.sub_apply, condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_condVarPos k) hvi, h6,
      sub_self, Pi.zero_apply]
  have hAX : Integrable (fun ω => A ω * X k ω) μ :=
    hXi.bdd_mul (hAm.mono (ℱ.le k) le_rfl).aestronglyMeasurable (ae_of_all _ hAb)
  have hBY : Integrable (fun ω => B ω * (X k ω ^ 2 - v ω)) μ :=
    hYi.bdd_mul (hBm.mono (ℱ.le k) le_rfl).aestronglyMeasurable (ae_of_all _ hBb)
  have e1 := integral_mul_eq_zero_of_condExp (ℱ.le k) hAm hAX hXi (hmd k)
  have e2 := integral_mul_eq_zero_of_condExp (ℱ.le k) hBm hBY hYi hY0
  have hDX : Integrable (fun ω => ϑ * (D ω * X k ω)) μ ∧ ∫ ω, ϑ * (D ω * X k ω) ∂μ = 0 := by
    rcases eq_or_ne ϑ 0 with h | h
    · simp [h]
    have h3 := hϑ h
    have hi : Integrable (fun ω => D ω * X k ω) μ := by
      refine (((integrable_const (1 : ℝ)).add ((integrable_rpow_of_memLp hp0 (hX k)).add
        (integrable_condVarPos_rpow (ℱ := ℱ) hp.le hX k))).const_mul (1 / a ^ 3)).mono'
          ((hDm.mono (ℱ.le k) le_rfl).aestronglyMeasurable.mul (hX k).aestronglyMeasurable)
          (ae_of_all _ fun ω => ?_)
      have hv0 : 0 ≤ v ω := condVarPos_nonneg k ω
      set M := max (√(v ω)) |X k ω| with hM
      have hM0 : 0 ≤ M := (abs_nonneg _).trans (le_max_right _ _)
      have h4 : v ω * |X k ω| ≤ M ^ 3 := by
        have h5 : v ω ≤ M ^ 2 := by
          rw [← Real.sq_sqrt hv0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
        calc _ ≤ M ^ 2 * M := mul_le_mul h5 (le_max_right _ _) (abs_nonneg _) (by positivity)
          _ = _ := by ring
      have h6 : M ^ 3 ≤ 1 + M ^ p := by
        rcases le_total M 1 with h7 | h7
        · have := pow_le_one₀ hM0 h7 (n := 3)
          linarith [Real.rpow_nonneg hM0 p]
        · have : M ^ 3 ≤ M ^ p := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le h7 (by exact_mod_cast h3)
          linarith
      have h8 : M ^ p ≤ |X k ω| ^ p + v ω ^ (p / 2) := by
        have h9 : v ω ^ (p / 2) = √(v ω) ^ p := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv0]; congr 1; ring
        rw [h9]
        rcases max_cases (√(v ω)) |X k ω| with h | h <;> rw [hM, h.1]
        · linarith [Real.rpow_nonneg (abs_nonneg (X k ω)) p]
        · linarith [Real.rpow_nonneg (Real.sqrt_nonneg (v ω)) p]
      change ‖D ω * X k ω‖ ≤ 1 / a ^ 3 * (1 + (|X k ω| ^ p + v ω ^ (p / 2)))
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ v ω / a ^ 3 * |X k ω| := by gcongr; exact hDb ω
        _ = 1 / a ^ 3 * (v ω * |X k ω|) := by ring
        _ ≤ _ := by gcongr; linarith
    refine ⟨hi.const_mul _, ?_⟩
    rw [integral_const_mul, integral_mul_eq_zero_of_condExp (ℱ.le k) hDm hi hXi (hmd k), mul_zero]
  -- the pointwise expansion
  have hpt : ∀ ω, |smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω - smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω +
      A ω * X k ω + B ω * (X k ω ^ 2 - v ω) + ϑ * (D ω * X k ω)| ≤
      C / a ^ p * (|X k ω| ^ p + τ ω ^ (p / 2)) := fun ω => by
    have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
    have hτ0 : 0 ≤ τ ω := mixedStep_nonneg k ω
    have hR : 0 ≤ C / a ^ p * (|X k ω| ^ p + τ ω ^ (p / 2)) := by
      have := Real.rpow_nonneg (abs_nonneg (X k ω)) p
      have := Real.rpow_nonneg hτ0 (p / 2)
      positivity
    have hS1 : stoppedSum X ℱ μ (k + 1) ω = stoppedSum X ℱ μ k ω + I ω * X k ω :=
      Finset.sum_range_succ _ _
    have hT1 : stoppedClock X ℱ μ (k + 1) ω = stoppedClock X ℱ μ k ω + I ω * τ ω :=
      Finset.sum_range_succ _ _
    rcases clockLeOneIndicator_eq_zero_or_one (X := X) (ℱ := ℱ) (μ := μ) k ω with h | h
    · have h2 : I ω = 0 := h
      rw [smoothedCDF, smoothedCDF, hS1, hT1]
      simp only [hA, hB, hD, h2]
      simpa using hR
    · have h2 : I ω = 1 := h
      have h3 := hr1 ω h
      have h4 := hsq ω h
      have hr0 : 0 < r ω := by nlinarith [sq_pos_of_pos ha]
      have hq0 : 0 < √(r ω) := ha.trans_le h4
      have hqq : √(r ω) ^ 2 = r ω := Real.sq_sqrt hr0.le
      have h5 := hexp (z ω) (X k ω / √(r ω)) (τ ω / r ω) (div_nonneg hτ0 hr0.le)
      have e3 : (z ω - X k ω / √(r ω)) / √(1 - τ ω / r ω) =
          (c - stoppedSum X ℱ μ (k + 1) ω) / √(1 + 2 * a ^ 2 - stoppedClock X ℱ μ (k + 1) ω) := by
        have e4 : 1 - τ ω / r ω = (1 + 2 * a ^ 2 - stoppedClock X ℱ μ (k + 1) ω) / r ω := by
          rw [hT1, h2, one_mul, one_sub_div hr0.ne']
          simp only [hr]; ring
        rw [e4, Real.sqrt_div' _ hr0.le, hz, ← sub_div, div_div_div_cancel_right₀ hq0.ne', hS1, h2,
          one_mul, sub_sub]
      rw [e3] at h5
      have hvτ : τ ω = (X k ω ^ 2 + 2 * v ω) / 3 := rfl
      have e5 : (X k ω / √(r ω)) * normalPDF (z ω) = A ω * X k ω := by
        simp only [hA, h2]; ring
      have e6 : ((X k ω / √(r ω)) ^ 2 - τ ω / r ω) / 2 * (z ω * normalPDF (z ω)) =
          B ω * (X k ω ^ 2 - v ω) := by
        simp only [hB, h2, div_pow, hqq, hvτ]; field_simp; ring
      have e7 : ((X k ω / √(r ω)) ^ 3 / 6 - τ ω / r ω * (X k ω / √(r ω)) / 2) *
          ((z ω ^ 2 - 1) * normalPDF (z ω)) = D ω * X k ω := by
        have e8 : √(r ω) ^ 3 = r ω * √(r ω) := by rw [pow_succ, hqq]
        simp only [hD, h2, div_pow, e8, hvτ]; field_simp; ring
      rw [e5, e6, e7] at h5
      refine h5.trans ?_
      have e9 : |X k ω / √(r ω)| ^ p ≤ |X k ω| ^ p / a ^ p := by
        rw [abs_div, abs_of_pos hq0, Real.div_rpow (abs_nonneg _) hq0.le]
        gcongr
      have e10 : (τ ω / r ω) ^ (p / 2) ≤ τ ω ^ (p / 2) / a ^ p := by
        have e11 : a ^ p = (a ^ 2) ^ (p / 2) := by rw [sq_rpow_half, abs_of_pos ha]
        rw [Real.div_rpow hτ0 hr0.le, e11]
        gcongr
        nlinarith [sq_nonneg a]
      calc _ ≤ C * (|X k ω| ^ p / a ^ p + τ ω ^ (p / 2) / a ^ p) := by gcongr
        _ = _ := by ring
  -- integration
  have hU1 := integrable_smoothedCDF hXm c (1 + 2 * a ^ 2) (k + 1) (μ := μ)
  have hU0 := integrable_smoothedCDF hXm c (1 + 2 * a ^ 2) k (μ := μ)
  have i1 := integrable_rpow_of_memLp hp0 (hX k)
  have i2 := integrable_mixedStep_rpow (ℱ := ℱ) hp.le hX k
  have j1 : Integrable (fun ω => smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω -
    smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω) μ := hU1.sub hU0
  have j2 : Integrable (fun ω => smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω -
    smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω + A ω * X k ω) μ := j1.add hAX
  have j3 : Integrable (fun ω => smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω -
    smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω + A ω * X k ω + B ω * (X k ω ^ 2 - v ω)) μ := j2.add hBY
  have e : ∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω ∂μ -
      ∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω ∂μ =
      ∫ ω, (smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω - smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω +
        A ω * X k ω + B ω * (X k ω ^ 2 - v ω) + ϑ * (D ω * X k ω)) ∂μ := by
    rw [integral_add j3 hDX.1, integral_add j2 hBY, integral_add j1 hAX, integral_sub hU1 hU0, e1, e2,
      hDX.2]
    ring
  rw [e]
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  calc _ ≤ ∫ ω, C / a ^ p * (|X k ω| ^ p + τ ω ^ (p / 2)) ∂μ :=
        abs_integral_le_integral_abs.trans (integral_mono (j3.add hDX.1).abs
          ((i1.add i2).const_mul _) hpt)
    _ = C / a ^ p * (∫ ω, |X k ω| ^ p ∂μ + ∫ ω, τ ω ^ (p / 2) ∂μ) := by
        rw [integral_const_mul, integral_add i1 i2]
    _ ≤ C / a ^ p * (3 * ∫ ω, |X k ω| ^ p ∂μ) := by
        gcongr
        linarith [integral_mixedStep_rpow_le (ℱ := ℱ) hp.le hX k]
    _ = _ := by ring

/-- The smoothed distribution function is close to the normal one. -/
theorem abs_integral_smoothedCDF_sub_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {ϑ C : ℝ}
    (hE : IsNormalCDFExpansion p ϑ C) (c : ℝ) {a : ℝ} (ha : 0 < a) (K : ℕ) :
    |∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) K ω ∂μ - normalCDF (c / √(1 + 2 * a ^ 2))| ≤
      3 * C / a ^ p * ∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ := by
  induction K with
  | zero => simp [smoothedCDF, stoppedSum, stoppedClock]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 := abs_integral_smoothedCDF_succ_sub_le hXm hp hX hmd hE c ha k
    have h2 := abs_add_le (∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω ∂μ -
      normalCDF (c / √(1 + 2 * a ^ 2))) (∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) (k + 1) ω ∂μ -
      ∫ ω, smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) k ω ∂μ)
    rw [show ∀ x y z : ℝ, x - y + (z - x) = z - y from fun x y z => by ring] at h2
    linarith

private theorem abs_add_rpow_le_four {x y q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2) :
    |x + y| ^ q ≤ 4 * (|x| ^ q + |y| ^ q) := by
  have h1 : |x + y| ≤ 2 * max |x| |y| := by
    have := abs_add_le x y
    linarith [le_max_left |x| |y|, le_max_right |x| |y|]
  have h2 : (max |x| |y|) ^ q ≤ |x| ^ q + |y| ^ q := by
    have hx := Real.rpow_nonneg (abs_nonneg x) q
    have hy := Real.rpow_nonneg (abs_nonneg y) q
    rcases max_cases |x| |y| with h | h <;> rw [h.1] <;> linarith
  have h3 : (2 : ℝ) ^ q ≤ 4 := by
    calc (2 : ℝ) ^ q ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hq2
      _ = 4 := by norm_num
  have h0 : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  calc _ ≤ (2 * max |x| |y|) ^ q := Real.rpow_le_rpow (abs_nonneg _) h1 hq
    _ = 2 ^ q * (max |x| |y|) ^ q := Real.mul_rpow two_pos.le h0
    _ ≤ _ := mul_le_mul h3 h2 (Real.rpow_nonneg h0 _) (by norm_num)

/-- The measure of the size of the martingale differences and of the distance of the conditional variance
from one: `∑ E|X j| ^ p + E|∑ E[X j ^ 2 | ℱ j] - 1| ^ (p / 2)`. -/
noncomputable def martingaleRateBound (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (p : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ +
    ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω - 1| ^ (p / 2) ∂μ

theorem sum_integral_rpow_nonneg (K : ℕ) : 0 ≤ ∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _

theorem sum_integral_rpow_le_martingaleRateBound (K : ℕ) :
    ∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ ≤ martingaleRateBound X ℱ μ p K :=
  le_add_of_nonneg_right (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)

theorem martingaleRateBound_nonneg (K : ℕ) : 0 ≤ martingaleRateBound X ℱ μ p K :=
  (sum_integral_rpow_nonneg K).trans (sum_integral_rpow_le_martingaleRateBound K)

theorem memLp_mixedClock (hp : 2 ≤ p) (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (K : ℕ) :
    MemLp (mixedClock X ℱ μ K) (ENNReal.ofReal (p / 2)) μ := by
  refine memLp_finsetSum _ fun j _ => ?_
  have h := ((memLp_sq_half (by linarith) (hX j)).add
    ((memLp_condVarPos (ℱ := ℱ) hp hX j).const_mul 2)).const_mul (1 / 3)
  refine h.ae_eq (ae_of_all _ fun ω => ?_)
  simp only [mixedStep, Pi.add_apply]; ring

/-- The total of the clock is close to one. -/
theorem integral_abs_mixedClock_sub_one_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p) (hp4 : p ≤ 4)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (K : ℕ) :
    ∫ ω, |mixedClock X ℱ μ K ω - 1| ^ (p / 2) ∂μ ≤ 16 * martingaleRateBound X ℱ μ p K := by
  have hq : 0 < p / 2 := by linarith
  have h1 := integral_abs_sum_mixedStep_sub_le (ℱ := ℱ) hXm hp hp4 hX K
  have hV : MemLp (fun ω => ∑ j ∈ Finset.range K, condVarPos X ℱ μ j ω) (ENNReal.ofReal (p / 2)) μ :=
    memLp_finsetSum _ fun j _ => memLp_condVarPos hp.le hX j
  have hT := memLp_mixedClock (ℱ := ℱ) hp.le hX K
  have hae : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range K, condVarPos X ℱ μ j ω =
      compensator (fun j ω => X j ω ^ 2) ℱ μ K ω := by
    filter_upwards [ae_all_iff.2 fun j => condVarPos_ae_eq (X := X) (ℱ := ℱ) (μ := μ) j] with ω hω
    exact Finset.sum_congr rfl fun j _ => hω j
  have e1 : ∀ ω, mixedClock X ℱ μ K ω - 1 =
      ∑ j ∈ Finset.range K, (mixedStep X ℱ μ j ω - condVarPos X ℱ μ j ω) +
        (∑ j ∈ Finset.range K, condVarPos X ℱ μ j ω - 1) := fun ω => by
    rw [Finset.sum_sub_distrib, mixedClock]; ring
  have i1 : Integrable (fun ω => |∑ j ∈ Finset.range K,
      (mixedStep X ℱ μ j ω - condVarPos X ℱ μ j ω)| ^ (p / 2)) μ := by
    refine integrable_rpow_of_memLp hq ((hT.sub hV).ae_eq (ae_of_all _ fun ω => ?_))
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, mixedClock]
  have i2 : Integrable (fun ω => |∑ j ∈ Finset.range K, condVarPos X ℱ μ j ω - 1| ^ (p / 2)) μ :=
    integrable_rpow_of_memLp hq (hV.sub (memLp_const 1))
  have e2 : ∫ ω, |∑ j ∈ Finset.range K, condVarPos X ℱ μ j ω - 1| ^ (p / 2) ∂μ =
      ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω - 1| ^ (p / 2) ∂μ :=
    integral_congr_ae (hae.mono fun ω hω => by simp only [hω])
  have hN : 0 ≤ ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω - 1| ^ (p / 2) ∂μ :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  calc _ ≤ ∫ ω, 4 * (|∑ j ∈ Finset.range K, (mixedStep X ℱ μ j ω - condVarPos X ℱ μ j ω)| ^ (p / 2) +
        |∑ j ∈ Finset.range K, condVarPos X ℱ μ j ω - 1| ^ (p / 2)) ∂μ := by
        refine integral_mono (integrable_rpow_of_memLp hq (hT.sub (memLp_const 1)))
          ((i1.add i2).const_mul 4) fun ω => ?_
        change |mixedClock X ℱ μ K ω - 1| ^ (p / 2) ≤ _
        rw [e1]
        exact abs_add_rpow_le_four hq.le (by linarith)
    _ ≤ _ := by
        rw [integral_const_mul, integral_add i1 i2, e2, martingaleRateBound]
        linarith

/-- The part of the martingale after the clock exceeds one is small. -/
theorem integral_abs_sum_sub_stoppedSum_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p) (hp4 : p ≤ 4)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (K : ℕ) :
    ∫ ω, |∑ j ∈ Finset.range K, X j ω - stoppedSum X ℱ μ K ω| ^ p ∂μ ≤
      65 * (rosenthalConst p).toReal * martingaleRateBound X ℱ μ p K := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p / 2 := by linarith
  have h1p : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1p' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set J : ℕ → Ω → ℝ := fun j ω => 1 - clockLeOneIndicator X ℱ μ j ω with hJ
  have hJm : ∀ j, Measurable[ℱ j] (J j) := fun j => (measurable_clockLeOneIndicator hXm j).const_sub 1
  have hJ01 : ∀ j ω, J j ω = 0 ∨ J j ω = 1 := fun j ω => by
    rcases clockLeOneIndicator_eq_zero_or_one (X := X) (ℱ := ℱ) (μ := μ) j ω with h | h <;> simp [hJ, h]
  have hJb : ∀ j ω, |J j ω| ≤ 1 := fun j ω => by
    rcases hJ01 j ω with h | h <;> simp [h]
  set Y : ℕ → Ω → ℝ := fun j ω => J j ω * X j ω with hY
  have hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j) := fun j =>
    (((hJm j).mono (ℱ.mono (Nat.le_succ j)) le_rfl).mul (hXm j).measurable).stronglyMeasurable
  have hYle : ∀ j ω, |Y j ω| ≤ |X j ω| := fun j ω => by
    rcases hJ01 j ω with h | h <;> simp [hY, h]
  have hYp : ∀ j, MemLp (Y j) (ENNReal.ofReal p) μ := fun j =>
    (hX j).mono ((hYm j).mono (ℱ.le _)).aestronglyMeasurable (ae_of_all _ (hYle j))
  have hXi : ∀ j, Integrable (X j) μ := fun j => (hX j).integrable h1p'
  have hYmd : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0 := fun j => by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ j) (f := J j) (g := X j)
      (hJm j).stronglyMeasurable ((hYp j).integrable h1p') (hXi j), hmd j] with ω h1 h2
    refine h1.trans ?_
    rw [Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  -- the conditional variances of the late part
  have hsqi : ∀ j, Integrable (fun ω => X j ω ^ 2) μ := fun j =>
    (memLp_sq_half hp0 (hX j)).integrable h1p
  have hYv : ∀ j, condVarPos Y ℱ μ j =ᵐ[μ] fun ω => J j ω * condVarPos X ℱ μ j ω := fun j => by
    have e : (fun ω => Y j ω ^ 2) = J j * fun ω => X j ω ^ 2 := by
      funext ω
      rcases hJ01 j ω with h | h <;> simp [hY, h]
    have hi : Integrable (J j * fun ω => X j ω ^ 2) μ := by
      rw [← e]; exact (memLp_sq_half hp0 (hYp j)).integrable h1p
    have h1 := condExp_mul_of_stronglyMeasurable_left (m := ℱ j) (hJm j).stronglyMeasurable hi (hsqi j)
    filter_upwards [h1, condVarPos_ae_eq (X := Y) (ℱ := ℱ) (μ := μ) j,
      condVarPos_ae_eq (X := X) (ℱ := ℱ) (μ := μ) j] with ω h2 h3 h4
    rw [h3, e, h2, Pi.mul_apply, h4]
  have hlate : ∀ᵐ ω ∂μ, (∑ j ∈ Finset.range K, condVarPos Y ℱ μ j ω) ^ (p / 2) ≤
      4 * |mixedClock X ℱ μ K ω - 1| ^ (p / 2) := by
    filter_upwards [ae_all_iff.2 hYv] with ω hω
    have h1 := sum_late_steps_le (fun j => mixedStep_nonneg (X := X) (ℱ := ℱ) (μ := μ) j ω) K
    have h2 : ∑ j ∈ Finset.range K, condVarPos Y ℱ μ j ω ≤ 2 * |mixedClock X ℱ μ K ω - 1| := by
      have h3 : ∀ j ∈ Finset.range K, condVarPos Y ℱ μ j ω ≤ 2 *
          (if ∑ i ∈ Finset.range j, mixedStep X ℱ μ i ω ≤ 1 then 0 else mixedStep X ℱ μ j ω) :=
          fun j _ => by
        have hv := condVarPos_nonneg (X := X) (ℱ := ℱ) (μ := μ) j ω
        have h4 : condVarPos X ℱ μ j ω ≤ 2 * mixedStep X ℱ μ j ω := by
          unfold mixedStep; nlinarith [sq_nonneg (X j ω)]
        rw [hω j]
        by_cases h5 : ∑ i ∈ Finset.range j, mixedStep X ℱ μ i ω ≤ 1
        · simp [hJ, clockLeOneIndicator, mixedClock, h5]
        · simpa [hJ, clockLeOneIndicator, mixedClock, h5] using h4
      refine (Finset.sum_le_sum h3).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (h1.trans (max_le (abs_nonneg _) (le_abs_self _))) two_pos.le
    have h3 : (2 : ℝ) ^ (p / 2) ≤ 4 := by
      calc (2 : ℝ) ^ (p / 2) ≤ 2 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 4 := by norm_num
    calc _ ≤ (2 * |mixedClock X ℱ μ K ω - 1|) ^ (p / 2) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun j _ => condVarPos_nonneg j ω) h2 hq.le
      _ = 2 ^ (p / 2) * |mixedClock X ℱ μ K ω - 1| ^ (p / 2) :=
          Real.mul_rpow two_pos.le (abs_nonneg _)
      _ ≤ _ := by gcongr
  have hTi : Integrable (fun ω => |mixedClock X ℱ μ K ω - 1| ^ (p / 2)) μ :=
    integrable_rpow_of_memLp hq ((memLp_mixedClock (ℱ := ℱ) hp.le hX K).sub (memLp_const 1))
  have h1 := integral_abs_sum_rpow_le_rosenthal hYm hp.le hYp hYmd K
  have h2 : ∫ ω, (∑ j ∈ Finset.range K, condVarPos Y ℱ μ j ω) ^ (p / 2) ∂μ ≤
      64 * martingaleRateBound X ℱ μ p K := by
    calc _ ≤ ∫ ω, 4 * |mixedClock X ℱ μ K ω - 1| ^ (p / 2) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun ω => Real.rpow_nonneg
            (Finset.sum_nonneg fun j _ => condVarPos_nonneg j ω) _) (hTi.const_mul 4) hlate
      _ ≤ _ := by
          rw [integral_const_mul]
          linarith [integral_abs_mixedClock_sub_one_le (ℱ := ℱ) hXm hp hp4 hX K]
  have h3 : ∑ j ∈ Finset.range K, ∫ ω, |Y j ω| ^ p ∂μ ≤ martingaleRateBound X ℱ μ p K :=
    (Finset.sum_le_sum fun j _ => integral_mono (integrable_rpow_of_memLp hp0 (hYp j))
      (integrable_rpow_of_memLp hp0 (hX j)) fun ω => Real.rpow_le_rpow (abs_nonneg _) (hYle j ω)
        hp0.le).trans (sum_integral_rpow_le_martingaleRateBound K)
  have e : ∀ ω, ∑ j ∈ Finset.range K, X j ω - stoppedSum X ℱ μ K ω = ∑ j ∈ Finset.range K, Y j ω :=
    fun ω => by
      rw [stoppedSum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hY, hJ]; ring
  simp only [e]
  refine h1.trans ?_
  have hR : 0 ≤ (rosenthalConst p).toReal := ENNReal.toReal_nonneg
  calc _ ≤ (rosenthalConst p).toReal * (65 * martingaleRateBound X ℱ μ p K) := by gcongr; linarith
    _ = _ := by ring

/-- Markov's inequality with a power. -/
private theorem measureReal_abs_ge_le [IsFiniteMeasure μ] {f : Ω → ℝ} {q b : ℝ} (hq : 0 < q) (hb : 0 < b)
    (hf : Integrable (fun ω => |f ω| ^ q) μ) :
    μ.real {ω | b ≤ |f ω|} ≤ (∫ ω, |f ω| ^ q ∂μ) / b ^ q := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg (f ω)) q)
    hf (b ^ q)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hb q), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω => ?_)
    (Real.rpow_nonneg hb.le q)) h1
  exact Real.rpow_le_rpow hb.le hω hq.le

private theorem sum_inv_sq_le (n : ℕ) : ∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2 ≤ 1 / 4 := by
  have h : ∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2 ≤ 1 / 4 - 4 / (16 + (n : ℝ)) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : 4 / (17 + (n : ℝ)) ^ 2 ≤ 4 / (16 + n) - 4 / (17 + n) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [mul_nonneg this this]
      push_cast
      rw [show (16 : ℝ) + (n + 1) = 17 + n by ring]
      linarith
  have : (0 : ℝ) ≤ 4 / (16 + (n : ℝ)) := by positivity
  linarith

/-- **One-sided bound, up to half of the largest deviation `Δ`.** -/
theorem measureReal_sum_le_sub_normalCDF_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p) (hp4 : p ≤ 4)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {ϑ C : ℝ}
    (hE : IsNormalCDFExpansion p ϑ C) {K : ℕ} {Δ a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hL : martingaleRateBound X ℱ μ p K ≤ a ^ (p + 1))
    (hΔ : ∀ s h, 0 < h → μ.real {ω | ∑ j ∈ Finset.range K, X j ω ∈ Ioc s (s + h)} ≤ 2 * Δ + h) (t : ℝ) :
    μ.real {ω | ∑ j ∈ Finset.range K, X j ω ≤ t} - normalCDF t ≤
      Δ / 2 + (37 + 3 * C + 65 * (rosenthalConst p).toReal) * a := by
  have hp0 : 0 < p := by linarith
  have hq : 0 < p / 2 := by linarith
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hLa : martingaleRateBound X ℱ μ p K / a ^ p ≤ a := by
    rw [div_le_iff₀ hap, mul_comm, ← Real.rpow_add_one ha.ne']; exact hL
  set S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range K, X j ω with hS
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun j _ => ((hXm j).mono (ℱ.le _)).measurable
  set c := t + 18 * a with hc
  set U := smoothedCDF X ℱ μ c (1 + 2 * a ^ 2) K with hU
  have hUi : Integrable U μ := integrable_smoothedCDF hXm c _ K
  set B₁ : Set Ω := {ω | a ^ 2 ≤ |mixedClock X ℱ μ K ω - 1|} with hB₁
  set B₂ : Set Ω := {ω | a ≤ |S ω - stoppedSum X ℱ μ K ω|} with hB₂
  have hTm : Measurable (mixedClock X ℱ μ K) := (measurable_mixedClock hXm K).mono (ℱ.le K) le_rfl
  have hS'm : Measurable (stoppedSum X ℱ μ K) := (measurable_stoppedSum hXm K).mono (ℱ.le K) le_rfl
  have hB₁m : MeasurableSet B₁ :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hTm.sub_const 1))
  have hB₂m : MeasurableSet B₂ := 
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hSm.sub hS'm))
  -- the exceptional events
  have hP1 : μ.real B₁ ≤ 16 * a := by
    have h1 := measureReal_abs_ge_le hq (by positivity : 0 < a ^ 2) (integrable_rpow_of_memLp hq
      ((memLp_mixedClock (ℱ := ℱ) hp.le hX K).sub (memLp_const 1)))
    refine h1.trans ?_
    rw [sq_rpow_half, abs_of_pos ha]
    calc _ ≤ 16 * martingaleRateBound X ℱ μ p K / a ^ p := by
          gcongr; exact integral_abs_mixedClock_sub_one_le hXm hp hp4 hX K
      _ = 16 * (martingaleRateBound X ℱ μ p K / a ^ p) := by ring
      _ ≤ _ := by gcongr
  have hP2 : μ.real B₂ ≤ 65 * (rosenthalConst p).toReal * a := by
    have hR : 0 ≤ (rosenthalConst p).toReal := ENNReal.toReal_nonneg
    have hS'p : MemLp (stoppedSum X ℱ μ K) (ENNReal.ofReal p) μ := by
      refine memLp_finsetSum _ fun j _ => (hX j).mono (((measurable_clockLeOneIndicator hXm j).mono (ℱ.le j)
        le_rfl).aestronglyMeasurable.mul (hX j).aestronglyMeasurable) (ae_of_all _ fun ω => ?_)
      rcases clockLeOneIndicator_eq_zero_or_one (X := X) (ℱ := ℱ) (μ := μ) j ω with h | h <;> simp [h]
    have h1 := measureReal_abs_ge_le hp0 ha (integrable_rpow_of_memLp hp0
      ((memLp_finsetSum _ fun j _ => hX j : MemLp S (ENNReal.ofReal p) μ).sub hS'p))
    refine h1.trans ?_
    calc _ ≤ 65 * (rosenthalConst p).toReal * martingaleRateBound X ℱ μ p K / a ^ p := by
          gcongr; exact integral_abs_sum_sub_stoppedSum_le hXm hp hp4 hX hmd K
      _ = 65 * (rosenthalConst p).toReal * (martingaleRateBound X ℱ μ p K / a ^ p) := by ring
      _ ≤ _ := by gcongr
  -- off these events
  have hgood : ∀ ω, ω ∉ B₁ → ω ∉ B₂ → S ω ≤ t → 1 - U ω ≤ 4 / (17 + (t - S ω) / a) ^ 2 := fun ω h1 h2 h3 => by
    simp only [hB₁, hB₂, mem_ofPred_eq, not_le] at h1 h2
    obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    have hτ := fun j => mixedStep_nonneg (X := X) (ℱ := ℱ) (μ := μ) j ω
    have eT : stoppedClock X ℱ μ K ω = ∑ j ∈ Finset.range K,
        (if ∑ i ∈ Finset.range j, mixedStep X ℱ μ i ω ≤ 1 then mixedStep X ℱ μ j ω else 0) := by
      simp only [stoppedClock, clockLeOneIndicator, ite_mul, one_mul, zero_mul]; rfl
    have h4 : 1 - a ^ 2 ≤ stoppedClock X ℱ μ K ω := by
      rw [eT]
      exact one_sub_le_sum_clockLeOneIndicator hτ K (sq_nonneg a) (by
        change 1 - a ^ 2 ≤ mixedClock X ℱ μ K ω; linarith)
    have h5 : stoppedClock X ℱ μ K ω ≤ mixedClock X ℱ μ K ω := by
      rw [eT]
      exact Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, hτ j]
    set r := 1 + 2 * a ^ 2 - stoppedClock X ℱ μ K ω with hr
    have hr0 : 0 < r := by simp only [hr]; nlinarith [sq_pos_of_pos ha]
    have hr1 : √r ≤ 2 * a := Real.sqrt_le_iff.2 ⟨by positivity, by simp only [hr]; nlinarith⟩
    have hq0 := Real.sqrt_pos.2 hr0
    have h6 : 0 ≤ (t - S ω) / a := div_nonneg (by linarith) ha.le
    have h7 : (17 + (t - S ω) / a) / 2 ≤ (c - stoppedSum X ℱ μ K ω) / √r := by
      rw [div_le_div_iff₀ two_pos hq0]
      have h8 : (17 + (t - S ω) / a) * a = 17 * a + (t - S ω) := by field_simp
      calc _ ≤ (17 + (t - S ω) / a) * (2 * a) := by gcongr
        _ = 2 * (17 * a + (t - S ω)) := by rw [← h8]; ring
        _ ≤ _ := by simp only [hc]; linarith
    have h9 : 0 < (17 + (t - S ω) / a) / 2 := by positivity
    have h10 := one_sub_normalCDF_le (h9.trans_le h7)
    refine h10.trans ?_
    calc _ ≤ 1 / ((17 + (t - S ω) / a) / 2) ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num
  -- bands below `t`
  set E : ℕ → Set Ω := fun k => {ω | S ω ∈ Ioc (t - (k + 1) * a) (t - (k + 1) * a + a)} with hEdef
  have hEm : ∀ k, MeasurableSet (E k) := fun k => hSm measurableSet_Ioc
  have hpt : ∀ (n : ℕ) ω, {ω | S ω ≤ t}.indicator (fun _ => (1 : ℝ)) ω ≤ U ω +
      B₁.indicator (fun _ => (1 : ℝ)) ω + B₂.indicator (fun _ => (1 : ℝ)) ω +
      ∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2 * (E k).indicator (fun _ => (1 : ℝ)) ω +
        4 / (17 + (n : ℝ)) ^ 2 := fun n ω => by
    have hi : ∀ s : Set Ω, 0 ≤ s.indicator (fun _ => (1 : ℝ)) ω := fun s =>
      indicator_nonneg (fun _ _ => zero_le_one) ω
    have hU0 : 0 ≤ U ω := normalCDF_nonneg _
    have hs0 : ∀ k ∈ Finset.range n, 0 ≤ 4 / (17 + (k : ℝ)) ^ 2 * (E k).indicator (fun _ => (1 : ℝ)) ω :=
      fun k _ => mul_nonneg (by positivity) (hi _)
    have hs := Finset.sum_nonneg hs0
    have hn : 0 ≤ 4 / (17 + (n : ℝ)) ^ 2 := by positivity
    have h1 := hi B₁
    have h2 := hi B₂
    by_cases h3 : S ω ≤ t
    · rw [indicator_of_mem (show ω ∈ {ω | S ω ≤ t} from h3)]
      by_cases h4 : ω ∈ B₁
      · rw [indicator_of_mem h4]; linarith
      by_cases h5 : ω ∈ B₂
      · rw [indicator_of_mem h5]; linarith
      have h6 := hgood ω h4 h5 h3
      have h7 : 0 ≤ (t - S ω) / a := div_nonneg (by linarith) ha.le
      rcases lt_or_ge ((t - S ω) / a) n with h8 | h8
      · set k := ⌊(t - S ω) / a⌋₊ with hk
        have h9 : k < n := (Nat.floor_lt h7).2 h8
        have h10 := Nat.floor_le h7
        have h11 := Nat.lt_floor_add_one ((t - S ω) / a)
        have h12 : ω ∈ E k := by
          rw [← hk, le_div_iff₀ ha] at h10
          rw [← hk, div_lt_iff₀ ha] at h11
          exact ⟨by linarith, by linarith⟩
        have h13 := Finset.single_le_sum hs0 (Finset.mem_range.2 h9)
        rw [indicator_of_mem h12, mul_one] at h13
        have h14 : 4 / (17 + (t - S ω) / a) ^ 2 ≤ 4 / (17 + (k : ℝ)) ^ 2 := by gcongr
        linarith
      · have h14 : 4 / (17 + (t - S ω) / a) ^ 2 ≤ 4 / (17 + (n : ℝ)) ^ 2 := by gcongr
        linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | S ω ≤ t} from h3)]
      linarith
  have hint : ∀ n : ℕ, μ.real {ω | S ω ≤ t} ≤ ∫ ω, U ω ∂μ + 16 * a +
      65 * (rosenthalConst p).toReal * a + (2 * Δ + a) / 4 + 4 / (17 + (n : ℝ)) ^ 2 := fun n => by
    have iB : ∀ {s : Set Ω}, MeasurableSet s → Integrable (s.indicator fun _ => (1 : ℝ)) μ := fun hs =>
      (integrable_const 1).indicator hs
    have mB : ∀ {s : Set Ω}, MeasurableSet s → ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real s :=
      fun hs => by rw [integral_indicator_const _ hs]; simp
    have iE : ∀ k : ℕ, Integrable (fun ω => 4 / (17 + (k : ℝ)) ^ 2 * (E k).indicator (fun _ => (1 : ℝ)) ω) μ :=
      fun k => (iB (hEm k)).const_mul _
    have i1 : Integrable (fun ω => U ω + B₁.indicator (fun _ => (1 : ℝ)) ω) μ := hUi.add (iB hB₁m)
    have i2 : Integrable (fun ω => U ω + B₁.indicator (fun _ => (1 : ℝ)) ω +
      B₂.indicator (fun _ => (1 : ℝ)) ω) μ := i1.add (iB hB₂m)
    have i3 : Integrable (fun ω => ∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2 *
      (E k).indicator (fun _ => (1 : ℝ)) ω) μ := integrable_finsetSum _ fun k _ => iE k
    have i4 : Integrable (fun ω => U ω + B₁.indicator (fun _ => (1 : ℝ)) ω +
      B₂.indicator (fun _ => (1 : ℝ)) ω + ∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2 *
        (E k).indicator (fun _ => (1 : ℝ)) ω) μ := i2.add i3
    have hSt : MeasurableSet {ω | S ω ≤ t} := measurableSet_le hSm measurable_const
    have h1 := integral_mono (iB hSt) (i4.add (integrable_const (4 / (17 + (n : ℝ)) ^ 2))) (hpt n)
    rw [mB hSt, integral_add' i4 (integrable_const _), integral_add i2 i3, integral_add i1 (iB hB₂m),
      integral_add hUi (iB hB₁m), mB hB₁m, mB hB₂m, integral_finsetSum _ fun k _ => iE k] at h1
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul, mB (hEm _)] at h1
    have h0 : 0 ≤ 2 * Δ + a := measureReal_nonneg.trans (hΔ 0 a ha)
    have h2 : ∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2 * μ.real (E k) ≤ (2 * Δ + a) / 4 := by
      calc _ ≤ ∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2 * (2 * Δ + a) := by
            gcongr with k _; exact hΔ _ a ha
        _ = (∑ k ∈ Finset.range n, 4 / (17 + (k : ℝ)) ^ 2) * (2 * Δ + a) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 / 4 * (2 * Δ + a) := by gcongr; exact sum_inv_sq_le n
        _ = _ := by ring
    linarith
  have hlim : μ.real {ω | S ω ≤ t} ≤ ∫ ω, U ω ∂μ + 16 * a +
      65 * (rosenthalConst p).toReal * a + (2 * Δ + a) / 4 := by
    have h1 : Tendsto (fun n : ℕ => 4 / (17 + (n : ℝ)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop))
    refine ge_of_tendsto' (x := atTop) ?_ hint
    simpa using h1.const_add (∫ ω, U ω ∂μ + 16 * a + 65 * (rosenthalConst p).toReal * a + (2 * Δ + a) / 4)
  -- the smoothed distribution function
  have h1 := (abs_le.1 (abs_integral_smoothedCDF_sub_le hXm hp hX hmd hE c ha K)).2
  have h2 : 3 * C / a ^ p * ∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ ≤ 3 * C * a := by
    have hC := hE.1
    calc _ ≤ 3 * C / a ^ p * martingaleRateBound X ℱ μ p K := by
          gcongr; exact sum_integral_rpow_le_martingaleRateBound K
      _ = 3 * C * (martingaleRateBound X ℱ μ p K / a ^ p) := by ring
      _ ≤ _ := by gcongr
  have hσ1 : 1 ≤ √(1 + 2 * a ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg a])
  have hσ2 : √(1 + 2 * a ^ 2) ≤ 1 + a ^ 2 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (a ^ 2)]⟩
  have h3 := (abs_le.1 (abs_normalCDF_div_sub_le c hσ1)).2
  have h4 := (le_abs_self _).trans (abs_normalCDF_sub_le t c)
  rw [show c - t = 18 * a by simp only [hc]; ring, abs_of_pos (by positivity : 0 < 18 * a)] at h4
  have h5 : a ^ 2 ≤ a := by nlinarith
  have h6 : ∫ ω, U ω ∂μ ≤ normalCDF (c / √(1 + 2 * a ^ 2)) + 3 * C * a := by linarith
  change μ.real {ω | S ω ≤ t} - normalCDF t ≤ _
  nlinarith

/-- The constant in the Heyde–Brown bound. It is finite and depends on `p` alone, but it is large (millions
at `p = 4`), so the bound is about the order of convergence and not about numerical values. -/
noncomputable def martingaleRateConst (p : ℝ) : ℝ := 2 * (637 + 65 * (rosenthalConst p).toReal)

theorem martingaleRateConst_nonneg (p : ℝ) : 0 ≤ martingaleRateConst p := by
  have : 0 ≤ (rosenthalConst p).toReal := ENNReal.toReal_nonneg
  unfold martingaleRateConst
  positivity

/-- **Rate of convergence in the martingale central limit theorem** (Heyde and Brown (1970); the
uniform form of Hall and Heyde (1980), Theorem 3.9). For martingale differences `X j`, `j < K`, with moments of order `p`,
`2 < p ≤ 4`, the distribution function of `∑ X j` differs from the standard normal one by at most
`C_p (∑ E|X j| ^ p + E|∑ E[X j ^ 2 | ℱ j] - 1| ^ (p / 2)) ^ (1 / (p + 1))`. -/
theorem abs_measureReal_sum_le_sub_normalCDF_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p) (hp4 : p ≤ 4)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (K : ℕ) (t : ℝ) :
    |μ.real {ω | ∑ j ∈ Finset.range K, X j ω ≤ t} - normalCDF t| ≤
      martingaleRateConst p * (∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ +
        ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω - 1| ^ (p / 2) ∂μ) ^ (1 / (p + 1)) := by
  obtain ⟨ϑ, hϑ, hexp⟩ := exists_normalCDF_expansion hp hp4
  have hE : IsNormalCDFExpansion p ϑ 200 := ⟨by norm_num, hϑ, hexp⟩
  set K₀ := 37 + 3 * (200 : ℝ) + 65 * (rosenthalConst p).toReal with hK₀
  have hconst : martingaleRateConst p = 2 * K₀ := by rw [martingaleRateConst, hK₀]; ring
  have hR : 0 ≤ (rosenthalConst p).toReal := ENNReal.toReal_nonneg
  have hK₀1 : 37 ≤ K₀ := by simp only [hK₀]; linarith
  rw [hconst]
  change _ ≤ 2 * K₀ * martingaleRateBound X ℱ μ p K ^ (1 / (p + 1))
  set ε := martingaleRateBound X ℱ μ p K with hε
  have hε0 : 0 ≤ ε := martingaleRateBound_nonneg K
  set S : Ω → ℝ := fun ω => ∑ j ∈ Finset.range K, X j ω with hS
  have hSm : Measurable S := Finset.measurable_fun_sum _ fun j _ => ((hXm j).mono (ℱ.le _)).measurable
  have hle1 : ∀ s, |μ.real {ω | S ω ≤ s} - normalCDF s| ≤ 1 := fun s => abs_le.2
    ⟨by linarith [measureReal_nonneg (μ := μ) (s := {ω | S ω ≤ s}), normalCDF_le_one s],
      by linarith [measureReal_le_one (μ := μ) (s := {ω | S ω ≤ s}), normalCDF_nonneg s]⟩
  have hp1 : 0 < p + 1 := by linarith
  set a₀ := ε ^ (1 / (p + 1)) with ha₀
  have ha₀0 : 0 ≤ a₀ := Real.rpow_nonneg hε0 _
  have hεa : ε = a₀ ^ (p + 1) := by
    rw [ha₀, ← Real.rpow_mul hε0, one_div_mul_cancel hp1.ne', Real.rpow_one]
  rcases le_or_gt 1 a₀ with h1 | h1
  · refine (hle1 t).trans ?_
    nlinarith
  -- the largest deviation
  set Δ := ⨆ s, |μ.real {ω | S ω ≤ s} - normalCDF s| with hΔ
  have hbdd : BddAbove (range fun s => |μ.real {ω | S ω ≤ s} - normalCDF s|) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact hle1 s⟩
  have hΔs : ∀ s, |μ.real {ω | S ω ≤ s} - normalCDF s| ≤ Δ := fun s => le_ciSup hbdd s
  have hband : ∀ s h, 0 < h → μ.real {ω | S ω ∈ Ioc s (s + h)} ≤ 2 * Δ + h := fun s h hh => by
    have e : {ω | S ω ∈ Ioc s (s + h)} = {ω | S ω ≤ s + h} \ {ω | S ω ≤ s} := by
      ext ω; simp only [mem_ofPred_eq, mem_Ioc, Set.mem_sdiff, not_le]; tauto
    have hsub : {ω | S ω ≤ s} ⊆ {ω | S ω ≤ s + h} := fun ω (hω : S ω ≤ s) =>
      show S ω ≤ s + h by linarith
    rw [e, measureReal_sdiff hsub (measurableSet_le hSm measurable_const)]
    have h2 := (abs_le.1 (hΔs (s + h))).2
    have h3 := (abs_le.1 (hΔs s)).1
    have h4 := (le_abs_self _).trans (abs_normalCDF_sub_le s (s + h))
    rw [add_sub_cancel_left, abs_of_pos hh] at h4
    linarith
  -- the same for the negative martingale
  set X' : ℕ → Ω → ℝ := fun j ω => -X j ω with hX'
  have hS' : ∀ ω, ∑ j ∈ Finset.range K, X' j ω = -S ω := fun ω => Finset.sum_neg_distrib _
  have hband' : ∀ s h, 0 < h → μ.real {ω | ∑ j ∈ Finset.range K, X' j ω ∈ Ioc s (s + h)} ≤
      2 * Δ + h := fun s h hh => by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    refine (measureReal_mono fun ω hω => ?_).trans ((hband (-(s + h) - δ) (h + δ) (by linarith)).trans
      (by linarith))
    simp only [mem_ofPred_eq, hS', mem_Ioc] at hω ⊢
    constructor <;> linarith [hω.1, hω.2]
  have hε' : martingaleRateBound X' ℱ μ p K = ε := by
    simp only [hε, martingaleRateBound, hX', abs_neg, neg_sq]
  have hmd' : ∀ j, μ[X' j | ℱ j] =ᵐ[μ] 0 := fun j => by
    filter_upwards [condExp_neg (X j) (ℱ j) (μ := μ), hmd j] with ω h2 h3
    refine h2.trans ?_
    rw [Pi.neg_apply, h3]; simp
  have key : ∀ a, a₀ < a → a ≤ 1 → Δ ≤ 2 * K₀ * a := fun a ha ha1 => by
    have ha0 : 0 < a := ha₀0.trans_lt ha
    have hεa' : ε ≤ a ^ (p + 1) := by
      rw [hεa]; exact Real.rpow_le_rpow ha₀0 ha.le hp1.le
    have h2 : ∀ s, |μ.real {ω | S ω ≤ s} - normalCDF s| ≤ Δ / 2 + K₀ * a := fun s => by
      have hu := measureReal_sum_le_sub_normalCDF_le hXm hp hp4 hX hmd hE ha0 ha1 hεa' hband s
      have hl := measureReal_sum_le_sub_normalCDF_le (X := X') (fun j => (hXm j).neg) hp hp4
        (fun j => (hX j).neg) hmd' hE ha0 ha1 (hε'.trans_le hεa') hband' (-s)
      rw [normalCDF_neg] at hl
      have h3 : 1 - μ.real {ω | S ω ≤ s} ≤ μ.real {ω | ∑ j ∈ Finset.range K, X' j ω ≤ -s} := by
        rw [← probReal_compl_eq_one_sub (measurableSet_le hSm measurable_const)]
        refine measureReal_mono fun ω hω => ?_
        simp only [mem_compl_iff, mem_ofPred_eq, not_le, hS'] at hω ⊢
        linarith
      exact abs_le.2 ⟨by linarith, hu⟩
    have h3 : Δ ≤ Δ / 2 + K₀ * a := ciSup_le h2
    linarith
  refine (hΔs t).trans ?_
  have hlim : Tendsto (fun a => 2 * K₀ * a) (𝓝[>] a₀) (𝓝 (2 * K₀ * a₀)) :=
    ((continuous_const.mul continuous_id).tendsto a₀).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT h1] with a ha using key a ha.1 ha.2.le

/-- **The rate of convergence with the sum of squares** `∑ X j ^ 2` in place of the sum of the conditional
variances (the uniform form of the second half of Hall and Heyde (1980), Theorem 3.9). -/
theorem abs_measureReal_sum_le_sub_normalCDF_le_of_sum_sq [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p) (hp4 : p ≤ 4)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (K : ℕ) (t : ℝ) :
    |μ.real {ω | ∑ j ∈ Finset.range K, X j ω ≤ t} - normalCDF t| ≤
      martingaleRateConst p * (145 * (∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ +
        ∫ ω, |∑ j ∈ Finset.range K, X j ω ^ 2 - 1| ^ (p / 2) ∂μ)) ^ (1 / (p + 1)) := by
  refine (abs_measureReal_sum_le_sub_normalCDF_le hXm hp hp4 hX hmd K t).trans ?_
  have hS := sum_integral_rpow_nonneg (μ := μ) (X := X) (p := p) K
  have hU : 0 ≤ ∫ ω, |∑ j ∈ Finset.range K, X j ω ^ 2 - 1| ^ (p / 2) ∂μ :=
    integral_nonneg fun _ => by positivity
  have hV : 0 ≤ ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω - 1| ^ (p / 2) ∂μ :=
    integral_nonneg fun _ => by positivity
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ (by positivity)) 
    (martingaleRateConst_nonneg p)
  set D : Ω → ℝ := fun ω => ∑ j ∈ Finset.range K, (mixedStep X ℱ μ j ω - condVarPos X ℱ μ j ω) with hD
  have hD4 : ∫ ω, |D ω| ^ (p / 2) ∂μ ≤ _ := integral_abs_sum_mixedStep_sub_le hXm hp hp4 hX K
  have hsq : ∀ j, MemLp (fun ω => X j ω ^ 2) (ENNReal.ofReal (p / 2)) μ := fun j =>
    memLp_sq_half (by linarith) (hX j)
  have hcv := fun j => memLp_condVarPos (ℱ := ℱ) hp.le hX j
  have hD' : D = fun ω => 3⁻¹ * ∑ j ∈ Finset.range K, (X j ω ^ 2 - condVarPos X ℱ μ j ω) := by
    funext ω; simp only [hD, Finset.mul_sum, mixedStep]; exact Finset.sum_congr rfl fun j _ => by ring
  have hDL : MemLp D (ENNReal.ofReal (p / 2)) μ := by
    rw [hD']; exact (memLp_finsetSum _ fun j _ => (hsq j).sub (hcv j)).const_mul _
  have hUL : MemLp (fun ω => ∑ j ∈ Finset.range K, X j ω ^ 2 - 1) (ENNReal.ofReal (p / 2)) μ :=
    (memLp_finsetSum _ fun j _ => hsq j).sub (memLp_const 1)
  have hq : 0 < p / 2 := by linarith
  have hDi := integrable_rpow_of_memLp hq hDL
  have hUi := integrable_rpow_of_memLp hq hUL
  have h9 : (3 : ℝ) ^ (p / 2) ≤ 9 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : p / 2 ≤ 2)).trans (by norm_num)
  have key : ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω - 1| ^ (p / 2) ∂μ ≤
      ∫ ω, (36 * |D ω| ^ (p / 2) + 4 * |∑ j ∈ Finset.range K, X j ω ^ 2 - 1| ^ (p / 2)) ∂μ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => by positivity)
      ((hDi.const_mul _).add (hUi.const_mul _)) ?_
    filter_upwards [ae_all_iff.2 fun j => condVarPos_ae_eq (μ := μ) (ℱ := ℱ) (X := X) j] with ω hω
    have e : compensator (fun j ω => X j ω ^ 2) ℱ μ K ω - 1 =
        -(3 * D ω) + (∑ j ∈ Finset.range K, X j ω ^ 2 - 1) := by
      rw [hD']; simp only [compensator, ← hω, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (abs_add_rpow_le_four hq.le (by linarith)).trans ?_
    rw [abs_neg, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (three_pos (α := ℝ))]
    nlinarith [mul_le_mul_of_nonneg_right h9 (Real.rpow_nonneg (abs_nonneg (D ω)) (p / 2))]
  rw [integral_add (hDi.const_mul _) (hUi.const_mul _), integral_const_mul, integral_const_mul] at key
  linarith

/-- `abs_measureReal_sum_le_sub_normalCDF_le` for a sum with standard deviation about `σ`. -/
theorem abs_measureReal_sum_le_mul_sub_normalCDF_le [IsProbabilityMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hp : 2 < p) (hp4 : p ≤ 4)
    (hX : ∀ j, MemLp (X j) (ENNReal.ofReal p) μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (K : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (t : ℝ) :
    |μ.real {ω | ∑ j ∈ Finset.range K, X j ω ≤ σ * t} - normalCDF t| ≤
      martingaleRateConst p * ((σ ^ p)⁻¹ * ∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ +
        ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω / σ ^ 2 - 1| ^ (p / 2) ∂μ) ^ (1 / (p + 1)) := by
  have h := abs_measureReal_sum_le_sub_normalCDF_le (X := fun j => σ⁻¹ • X j) (ℱ := ℱ)
    (fun j => (hXm j).const_smul _) hp hp4 (fun j => (hX j).const_smul _) (fun j => by
      filter_upwards [condExp_smul (μ := μ) σ⁻¹ (X j) (ℱ j), hmd j] with ω h1 h2
      rw [h1, Pi.smul_apply, h2]; simp) K t
  have e1 : {ω | ∑ j ∈ Finset.range K, (σ⁻¹ • X j) ω ≤ t} =
      {ω | ∑ j ∈ Finset.range K, X j ω ≤ σ * t} := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul, mem_ofPred_eq, ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ hσ]
  have e2 : ∑ j ∈ Finset.range K, ∫ ω, |(σ⁻¹ • X j) ω| ^ p ∂μ =
      (σ ^ p)⁻¹ * ∑ j ∈ Finset.range K, ∫ ω, |X j ω| ^ p ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    rw [Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos (inv_pos.2 hσ), Real.inv_rpow hσ.le]
  have e3 : ∫ ω, |compensator (fun j ω => (σ⁻¹ • X j) ω ^ 2) ℱ μ K ω - 1| ^ (p / 2) ∂μ =
      ∫ ω, |compensator (fun j ω => X j ω ^ 2) ℱ μ K ω / σ ^ 2 - 1| ^ (p / 2) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun j => condExp_smul (μ := μ) ((σ ^ 2)⁻¹) (fun ω => X j ω ^ 2) (ℱ j)]
      with ω hω
    have h1 : compensator (fun j ω => (σ⁻¹ • X j) ω ^ 2) ℱ μ K ω =
        compensator (fun j ω => X j ω ^ 2) ℱ μ K ω / σ ^ 2 := by
      unfold compensator
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : (fun ω => (σ⁻¹ • X j) ω ^ 2) = (σ ^ 2)⁻¹ • fun ω => X j ω ^ 2 := by
        funext ω; simp [mul_pow]
      beta_reduce
      rw [h2, hω j, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    simp only [h1]
  rw [e1, e2, e3] at h
  exact h

end MartingaleLimit
