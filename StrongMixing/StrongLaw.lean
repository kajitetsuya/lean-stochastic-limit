/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Truncation

/-!
# Strong laws of large numbers with rates under mixing

The strong law of Marcinkiewicz and Zygmund for mixing variables (Rio 1995): `n ^ (-1 / r)` times the
centered partial sum converges to zero almost surely, for `1 ≤ r < 2`. The variables need not be
stationary. Their quantile functions are dominated by the one of a variable `Z`, and the condition is

* `E |Z| ^ r < ∞` and `∑ₖ (k + 1) ^ (r - 2) ∫_{(0, 2 a k)} Q_Z ^ r < ∞`.

The mixing condition is on the past and a single later variable.

## Main results

* `measure_exists_le_abs_sum_le`: the bound for the maximum of the partial sums, as one integral.
* `tendsto_sum_div_rpow_of_mixing`: the strong law with rates, `1 < r < 2`.
* `tendsto_sum_div_of_mixing`: the strong law of large numbers, `r = 1`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace StrongMixing

/-! ### Geometric sums -/

theorem sum_ite_rpow_le {b s y : ℝ} (hb : 1 < b) (hs : 0 < s) (hy : 0 < y) (n : ℕ) :
    ∑ N ∈ Finset.range n, (if b ^ N < y then (b ^ N) ^ s else 0) ≤ (1 - b ^ (-s))⁻¹ * y ^ s := by
  have hb0 : 0 < b := by linarith
  have hd : b ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have hd0 : 0 < b ^ (-s) := Real.rpow_pos_of_pos hb0 _
  set C := (1 - b ^ (-s))⁻¹ with hC
  have hC0 : 0 < C := inv_pos.2 (by linarith)
  have hC1 : C * b ^ (-s) + 1 = C := by rw [hC]; field_simp [(by linarith : (1 - b ^ (-s)) ≠ 0)]; ring
  have hp : ∀ N : ℕ, (b ^ (N + 1)) ^ s * b ^ (-s) = (b ^ N) ^ s := fun N => by
    rw [pow_succ, Real.mul_rpow (by positivity) hb0.le, mul_assoc, ← Real.rpow_add hb0]; simp
  have key : ∀ n, ∑ N ∈ Finset.range n, (if b ^ N < y then (b ^ N) ^ s else 0) ≤ C * y ^ s ∧
      ∑ N ∈ Finset.range n, (if b ^ N < y then (b ^ N) ^ s else 0) ≤ C * (b ^ n) ^ s * b ^ (-s) := fun n => by
    induction n with
    | zero => simp only [Finset.range_zero, Finset.sum_empty]; constructor <;> positivity
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_assoc, hp]
      have h0 : 0 < (b ^ n) ^ s := by positivity
      split_ifs with h
      · have h1 : (b ^ n) ^ s ≤ y ^ s := Real.rpow_le_rpow (by positivity) h.le hs.le
        have h2 : C * (b ^ n) ^ s * b ^ (-s) + (b ^ n) ^ s = C * (b ^ n) ^ s := by
          rw [mul_right_comm, ← add_one_mul, hC1]
        exact ⟨by nlinarith [ih.2], by linarith [ih.2]⟩
      · refine ⟨by linarith [ih.1], ?_⟩
        have h2 : C * (b ^ n) ^ s * b ^ (-s) ≤ C * (b ^ n) ^ s :=
          mul_le_of_le_one_right (by positivity) hd.le
        linarith [ih.2]
  exact (key n).1

theorem sum_ite_rpow_neg_le {b s y : ℝ} (hb : 1 < b) (hs : 0 < s) (hy : 0 < y) (n : ℕ) :
    ∑ N ∈ Finset.range n, (if y ≤ b ^ N then (b ^ N) ^ (-s) else 0) ≤ (1 - b ^ (-s))⁻¹ * y ^ (-s) := by
  have hb0 : 0 < b := by linarith
  have hd : b ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb (by linarith)
  have hd0 : 0 < b ^ (-s) := Real.rpow_pos_of_pos hb0 _
  set C := (1 - b ^ (-s))⁻¹ with hC
  have hC0 : 0 < C := inv_pos.2 (by linarith)
  have hC1 : 1 + C * b ^ (-s) = C := by rw [hC]; field_simp [(by linarith : (1 - b ^ (-s)) ≠ 0)]; ring
  have hp : ∀ N : ℕ, (b ^ (N + 1)) ^ (-s) = (b ^ N) ^ (-s) * b ^ (-s) := fun N => by
    rw [pow_succ, Real.mul_rpow (by positivity) hb0.le]
  have key : ∀ n, (∑ N ∈ Finset.range n, (if y ≤ b ^ N then (b ^ N) ^ (-s) else 0) = 0) ∨
      ∑ N ∈ Finset.range n, (if y ≤ b ^ N then (b ^ N) ^ (-s) else 0) + C * (b ^ n) ^ (-s) ≤
        C * y ^ (-s) := fun n => by
    induction n with
    | zero => left; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, hp]
      have h0 : 0 < (b ^ n) ^ (-s) := by positivity
      have h2 : (b ^ n) ^ (-s) + C * ((b ^ n) ^ (-s) * b ^ (-s)) = C * (b ^ n) ^ (-s) := by
        rw [mul_left_comm, ← mul_one_add, hC1, mul_comm]
      split_ifs with h
      · right
        rcases ih with ih | ih
        · rw [ih, zero_add, h2]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hy h (by linarith)) hC0.le
        · linarith
      · rcases ih with ih | ih
        · left; rw [ih, add_zero]
        · right
          have : C * ((b ^ n) ^ (-s) * b ^ (-s)) ≤ C * (b ^ n) ^ (-s) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right h0.le hd.le) hC0.le
          linarith
  rcases key n with h | h
  · rw [h]; positivity
  · have : 0 ≤ C * (b ^ n) ^ (-s) := by positivity
    linarith

/-! ### The number of lags -/

theorem mixingLength_cases {a : ℕ → ℝ} (ha : Antitone a) (u : ℝ) :
    (∀ k, u ∈ Iio (2 * a k)) ∨ ∃ m : ℕ, ∀ k, u ∈ Iio (2 * a k) ↔ k < m := by
  classical
  by_cases h : ∀ k, u ∈ Iio (2 * a k)
  · exact .inl h
  · rw [not_forall] at h
    refine .inr ⟨Nat.find h, fun k => ⟨fun hk => ?_, fun hk => not_not.1 (Nat.find_min h hk)⟩⟩
    by_contra h1
    refine Nat.find_spec h (mem_Iio.2 (lt_of_lt_of_le (mem_Iio.1 hk) ?_))
    exact mul_le_mul_of_nonneg_left (ha (not_lt.1 h1)) zero_le_two

/-- Sums with weights over the lags with `u < 2 a k` control functions of the number of lags. -/
theorem le_one_add_tsum_of_forall {a : ℕ → ℝ} (ha : Antitone a) (u : ℝ) {φ : ℝ≥0∞ → ℝ≥0∞} {w : ℕ → ℝ≥0∞}
    (hφ : Tendsto (fun m : ℕ => φ (m + 1)) atTop (𝓝 (φ ∞)))
    (h : ∀ m : ℕ, φ (m + 1) ≤ 1 + ∑ k ∈ Finset.range m, w k) :
    φ (mixingLength a u) ≤ 1 + ∑' k, w k * (Iio (2 * a k)).indicator 1 u := by
  rcases mixingLength_cases ha u with h1 | ⟨m, h1⟩
  · have e1 : mixingLength a u = ∞ := by
      simp only [mixingLength, indicator_of_mem (h1 _), Pi.one_apply]
      simp [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
    rw [e1]
    refine le_of_tendsto' hφ fun m => (h m).trans (add_le_add le_rfl ?_)
    simp only [indicator_of_mem (h1 _), Pi.one_apply, mul_one]
    exact sum_le_tsum _
  · have e0 : ∀ g : ℕ → ℝ≥0∞, ∑' k, g k * (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u =
        ∑ k ∈ Finset.range m, g k := fun g => by
      rw [tsum_eq_sum (s := Finset.range m) fun k hk => by
        rw [indicator_of_notMem (by rw [h1]; simpa using hk), mul_zero]]
      exact Finset.sum_congr rfl fun k hk => by
        rw [indicator_of_mem ((h1 k).2 (Finset.mem_range.1 hk))]; simp
    have e1 : mixingLength a u = m + 1 := by
      have := e0 fun _ => 1
      simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
      rw [mixingLength, this, add_comm]
    rw [e1, e0]
    exact h m

theorem mixingLength_rpow_le {a : ℕ → ℝ} (ha : Antitone a) (u : ℝ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    mixingLength a u ^ s ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ (s - 1)) *
      (Iio (2 * a k)).indicator 1 u := by
  refine le_one_add_tsum_of_forall ha u (φ := fun x => x ^ s) ?_ fun m => ?_
  · have h1 : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)) atTop (𝓝 ∞) := by
      have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_nat_nhds_top
      simpa using this
    exact (ENNReal.continuous_rpow_const.tendsto _).comp h1
  · have h1 : ∀ m : ℕ, ((m : ℝ) + 1) ^ s ≤ 1 + ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (s - 1) := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h0 : (0 : ℝ) < m + 1 := by positivity
        have h2 := rpow_one_add_le_one_add_mul_self (s := ((m : ℝ) + 1)⁻¹)
          (by linarith [inv_pos.2 h0]) hs.le hs1
        have h3 : ((m : ℝ) + 1 + 1) ^ s = (m + 1) ^ s * (1 + ((m : ℝ) + 1)⁻¹) ^ s := by
          rw [← Real.mul_rpow h0.le (by positivity)]; congr 1; field_simp
        have h4 : ((m : ℝ) + 1) ^ s * ((m : ℝ) + 1)⁻¹ = (m + 1) ^ (s - 1) := by
          rw [Real.rpow_sub_one h0.ne', div_eq_mul_inv]
        have h5 : (0 : ℝ) < (m + 1) ^ s := by positivity
        have h6 : (0 : ℝ) < (m + 1) ^ (s - 1) := by positivity
        push_cast
        rw [h3]
        have h7 := mul_le_mul_of_nonneg_left h2 h5.le
        rw [mul_add, mul_one, mul_left_comm, h4] at h7
        nlinarith
    have h2 : ((m : ℝ≥0∞) + 1) ^ s = ENNReal.ofReal (((m : ℝ) + 1) ^ s) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le, ENNReal.ofReal_add (by positivity)
        zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    rw [h2, ← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (h1 m)

/-- The logarithm of a number that can be infinite, at least one. -/
noncomputable def oneAddLog (x : ℝ≥0∞) : ℝ≥0∞ := if x = ∞ then ∞ else ENNReal.ofReal (1 + Real.log x.toReal)

theorem oneAddLog_mixingLength_le {a : ℕ → ℝ} (ha : Antitone a) (u : ℝ) :
    oneAddLog (mixingLength a u) ≤ 1 + ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1)⁻¹) *
      (Iio (2 * a k)).indicator 1 u := by
  have e : ∀ m : ℕ, oneAddLog ((m : ℝ≥0∞) + 1) = ENNReal.ofReal (1 + Real.log ((m : ℝ) + 1)) := fun m => by
    have h1 : (m : ℝ≥0∞) + 1 ≠ ∞ := by simp
    rw [oneAddLog, ite_eq_right h1, ENNReal.toReal_add (by simp) (by simp)]
    simp
  refine le_one_add_tsum_of_forall ha u ?_ fun m => ?_
  · simp_rw [e]
    rw [oneAddLog, ite_eq_left rfl]
    refine ENNReal.tendsto_ofReal_atTop.comp (tendsto_const_nhds.add_atTop (Real.tendsto_log_atTop.comp ?_))
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  · rw [e]
    have h1 : ∀ m : ℕ, Real.log ((m : ℝ) + 1) ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1)⁻¹ := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have h0 : (0 : ℝ) < m + 1 := by positivity
        have h2 := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1 + 1) / (m + 1) by positivity)
        rw [Real.log_div (by positivity) h0.ne'] at h2
        have h3 : ((m : ℝ) + 1 + 1) / (m + 1) - 1 = ((m : ℝ) + 1)⁻¹ := by field_simp; ring
        push_cast
        linarith
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun k _ => by positivity)]
    exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl (h1 m))

/-! ### The maximal inequality as one integral -/

/-- The integrand in the maximal inequality for `n` variables and the level `x`. -/
noncomputable def strongLawKernel (n : ℕ) (x : ℝ) (L y : ℝ≥0∞) : ℝ≥0∞ :=
  26 * n * if L * y ≤ ENNReal.ofReal x then L * y ^ 2 * (ENNReal.ofReal (x ^ 2))⁻¹
    else y * (ENNReal.ofReal x)⁻¹

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {q : ℝ → ℝ≥0∞}

theorem measurable_strongLawKernel (hq : Measurable q) (n : ℕ) (x : ℝ) :
    Measurable fun u => strongLawKernel n x (mixingLength a u) (q u) := by
  have hLm : Measurable (mixingLength a) := (antitone_mixingLength a).measurable
  unfold strongLawKernel
  exact (Measurable.ite (measurableSet_le (hLm.mul hq) measurable_const)
    ((hLm.mul (hq.pow_const 2)).mul_const _) (hq.mul_const _)).const_mul _

theorem measure_le_runningMaxSum_le (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hXi : ∀ i, Integrable (X i) μ)
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    2 * μ {ω | 4 * x ≤ runningMaxSum (fun i => X i ω - ∫ ω, X i ω ∂μ) n} ≤
      ∫⁻ u in Ioo 0 1, strongLawKernel n x (mixingLength a u) (q u) := by
  have hqm := hq.antitone.measurable
  have hLm : Measurable (mixingLength a) := (antitone_mixingLength a).measurable
  have hD : MeasurableSet {u | mixingLength a u * q u ≤ ENNReal.ofReal x} :=
    measurableSet_le (hLm.mul hqm) measurable_const
  have hDc : Ioo 0 1 ∩ {u | ENNReal.ofReal x < mixingLength a u * q u} =
      Ioo 0 1 \ {u | mixingLength a u * q u ≤ ENNReal.ofReal x} := by
    ext u; simp
  have h1 := sq_mul_measure_le_runningMaxSum_le hq ha hXm hXi hmix hXq hx n
  have hx2 : ENNReal.ofReal (x ^ 2) ≠ 0 := by simpa using hx.ne'
  have hx1 : ENNReal.ofReal x ≠ 0 := by simpa using hx
  set A := μ {ω | 4 * x ≤ runningMaxSum (fun i => X i ω - ∫ ω, X i ω ∂μ) n}
  set I := ∫⁻ u in Ioo 0 1 ∩ {u | mixingLength a u * q u ≤ ENNReal.ofReal x}, mixingLength a u * q u ^ 2
  set J := ∫⁻ u in Ioo 0 1 ∩ {u | ENNReal.ofReal x < mixingLength a u * q u}, q u with hJ
  have hI2 : Measurable fun u => mixingLength a u * q u ^ 2 := hLm.mul (hqm.pow_const 2)
  have hK : ∫⁻ u in Ioo 0 1, strongLawKernel n x (mixingLength a u) (q u) =
      26 * n * (I * (ENNReal.ofReal (x ^ 2))⁻¹ + J * (ENNReal.ofReal x)⁻¹) := by
    have hm : Measurable fun u => if mixingLength a u * q u ≤ ENNReal.ofReal x then
        mixingLength a u * q u ^ 2 * (ENNReal.ofReal (x ^ 2))⁻¹ else q u * (ENNReal.ofReal x)⁻¹ :=
      Measurable.ite hD (hI2.mul_const _) (hqm.mul_const _)
    simp only [strongLawKernel]
    rw [lintegral_const_mul _ hm, ← lintegral_inter_add_sdiff _ _ hD, hJ, hDc, ← lintegral_mul_const _ hI2,
      ← lintegral_mul_const _ hqm]
    congr 2
    · exact setLIntegral_congr_fun (measurableSet_Ioo.inter hD) fun u hu => ite_eq_left hu.2
    · exact setLIntegral_congr_fun (measurableSet_Ioo.diff hD) fun u hu => ite_eq_right hu.2
  have h2 : A ≤ (ENNReal.ofReal (x ^ 2))⁻¹ * (n * (8 * I + 13 * ENNReal.ofReal x * J)) := by
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (.inl hx2) (.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h1
  have h3 : (ENNReal.ofReal (x ^ 2))⁻¹ * ENNReal.ofReal x = (ENNReal.ofReal x)⁻¹ := by
    rw [ENNReal.ofReal_pow hx.le, sq, ENNReal.mul_inv (.inl hx1) (.inl ENNReal.ofReal_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel hx1 ENNReal.ofReal_ne_top, mul_one]
  rw [hK]
  calc 2 * A ≤ 2 * ((ENNReal.ofReal (x ^ 2))⁻¹ * (n * (8 * I + 13 * ENNReal.ofReal x * J))) :=
        mul_le_mul_right h2 2
    _ = n * (16 * (I * (ENNReal.ofReal (x ^ 2))⁻¹) +
          26 * (J * ((ENNReal.ofReal (x ^ 2))⁻¹ * ENNReal.ofReal x))) := by ring
    _ ≤ n * (26 * (I * (ENNReal.ofReal (x ^ 2))⁻¹) + 26 * (J * (ENNReal.ofReal x)⁻¹)) := by
        rw [h3]
        exact mul_le_mul_right (add_le_add (mul_le_mul_left (by norm_num) _) le_rfl) _
    _ = _ := by ring

/-- **The bound for the maximum of the absolute values of the centered partial sums.** -/
theorem measure_exists_le_abs_sum_le (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hXi : ∀ i, Integrable (X i) μ)
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {x : ℝ} (hx : 0 < x) (n : ℕ) :
    μ {ω | ∃ k ≤ n, 4 * x ≤ |∑ i ∈ Finset.range k, (X i ω - ∫ ω, X i ω ∂μ)|} ≤
      ∫⁻ u in Ioo 0 1, strongLawKernel n x (mixingLength a u) (q u) := by
  have h1 := measure_le_runningMaxSum_le hq ha hXm hXi hmix hXq hx n
  have h2 := measure_le_runningMaxSum_le (X := fun i ω => -X i ω) hq ha (fun i => (hXm i).neg) (fun i => (hXi i).neg)
    (fun j i => (hmix j i).neg (𝒢.le j) ((hXm _).mono (𝒢.le _)).measurable)
    (fun k u hu => by simpa only [normQuantile, eNorm_neg] using hXq k u hu) hx n
  set K := ∫⁻ u in Ioo 0 1, strongLawKernel n x (mixingLength a u) (q u)
  have h3 : {ω | ∃ k ≤ n, 4 * x ≤ |∑ i ∈ Finset.range k, (X i ω - ∫ ω, X i ω ∂μ)|} ⊆
      {ω | 4 * x ≤ runningMaxSum (fun i => X i ω - ∫ ω, X i ω ∂μ) n} ∪
        {ω | 4 * x ≤ runningMaxSum (fun i => -X i ω - ∫ ω, -X i ω ∂μ) n} := fun ω ⟨k, hk, h⟩ => by
    rcases le_abs.1 h with h | h
    · exact .inl (h.trans (sum_le_runningMaxSum (fun i => X i ω - ∫ ω, X i ω ∂μ) hk))
    · refine .inr (h.trans (le_trans (le_of_eq ?_)
        (sum_le_runningMaxSum (fun i => -X i ω - ∫ ω, -X i ω ∂μ) hk)))
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_neg]; ring
  refine (measure_mono h3).trans ((measure_union_le _ _).trans ?_)
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [mul_add, two_mul K]
  exact add_le_add h1 h2

/-! ### Sums over blocks -/

/-- The kernel in terms of real numbers. -/
theorem strongLawKernel_ofReal {n : ℕ} {x l y : ℝ} (hx : 0 < x) (hl : 0 ≤ l) (hy : 0 ≤ y) :
    strongLawKernel n x (ENNReal.ofReal l) (ENNReal.ofReal y) =
      ENNReal.ofReal (26 * n * if l * y ≤ x then l * y ^ 2 / x ^ 2 else y / x) := by
  rw [strongLawKernel, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hl]
  simp only [ENNReal.ofReal_le_ofReal_iff hx.le]
  norm_num
  split_ifs
  · rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hl, ENNReal.ofReal_pow hy, div_eq_mul_inv]
  · rw [ENNReal.ofReal_div_of_pos hx, div_eq_mul_inv]

/-- The sum over the blocks of length `2 ^ N`, with rates. -/
theorem tsum_strongLawKernel_le {r ε : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L y : ℝ≥0∞, 1 ≤ L → ∑' N : ℕ, strongLawKernel (2 ^ N) (ε * ((2 : ℝ) ^ r⁻¹) ^ N) L y ≤
      ENNReal.ofReal C * (L ^ (r - 1) * y ^ r) := by
  have hr0 : 0 < r := by linarith
  set b : ℝ := (2 : ℝ) ^ r⁻¹ with hb
  have hb1 : 1 < b := Real.one_lt_rpow one_lt_two (inv_pos.2 hr0)
  have hb0 : 0 < b := by linarith
  have hbr : ∀ N : ℕ, (2 : ℝ) ^ N = (b ^ N) ^ r := fun N => by
    rw [hb, ← Real.rpow_natCast (2 ^ r⁻¹), ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
      mul_assoc, mul_comm (N : ℝ), ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul, Real.rpow_natCast]
  set C1 := (1 - b ^ (-(2 - r)))⁻¹ with hC1
  set C2 := (1 - b ^ (-(r - 1)))⁻¹ with hC2
  have hC10 : 0 ≤ C1 := inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)).le)
  have hC20 : 0 ≤ C2 := inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg hb1 (by linarith)).le)
  set C := 26 * ε⁻¹ ^ r * (C1 + C2) with hC
  refine ⟨C + 1, by positivity, fun L y hL => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [strongLawKernel]
  have hC' : ENNReal.ofReal (C + 1) ≠ 0 := by simpa using by positivity
  have hL0 : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
  rcases eq_or_ne L ∞ with rfl | hLt
  · rw [ENNReal.top_rpow_of_pos (by linarith), ENNReal.top_mul (by simp [hy0, hr0.le]), ENNReal.mul_top hC']
    exact le_top
  rcases eq_or_ne y ∞ with rfl | hyt
  · rw [ENNReal.top_rpow_of_pos hr0, ENNReal.mul_top (by simp [hL0, hLt]), ENNReal.mul_top hC']
    exact le_top
  obtain ⟨l, hl0, rfl⟩ : ∃ l : ℝ, 0 < l ∧ L = ENNReal.ofReal l :=
    ⟨L.toReal, ENNReal.toReal_pos hL0 hLt, (ENNReal.ofReal_toReal hLt).symm⟩
  obtain ⟨z, hz0, rfl⟩ : ∃ z : ℝ, 0 < z ∧ y = ENNReal.ofReal z :=
    ⟨y.toReal, ENNReal.toReal_pos hy0 hyt, (ENNReal.ofReal_toReal hyt).symm⟩
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hx : ∀ N : ℕ, 0 < ε * b ^ N := fun N => by positivity
  rw [Finset.sum_congr rfl fun N _ => strongLawKernel_ofReal (n := 2 ^ N) (hx N) hl0.le hz0.le,
    ← ENNReal.ofReal_sum_of_nonneg fun N _ => by split_ifs <;> positivity,
    ENNReal.ofReal_rpow_of_pos hl0, ENNReal.ofReal_rpow_of_pos hz0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set w := l * z / ε with hw
  have hw0 : 0 < w := by positivity
  have h1 : ∀ N : ℕ, 26 * ((2 ^ N : ℕ) : ℝ) * (if l * z ≤ ε * b ^ N then l * z ^ 2 / (ε * b ^ N) ^ 2
      else z / (ε * b ^ N)) = 26 * (l * z ^ 2 / ε ^ 2) * (if w ≤ b ^ N then (b ^ N) ^ (-(2 - r)) else 0) +
        26 * (z / ε) * (if b ^ N < w then (b ^ N) ^ (r - 1) else 0) := fun N => by
    have hB : 0 < b ^ N := by positivity
    have e1 : l * z ≤ ε * b ^ N ↔ w ≤ b ^ N := by rw [hw, div_le_iff₀ hε, mul_comm ε]
    push_cast
    rw [hbr]
    simp only [e1]
    by_cases h : w ≤ b ^ N
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (not_lt.2 h), mul_zero, add_zero, neg_sub,
        Real.rpow_sub hB, Real.rpow_two]
      field_simp
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (not_le.1 h), mul_zero, zero_add, Real.rpow_sub_one hB.ne']
      field_simp
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := sum_ite_rpow_neg_le hb1 (by linarith : 0 < 2 - r) hw0 n
  have h3 := sum_ite_rpow_le hb1 (by linarith : 0 < r - 1) hw0 n
  have e2 : 26 * (l * z ^ 2 / ε ^ 2) * (C1 * w ^ (-(2 - r))) = 26 * ε⁻¹ ^ r * C1 * (l ^ (r - 1) * z ^ r) := by
    rw [neg_sub, hw, Real.rpow_sub (by positivity), Real.rpow_two, Real.div_rpow (by positivity) hε.le,
      Real.mul_rpow hl0.le hz0.le, Real.rpow_sub_one hl0.ne', Real.inv_rpow hε.le]
    field_simp
  have e3 : 26 * (z / ε) * (C2 * w ^ (r - 1)) = 26 * ε⁻¹ ^ r * C2 * (l ^ (r - 1) * z ^ r) := by
    rw [hw, Real.div_rpow (by positivity) hε.le, Real.mul_rpow hl0.le hz0.le, Real.rpow_sub_one hz0.ne',
      Real.rpow_sub_one hε.ne', Real.inv_rpow hε.le]
    field_simp
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 26 * (l * z ^ 2 / ε ^ 2))
  have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 26 * (z / ε))
  rw [e2] at h4
  rw [e3] at h5
  have h6 : 0 ≤ l ^ (r - 1) * z ^ r := by positivity
  refine (add_le_add h4 h5).trans ?_
  rw [hC]
  nlinarith

theorem sum_ite_one_le {z w : ℝ} (hz : 0 < z) (hzw : z ≤ w) (n : ℕ) :
    ∑ N ∈ Finset.range n, (if z ≤ 2 ^ N ∧ 2 ^ N < w then (1 : ℝ) else 0) ≤ 1 + Real.log (w / z) / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ n, ∃ F : ℕ, ∑ N ∈ Finset.range n, (if z ≤ 2 ^ N ∧ 2 ^ N < w then (1 : ℝ) else 0) = F ∧
      (F = 0 ∨ ∃ m < n, z * 2 ^ F ≤ 2 * 2 ^ m ∧ (2 : ℝ) ^ m < w) := fun n => by
    induction n with
    | zero => exact ⟨0, by simp, .inl rfl⟩
    | succ n ih =>
      obtain ⟨F, e, h⟩ := ih
      rw [Finset.sum_range_succ, e]
      split_ifs with h1
      · refine ⟨F + 1, by push_cast; ring, .inr ⟨n, Nat.lt_succ_self n, ?_, h1.2⟩⟩
        rcases h with rfl | ⟨m, hm, h2, h3⟩
        · rw [zero_add, pow_one]; linarith [h1.1]
        · have h4 : (2 : ℝ) * 2 ^ m ≤ 2 ^ n := by
            rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two hm
          rw [pow_succ]; linarith
      · refine ⟨F, by simp, h.imp id fun ⟨m, hm, h2⟩ => ⟨m, hm.trans (Nat.lt_succ_self n), h2⟩⟩
  obtain ⟨F, e, h⟩ := key n
  have h0 : 0 ≤ Real.log (w / z) := Real.log_nonneg ((one_le_div hz).2 hzw)
  rw [e]
  rcases h with rfl | ⟨m, _, h2, h3⟩
  · simp only [Nat.cast_zero]; positivity
  · have h4 : (2 : ℝ) ^ F ≤ 2 * (w / z) := by
      rw [mul_div_assoc', le_div_iff₀ hz]; linarith
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow, Real.log_mul two_ne_zero (by have := hz.trans_le hzw; positivity)] at h5
    rw [← sub_le_iff_le_add', le_div_iff₀ hl2]
    linarith

/-- The sum over the blocks of length `2 ^ N`, with variables truncated at `2 ^ N`. -/
theorem tsum_strongLawKernel_min_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ L y : ℝ≥0∞, 1 ≤ L → ∑' N : ℕ, strongLawKernel (2 ^ N) (ε * 2 ^ N) L (min y (ENNReal.ofReal (2 ^ N))) ≤
      ENNReal.ofReal C * (oneAddLog L * y) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hle : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).2 hε1)
  set D := (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹ with hD
  have hD0 : 0 ≤ D := inv_nonneg.2 (sub_nonneg.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by simp)).le)
  set C := 26 * ε⁻¹ * (2 * D + 1 + Real.log ε⁻¹ / Real.log 2 + 1 / Real.log 2) with hC
  refine ⟨C + 1, by positivity, fun L y hL => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [strongLawKernel]
  have hC' : ENNReal.ofReal (C + 1) ≠ 0 := by simpa using by positivity
  have hL0 : L ≠ 0 := (zero_lt_one.trans_le hL).ne'
  rcases eq_or_ne L ∞ with rfl | hLt
  · rw [oneAddLog, ite_eq_left rfl, ENNReal.top_mul hy0, ENNReal.mul_top hC']
    exact le_top
  have hl1 : 1 ≤ L.toReal := by simpa using ENNReal.toReal_mono hLt hL
  rcases eq_or_ne y ∞ with rfl | hyt
  · rw [oneAddLog, ite_eq_right hLt, ENNReal.mul_top, ENNReal.mul_top hC']
    · exact le_top
    · simpa using by linarith [Real.log_nonneg hl1]
  obtain ⟨l, hl0, rfl⟩ : ∃ l : ℝ, 0 < l ∧ L = ENNReal.ofReal l :=
    ⟨L.toReal, ENNReal.toReal_pos hL0 hLt, (ENNReal.ofReal_toReal hLt).symm⟩
  obtain ⟨z, hz0, rfl⟩ : ∃ z : ℝ, 0 < z ∧ y = ENNReal.ofReal z :=
    ⟨y.toReal, ENNReal.toReal_pos hy0 hyt, (ENNReal.ofReal_toReal hyt).symm⟩
  rw [ENNReal.toReal_ofReal hl0.le] at hl1
  have hll : 0 ≤ Real.log l := Real.log_nonneg hl1
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hx : ∀ N : ℕ, 0 < ε * 2 ^ N := fun N => by positivity
  have hm : ∀ N : ℕ, 0 ≤ min z (2 ^ N) := fun N => le_min hz0.le (by positivity)
  simp only [← ENNReal.ofReal_min]
  rw [Finset.sum_congr rfl fun N _ => strongLawKernel_ofReal (n := 2 ^ N) (hx N) hl0.le (hm N),
    ← ENNReal.ofReal_sum_of_nonneg fun N _ => by have := hm N; split_ifs <;> positivity,
    oneAddLog, ite_eq_right ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hl0.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set w := l * z / ε with hw
  have hw0 : 0 < w := by positivity
  have hzw : z ≤ w := by rw [hw, le_div_iff₀ hε]; nlinarith
  have h1 : ∀ N : ℕ, 26 * ((2 ^ N : ℕ) : ℝ) * (if l * min z (2 ^ N) ≤ ε * 2 ^ N then
      l * min z (2 ^ N) ^ 2 / (ε * 2 ^ N) ^ 2 else min z (2 ^ N) / (ε * 2 ^ N)) ≤
        26 * ε⁻¹ * (if (2 : ℝ) ^ N < z then ((2 : ℝ) ^ N) ^ (1 : ℝ) else 0) +
          26 * (l * z ^ 2 / ε ^ 2) * (if w ≤ 2 ^ N then ((2 : ℝ) ^ N) ^ (-(1 : ℝ)) else 0) +
            26 * (z / ε) * (if z ≤ 2 ^ N ∧ 2 ^ N < w then 1 else 0) := fun N => by
    have hB : (0 : ℝ) < 2 ^ N := by positivity
    push_cast
    generalize (2 : ℝ) ^ N = c at hB ⊢
    rw [Real.rpow_one, Real.rpow_neg_one]
    rcases lt_or_ge c z with h | h
    · have hn : ¬(z ≤ c ∧ c < w) := fun h' => absurd h'.1 (not_le.2 h)
      rw [min_eq_right h.le, ite_eq_left h, ite_eq_right (not_le.2 (h.trans_le hzw)), ite_eq_right hn, mul_zero, mul_zero, add_zero, add_zero]
      split_ifs with h2
      · have h3 : l ≤ ε := le_of_mul_le_mul_right h2 hB
        have e : 26 * c * (l * c ^ 2 / (ε * c) ^ 2) = 26 * ε⁻¹ * c * (l / ε) := by field_simp
        rw [e]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hε).2 h3)
      · refine le_of_eq ?_; field_simp
    · have e1 : l * z ≤ ε * c ↔ w ≤ c := by rw [hw, div_le_iff₀ hε, mul_comm ε]
      rw [min_eq_left h, ite_eq_right (not_lt.2 h)]
      simp only [e1]
      by_cases h2 : w ≤ c
      · have hn : ¬(z ≤ c ∧ c < w) := fun h' => absurd h'.2 (not_lt.2 h2)
        rw [ite_eq_left h2, ite_eq_left h2, ite_eq_right hn]
        refine le_of_eq ?_; field_simp; ring
      · rw [ite_eq_right h2, ite_eq_right h2, ite_eq_left (show z ≤ c ∧ c < w from ⟨h, not_le.1 h2⟩)]
        refine le_of_eq ?_; field_simp; ring
  refine (Finset.sum_le_sum fun N _ => h1 N).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (sum_ite_rpow_le one_lt_two one_pos hz0 n)
    (by positivity : 0 ≤ 26 * ε⁻¹)
  have h3 := mul_le_mul_of_nonneg_left (sum_ite_rpow_neg_le one_lt_two one_pos hw0 n)
    (by positivity : 0 ≤ 26 * (l * z ^ 2 / ε ^ 2))
  have h4 := mul_le_mul_of_nonneg_left (sum_ite_one_le hz0 hzw n) (by positivity : 0 ≤ 26 * (z / ε))
  rw [← hD, Real.rpow_one] at h2
  rw [← hD, Real.rpow_neg_one] at h3
  have e3 : 26 * (l * z ^ 2 / ε ^ 2) * (D * w⁻¹) = 26 * ε⁻¹ * D * z := by rw [hw]; field_simp
  have e4 : Real.log (w / z) = Real.log l + Real.log ε⁻¹ := by
    rw [← Real.log_mul hl0.ne' (by positivity), hw]; congr 1; field_simp
  rw [e3] at h3
  rw [e4] at h4
  refine (add_le_add (add_le_add h2 h3) h4).trans ?_
  have h5 : 26 * ε⁻¹ * (D * z) + 26 * ε⁻¹ * D * z +
      26 * (z / ε) * (1 + (Real.log l + Real.log ε⁻¹) / Real.log 2) =
        26 * ε⁻¹ * z * (2 * D + 1 + Real.log ε⁻¹ / Real.log 2 + Real.log l * (1 / Real.log 2)) := by
    field_simp; ring
  rw [h5]
  have h6 : 0 ≤ 2 * D + 1 + Real.log ε⁻¹ / Real.log 2 := by positivity
  have h7 : 0 ≤ 1 / Real.log 2 := by positivity
  calc _ ≤ 26 * ε⁻¹ * z * ((2 * D + 1 + Real.log ε⁻¹ / Real.log 2 + 1 / Real.log 2) * (1 + Real.log l)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg h6 hll]
    _ = C * ((1 + Real.log l) * z) := by rw [hC]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ### Almost sure convergence -/

/-- Convergence along the blocks of length `2 ^ N` gives convergence. -/
theorem tendsto_div_rpow_of_dyadic {r : ℝ} (hr : 1 ≤ r) {S : ℕ → ℝ}
    (h : ∀ m : ℕ, ∀ᶠ N in atTop, ∀ k ≤ 2 ^ N, |S k| < 4 * (((m : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ r⁻¹) ^ N)) :
    Tendsto (fun n : ℕ => S n / (n : ℝ) ^ r⁻¹) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by positivity)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h m)
  refine ⟨2 ^ N0 + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by have := Nat.two_pow_pos N0; omega
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  set N := Nat.clog 2 n with hN
  have h1 : n ≤ 2 ^ N := Nat.le_pow_clog one_lt_two n
  have h2 : N0 ≤ N := by
    by_contra h3
    have := Nat.pow_le_pow_right two_pos (not_le.1 h3).le
    omega
  have h3 : (2 : ℝ) ^ N ≤ 2 * n := by
    rcases Nat.lt_or_ge 1 n with h4 | h4
    · have h5 : 2 ^ (N - 1) < n := by
        simpa using Nat.pow_pred_clog_lt_self 2 h4
      have h6 : 0 < N := Nat.clog_pos one_lt_two h4
      have h7 : 2 ^ N = 2 * 2 ^ (N - 1) := by rw [← pow_succ']; congr 1; omega
      have h8 : 2 ^ N ≤ 2 * n := by omega
      exact_mod_cast h8
    · have : n = 1 := by omega
      rw [hN, this]; simp
  have h4 : ((2 : ℝ) ^ r⁻¹) ^ N ≤ 2 * (n : ℝ) ^ r⁻¹ := by
    rw [← Real.rpow_natCast (2 ^ r⁻¹), ← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two,
      Real.rpow_natCast]
    refine (Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.2 hr0.le)).trans ?_
    rw [Real.mul_rpow zero_le_two hn0'.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2 : ℝ) ^ r⁻¹ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (inv_le_one_of_one_le₀ hr)
      _ = 2 := Real.rpow_one 2
  have h5 := hN0 N h2 n h1
  have h6 : (0 : ℝ) < (n : ℝ) ^ r⁻¹ := by positivity
  rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos h6, div_lt_iff₀ h6]
  rw [one_div] at hm
  have h7 : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h4 h7.le, mul_lt_mul_of_pos_right hm h6]

variable {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {ν : Measure Ω₀} [IsProbabilityMeasure ν] {Z : Ω₀ → ℝ}

/-- A series condition as one integral over the unit interval. -/
theorem lintegral_one_add_tsum_mul_le {g : ℝ → ℝ≥0∞} (hg : Measurable g) (w : ℕ → ℝ≥0∞) :
    ∫⁻ u in Ioo 0 1, (1 + ∑' k, w k * (Iio (2 * a k)).indicator 1 u) * g u ≤
      (∫⁻ u in Ioo 0 1, g u) + ∑' k, w k * ∫⁻ u in Ioo 0 (2 * a k), g u := by
  have hI : ∀ k, Measurable fun u => w k * (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u * g u := fun k =>
    ((measurable_one.indicator measurableSet_Iio).const_mul _).mul hg
  simp_rw [add_mul, one_mul, ← ENNReal.tsum_mul_right]
  rw [lintegral_add_left hg, lintegral_tsum fun k => (hI k).aemeasurable]
  refine add_le_add le_rfl (tsum_le_tsum fun k => ?_)
  rw [← lintegral_const_mul _ hg, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_mono fun u => ?_
  by_cases h1 : u ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem h1]
    by_cases h2 : u ∈ Iio (2 * a k)
    · rw [indicator_of_mem h2, indicator_of_mem (show u ∈ Ioo 0 (2 * a k) from ⟨h1.1, h2⟩)]; simp
    · rw [indicator_of_notMem h2]; simp
  · rw [indicator_of_notMem h1]; exact zero_le

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
/-- A variable dominates the quantile functions of the sequence if it dominates the tails. -/
theorem normQuantile_le_of_tail_le (hdom : ∀ k t, μ {ω | t < ‖X k ω‖ₑ} ≤ ν {ω | t < ‖Z ω‖ₑ}) (k : ℕ) (u : ℝ) :
    normQuantile μ (X k) u ≤ normQuantile ν Z u :=
  sInf_le_sInf fun t ht => (hdom k t).trans ht

theorem integrable_of_tail_le (hXm : ∀ i, StronglyMeasurable (X i)) (hZ : Integrable Z ν)
    (hdom : ∀ k t, μ {ω | t < ‖X k ω‖ₑ} ≤ ν {ω | t < ‖Z ω‖ₑ}) (k : ℕ) : Integrable (X k) μ := by
  refine ⟨(hXm k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_eq_lintegral_tailQuantile (hXm k).aestronglyMeasurable.eNorm]
  refine (lintegral_mono fun u => normQuantile_le_of_tail_le hdom k u).trans_lt ?_
  rw [← lintegral_eq_lintegral_tailQuantile hZ.aestronglyMeasurable.eNorm]
  exact hZ.2

/-- **The strong law of large numbers with rates under mixing** (Rio 1995), after Marcinkiewicz and
Zygmund. The variables are dominated by a variable `Z` with a moment of order `r ∈ (1, 2)`, and
`∑ₖ (k + 1) ^ (r - 2) ∫_{(0, 2 a k)} Q_Z ^ r < ∞`. No stationarity is assumed. -/
theorem tendsto_sum_div_rpow_of_mixing {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hdom : ∀ k t, μ {ω | t < ‖X k ω‖ₑ} ≤ ν {ω | t < ‖Z ω‖ₑ}) (hZ : MemLp Z (ENNReal.ofReal r) ν)
    (hs : ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ (r - 2)) *
      ∫⁻ u in Ioo 0 (2 * a k), normQuantile ν Z u ^ r ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (X i ω - ∫ ω, X i ω ∂μ)) / (n : ℝ) ^ r⁻¹)
      atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have hq : IsQuantileBound (normQuantile ν Z) := isQuantileBound_tailQuantile ν _
  have hZ1 : Integrable Z ν := hZ.integrable (by simpa using hr1.le)
  have hXi := integrable_of_tail_le (fun i => (hXm i).mono (𝒢.le i)) hZ1 hdom
  have hqm : Measurable fun u => normQuantile ν Z u ^ r := by fun_prop
  -- the integral that controls the blocks
  have hG : ∫⁻ u in Ioo 0 1, mixingLength a u ^ (r - 1) * normQuantile ν Z u ^ r ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono fun u => mul_le_mul_left
      (mixingLength_rpow_le ha u (sub_pos.2 hr1) (by linarith)) _).trans (lintegral_one_add_tsum_mul_le hqm _))
    refine ENNReal.add_ne_top.2 ⟨?_, by simpa only [sub_sub, one_add_one_eq_two] using hs⟩
    refine ne_top_of_le_ne_top ?_ (lintegral_normQuantile_rpow_le hZ.aestronglyMeasurable hr0 1)
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hr0) ENNReal.ofReal_ne_top
      hZ.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hr0.le] at this
    exact this.ne
  have key : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ N in atTop, ∀ k ≤ 2 ^ N, |∑ i ∈ Finset.range k, (X i ω - ∫ ω, X i ω ∂μ)| <
      4 * (((m : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ r⁻¹) ^ N) := fun m => by
    have hε : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨C, _, hC⟩ := tsum_strongLawKernel_le hr1 hr2 hε
    have h1 : ∑' N : ℕ, μ {ω | ∃ k ≤ 2 ^ N, 4 * (((m : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ r⁻¹) ^ N) ≤
        |∑ i ∈ Finset.range k, (X i ω - ∫ ω, X i ω ∂μ)|} ≠ ∞ := by
      have hm : ∀ N : ℕ, Measurable fun u => strongLawKernel (2 ^ N) (((m : ℝ) + 1)⁻¹ * ((2 : ℝ) ^ r⁻¹) ^ N)
          (mixingLength a u) (normQuantile ν Z u) := fun N => by
        exact measurable_strongLawKernel hq.antitone.measurable _ _
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal C * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (r - 1) *
        normQuantile ν Z u ^ r) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG) ((tsum_le_tsum fun N =>
        measure_exists_le_abs_sum_le hq ha hXm hXi hmix (fun k u _ => normQuantile_le_of_tail_le hdom k u)
          (by positivity) (2 ^ N)).trans ?_)
      rw [← lintegral_tsum fun N => (hm N).aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun u => hC _ _ (one_le_mixingLength a u)
    filter_upwards [ae_eventually_notMem h1] with ω hω
    filter_upwards [hω] with N hN k hk
    exact not_le.1 fun h => hN ⟨k, hk, h⟩
  filter_upwards [ae_all_iff.2 key] with ω hω
  exact tendsto_div_rpow_of_dyadic hr1.le hω

/-- **The strong law of large numbers under mixing** (Rio 1995). The variables are dominated by an
integrable variable `Z`, and `∑ₖ (k + 1)⁻¹ ∫_{(0, 2 a k)} Q_Z < ∞`. No stationarity is assumed. For bounded
variables the condition is `∑ₖ a k / (k + 1) < ∞`. -/
theorem tendsto_sum_div_of_mixing (ha : Antitone a) (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i))
    (hdom : ∀ k t, μ {ω | t < ‖X k ω‖ₑ} ≤ ν {ω | t < ‖Z ω‖ₑ}) (hZ : Integrable Z ν)
    (hs : ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1)⁻¹) * ∫⁻ u in Ioo 0 (2 * a k), normQuantile ν Z u ≠ ∞) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (X i ω - ∫ ω, X i ω ∂μ)) / n) atTop (𝓝 0) := by
  have hq : IsQuantileBound (normQuantile ν Z) := isQuantileBound_tailQuantile ν _
  have hXm' : ∀ i, StronglyMeasurable (X i) := fun i => (hXm i).mono (𝒢.le i)
  have hXi := integrable_of_tail_le hXm' hZ hdom
  have hqm : Measurable (normQuantile ν Z) := hq.antitone.measurable
  have hZq : ∫⁻ u in Ioo 0 1, normQuantile ν Z u = ∫⁻ ω, ‖Z ω‖ₑ ∂ν :=
    (lintegral_eq_lintegral_tailQuantile hZ.aestronglyMeasurable.eNorm).symm
  have hZt : ∫⁻ ω, ‖Z ω‖ₑ ∂ν ≠ ∞ := hZ.2.ne
  -- the integral that controls the blocks
  have hG : ∫⁻ u in Ioo 0 1, oneAddLog (mixingLength a u) * normQuantile ν Z u ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ ((lintegral_mono fun u => mul_le_mul_left
      (oneAddLog_mixingLength_le ha u) _).trans (lintegral_one_add_tsum_mul_le hqm _))
    exact ENNReal.add_ne_top.2 ⟨by rwa [hZq], hs⟩
  have hc0 : ∀ N : ℕ, (0 : ℝ) ≤ 2 ^ N := fun N => by positivity
  -- eventually the truncated variables agree with the original ones on the block
  have hB : ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ∀ i < 2 ^ N, |X i ω| ≤ 2 ^ N := by
    set D := (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹
    have h1 : ∑' N : ℕ, μ {ω | ∃ i < 2 ^ N, 2 ^ N < |X i ω|} ≠ ∞ := by
      have hm : ∀ N : ℕ, NullMeasurableSet {ω | ENNReal.ofReal (2 ^ N) < ‖Z ω‖ₑ} ν := fun N =>
        nullMeasurableSet_lt aemeasurable_const hZ.aestronglyMeasurable.eNorm
      have h2 : ∀ N : ℕ, μ {ω | ∃ i < 2 ^ N, 2 ^ N < |X i ω|} ≤
          ENNReal.ofReal (2 ^ N) * ν {ω | ENNReal.ofReal (2 ^ N) < ‖Z ω‖ₑ} := fun N => by
        have e : {ω | ∃ i < 2 ^ N, 2 ^ N < |X i ω|} ⊆
            ⋃ i ∈ Finset.range (2 ^ N), {ω | ENNReal.ofReal (2 ^ N) < ‖X i ω‖ₑ} := fun ω ⟨i, hi, h⟩ => by
          refine mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, ?_⟩
          rw [mem_ofPred_eq, ← ofReal_norm]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hc0 N)).2 h
        refine (measure_mono e).trans ((measure_biUnion_finset_le _ _).trans
          ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hdom i _).trans (le_of_eq ?_)))
        rw [Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_pow zero_le_two]
        simp
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal D * ∫⁻ ω, ‖Z ω‖ₑ ∂ν)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZt) ((tsum_le_tsum h2).trans ?_)
      have h3 : ∀ N : ℕ, ENNReal.ofReal (2 ^ N) * ν {ω | ENNReal.ofReal (2 ^ N) < ‖Z ω‖ₑ} =
          ∫⁻ ω, ENNReal.ofReal (2 ^ N) * {ω | ENNReal.ofReal (2 ^ N) < ‖Z ω‖ₑ}.indicator 1 ω ∂ν := fun N => by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one₀ (hm N)]
      have h4 : ∀ N : ℕ, AEMeasurable (fun ω => ENNReal.ofReal (2 ^ N) *
          {ω | ENNReal.ofReal (2 ^ N) < ‖Z ω‖ₑ}.indicator (1 : Ω₀ → ℝ≥0∞) ω) ν := fun N =>
        (AEMeasurable.indicator₀ (f := (1 : Ω₀ → ℝ≥0∞)) aemeasurable_const (hm N)).const_mul _
      simp_rw [h3]
      rw [← lintegral_tsum h4,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ENNReal.tsum_le_of_sum_range_le fun n => ?_
      rcases eq_or_ne (Z ω) 0 with h0 | h0
      · simp [h0]
      · have h4 := sum_ite_rpow_le one_lt_two one_pos (norm_pos_iff.2 h0) n
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.2 (sub_nonneg.2
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by simp)).le))]
        simp only [Real.rpow_one] at h4
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h4)
        rw [ENNReal.ofReal_sum_of_nonneg fun N _ => by split_ifs <;> positivity]
        refine Finset.sum_congr rfl fun N _ => ?_
        have e : ω ∈ {ω | ENNReal.ofReal (2 ^ N) < ‖Z ω‖ₑ} ↔ (2 : ℝ) ^ N < ‖Z ω‖ := by
          rw [mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hc0 N)]
        by_cases h5 : (2 : ℝ) ^ N < ‖Z ω‖
        · rw [ite_eq_left h5, indicator_of_mem (e.2 h5)]; simp
        · rw [ite_eq_right h5, indicator_of_notMem (mt e.1 h5)]; simp
    filter_upwards [ae_eventually_notMem h1] with ω hω
    filter_upwards [hω] with N hN i hi
    exact not_lt.1 fun h => hN ⟨i, hi, h⟩
  -- the means of the truncated variables
  have hδ : Tendsto (fun N : ℕ => ∫⁻ u in Ioo 0 1, (normQuantile ν Z u - ENNReal.ofReal (2 ^ N))) atTop (𝓝 0) := by
    have h1 : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), normQuantile ν Z u < ∞ :=
      ae_lt_top hqm (by rwa [hZq])
    have h2 := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Ioo (0 : ℝ) 1))
      (F := fun (N : ℕ) u => normQuantile ν Z u - ENNReal.ofReal (2 ^ N)) (f := fun _ => 0) (normQuantile ν Z)
      (fun N => hqm.sub_const _) (fun N => .of_forall fun u => tsub_le_self) (by rwa [hZq]) ?_
    · simpa using h2
    · filter_upwards [h1] with u hu
      refine tendsto_const_nhds.congr' ?_
      have h3 : Tendsto (fun N : ℕ => (2 : ℝ) ^ N) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
      filter_upwards [h3.eventually_ge_atTop (normQuantile ν Z u).toReal] with N hN
      refine (tsub_eq_zero_of_le ?_).symm
      rw [← ENNReal.ofReal_toReal hu.ne]
      exact ENNReal.ofReal_le_ofReal hN
  have hcm : ∀ (N : ℕ) i, StronglyMeasurable[𝒢 i] fun ω => clipAt (2 ^ N) (X i ω) := fun N i =>
    ((measurable_clipAt _).comp (hXm i).measurable).stronglyMeasurable
  have hci : ∀ (N : ℕ) i, Integrable (fun ω => clipAt (2 ^ N) (X i ω)) μ := fun N i =>
    Integrable.of_bound ((hcm N i).mono (𝒢.le i)).aestronglyMeasurable (2 ^ N) (.of_forall fun ω =>
      (abs_clipAt_le (hc0 N) _).trans (min_le_right _ _))
  have hmean : ∀ (N : ℕ) i, ENNReal.ofReal |∫ ω, clipAt (2 ^ N) (X i ω) ∂μ - ∫ ω, X i ω ∂μ| ≤
      ∫⁻ u in Ioo 0 1, (normQuantile ν Z u - ENNReal.ofReal (2 ^ N)) := fun N i => by
    rw [abs_sub_comm, ← integral_sub (hXi i) (hci N i), ← Real.norm_eq_abs, ofReal_norm]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have h1 : ∀ ω, ‖X i ω - clipAt (2 ^ N) (X i ω)‖ₑ ≤ ‖X i ω‖ₑ - ENNReal.ofReal (2 ^ N) := fun ω => by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_sub _ (hc0 N)]
      refine (ENNReal.ofReal_le_ofReal (abs_sub_clipAt_le (hc0 N) _)).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs]
      rcases le_total (|X i ω| - 2 ^ N) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      · rw [max_eq_left h]
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_eq_lintegral_tailQuantile ((hXm' i).aestronglyMeasurable.eNorm.sub_const _)]
    exact lintegral_mono fun u => (tailQuantile_sub_const_le _ _ u).trans
      (tsub_le_tsub_right (normQuantile_le_of_tail_le hdom i u) _)
  have key : ∀ m : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in atTop, ∀ k ≤ 2 ^ N,
      |∑ i ∈ Finset.range k, (clipAt (2 ^ N) (X i ω) - ∫ ω, clipAt (2 ^ N) (X i ω) ∂μ)| <
        4 * (((m : ℝ) + 1)⁻¹ * 2 ^ N) := fun m => by
    have hε : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
    have hε1 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
    obtain ⟨C, _, hC⟩ := tsum_strongLawKernel_min_le hε hε1
    have h1 : ∑' N : ℕ, μ {ω | ∃ k ≤ 2 ^ N, 4 * (((m : ℝ) + 1)⁻¹ * 2 ^ N) ≤
        |∑ i ∈ Finset.range k, (clipAt (2 ^ N) (X i ω) - ∫ ω, clipAt (2 ^ N) (X i ω) ∂μ)|} ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal C * ∫⁻ u in Ioo 0 1, oneAddLog (mixingLength a u) *
        normQuantile ν Z u) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG) ((tsum_le_tsum fun N =>
          measure_exists_le_abs_sum_le (hq.min_const (ENNReal.ofReal (2 ^ N))) ha (hcm N) (hci N)
            (fun j i => (hmix j i).clip _ _) (fun k u _ => (normQuantile_clipAt_le (hc0 N) u).trans
              (min_le_min (normQuantile_le_of_tail_le hdom k u) le_rfl)) (by positivity) (2 ^ N)).trans ?_)
      rw [← lintegral_tsum fun N => (measurable_strongLawKernel (hqm.min measurable_const) _ _).aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun u => hC _ _ (one_le_mixingLength a u)
    filter_upwards [ae_eventually_notMem h1] with ω hω
    filter_upwards [hω] with N hN k hk
    exact not_le.1 fun h => hN ⟨k, hk, h⟩
  filter_upwards [ae_all_iff.2 key, hB] with ω hω hωB
  have h1 := tendsto_div_rpow_of_dyadic (r := 1) le_rfl
    (S := fun n => ∑ i ∈ Finset.range n, (X i ω - ∫ ω, X i ω ∂μ)) fun m => ?_
  · simpa using h1
  have hε : 0 < ((m : ℝ) + 1)⁻¹ := by positivity
  filter_upwards [hω (2 * m + 1), hωB, (tendsto_order.1 hδ).2 _ (ENNReal.ofReal_pos.2 hε)] with N h2 h3 h4 k hk
  have h5 : ∑ i ∈ Finset.range k, (X i ω - ∫ ω, X i ω ∂μ) =
      ∑ i ∈ Finset.range k, (clipAt (2 ^ N) (X i ω) - ∫ ω, clipAt (2 ^ N) (X i ω) ∂μ) +
        ∑ i ∈ Finset.range k, (∫ ω, clipAt (2 ^ N) (X i ω) ∂μ - ∫ ω, X i ω ∂μ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h6 := abs_le.1 (h3 i ((Finset.mem_range.1 hi).trans_le hk))
    have h7 : clipAt (2 ^ N) (X i ω) = X i ω := by
      rw [clipAt, min_eq_right h6.2, max_eq_right h6.1]
    rw [h7]; ring
  have h6 : |∑ i ∈ Finset.range k, (∫ ω, clipAt (2 ^ N) (X i ω) ∂μ - ∫ ω, X i ω ∂μ)| ≤ 2 ^ N * ((m : ℝ) + 1)⁻¹ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (((m : ℝ) + 1)⁻¹) fun i _ => ?_).trans ?_)
    · exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 ((hmean N i).trans h4.le)
    · rw [Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε.le
  have h7 := h2 k hk
  have h8 : (((2 * m + 1 : ℕ) : ℝ) + 1)⁻¹ = ((m : ℝ) + 1)⁻¹ / 2 := by push_cast; field_simp; ring
  rw [h8] at h7
  change |∑ i ∈ Finset.range k, (X i ω - ∫ ω, X i ω ∂μ)| < _
  rw [h5, inv_one, Real.rpow_one]
  have h9 : 0 < ((m : ℝ) + 1)⁻¹ * 2 ^ N := by positivity
  refine (abs_add_le _ _).trans_lt ?_
  linarith

end StrongMixing
