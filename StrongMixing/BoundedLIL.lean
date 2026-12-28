/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Moments
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The bounded law of the iterated logarithm under strong mixing

Under the condition of the central limit theorem, `∫ mixingLength q² < ∞`, the partial sums are almost surely of
order `√(n log log n)`. This is Rio (2017, Theorem 6.4) without stationarity. The constant is
not optimal.

## Main results

* `ae_eventually_abs_sum_le_of_mixing`: the bound with a constant times the variance bound.
* `exists_ae_eventually_abs_sum_le_of_mixing`: the bound in terms of the mixing rates and the tails only.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace StrongMixing

/-- The sum of the terms below a level of a sequence that grows at least geometrically. -/
theorem tsum_indicator_lt_le {w : ℕ → ℝ} {ρ : ℝ} (hρ : 1 < ρ) (hw : ∀ N, 0 ≤ w N)
    (hgrow : ∀ N, ρ * w N ≤ w (N + 1)) (y : ℝ≥0∞) :
    ∑' N, {N | ENNReal.ofReal (w N) < y}.indicator (fun N => ENNReal.ofReal (w N)) N ≤
      ENNReal.ofReal (ρ / (ρ - 1)) * y := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hsum : ∀ m, ∑ N ∈ Finset.range (m + 1), w N ≤ ρ / (ρ - 1) * w m := fun m => by
    induction m with
    | zero =>
      rw [zero_add, Finset.sum_range_one]
      exact le_mul_of_one_le_left (hw 0) ((one_le_div hρ1).2 (by linarith))
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 : ρ / (ρ - 1) * w m ≤ 1 / (ρ - 1) * w (m + 1) := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right (hgrow m) hρ1.le
      have h2 : ρ / (ρ - 1) * w (m + 1) = 1 / (ρ - 1) * w (m + 1) + w (m + 1) := by field_simp; ring
      linarith
  refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : ENNReal.ofReal (w m) < y
    · refine (Finset.sum_le_sum fun N _ => indicator_le_self _ _ N).trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun N _ => hw N]
      refine (ENNReal.ofReal_le_ofReal (hsum m)).trans ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul' le_rfl h.le
    · rw [Finset.sum_range_succ, indicator_of_notMem (s := {N | ENNReal.ofReal (w N) < y}) h, add_zero]
      exact ih

/-- The number of terms in the exponent at the scale `2 ^ N`. -/
noncomputable def lilMomentOrder (N : ℕ) : ℝ := 4 + 2 * Real.log (N + 1)

theorem four_le_lilMomentOrder (N : ℕ) : 4 ≤ lilMomentOrder N := by
  have : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  rw [lilMomentOrder]; linarith

theorem lilMomentOrder_succ_le (N : ℕ) : lilMomentOrder (N + 1) ≤ 3 / 2 * lilMomentOrder N := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.log ((N + 1 : ℕ) + 1) ≤ Real.log 2 + Real.log (N + 1) := by
    rw [← Real.log_mul two_ne_zero (by linarith)]
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h3 := four_le_lilMomentOrder N
  unfold lilMomentOrder at h3 ⊢
  linarith

theorem eventually_lil_scale_le {V : ℝ} (hV : 0 < V) : ∀ᶠ n : ℕ in atTop,
    4 * √(7 * lilMomentOrder (Nat.log 2 n + 1) * (2 ^ (Nat.log 2 n + 1) * V)) ≤
      22 * √(V * n * Real.log (Real.log n)) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop 4, (Real.tendsto_log_atTop.comp hl).eventually_ge_atTop 40,
    eventually_ge_atTop 1] with n h1 h2 hn
  have h2' : 40 ≤ Real.log (Real.log n) := h2
  set ℓ := Real.log (Real.log n) with hℓ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ 2 * n := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)) zero_le_two
  have h4 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
  have h5 : ((Nat.log 2 n + 1 : ℕ) : ℝ) + 1 ≤ 2 * Real.log n := by
    push_cast
    have := Real.log_two_gt_d9
    have h6 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
    nlinarith
  have h6 : lilMomentOrder (Nat.log 2 n + 1) ≤ 6 + 2 * ℓ := by
    have h7 : Real.log (((Nat.log 2 n + 1 : ℕ) : ℝ) + 1) ≤ Real.log 2 + ℓ := by
      rw [hℓ, ← Real.log_mul two_ne_zero (by linarith)]
      exact Real.log_le_log (by positivity) h5
    have := Real.log_two_lt_d9
    rw [lilMomentOrder]; linarith
  have h7 : 16 * (7 * lilMomentOrder (Nat.log 2 n + 1) * (2 ^ (Nat.log 2 n + 1) * V)) ≤ 484 * (V * n * ℓ) := by
    have h8 : lilMomentOrder (Nat.log 2 n + 1) * (2 : ℝ) ^ (Nat.log 2 n + 1) ≤ (6 + 2 * ℓ) * (2 * n) :=
      mul_le_mul h6 h3 (by positivity) (by linarith)
    have h9 : 112 * ((6 + 2 * ℓ) * 2) ≤ 484 * ℓ := by linarith
    have h10 : 0 ≤ lilMomentOrder (Nat.log 2 n + 1) := by linarith [four_le_lilMomentOrder (Nat.log 2 n + 1)]
    calc _ = 112 * (lilMomentOrder (Nat.log 2 n + 1) * (2 : ℝ) ^ (Nat.log 2 n + 1)) * V := by ring
      _ ≤ 112 * ((6 + 2 * ℓ) * (2 * n)) * V := by gcongr
      _ = 112 * ((6 + 2 * ℓ) * 2) * (n * V) := by ring
      _ ≤ 484 * ℓ * (n * V) := by gcongr
      _ = _ := by ring
  have h8 := Real.sqrt_le_sqrt h7
  have h9 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h10 : √(484 : ℝ) = 22 := by rw [show (484 : ℝ) = 22 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [Real.sqrt_mul (show (0 : ℝ) ≤ 16 by norm_num), Real.sqrt_mul (show (0 : ℝ) ≤ 484 by norm_num), h9, h10]
    at h8

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {q : ℝ → ℝ≥0∞}

/-- **Bounded law of the iterated logarithm under strong mixing.** -/
theorem ae_eventually_abs_sum_le_of_mixing (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u)
    (hI : ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2 ≠ ∞) {V : ℝ} (hV : 0 < V)
    (hVn : ∀ n : ℕ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ| ≤ n * V) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, |∑ i ∈ Finset.range n, X i ω| ≤ 22 * √(V * n * Real.log (Real.log n)) := by
  have hqm := hq.antitone.measurable
  have hLm : Measurable (mixingLength a) := (antitone_mixingLength a).measurable
  set r := lilMomentOrder with hr
  have hr4 : ∀ N, 4 ≤ r N := four_le_lilMomentOrder
  have hr0 : ∀ N, 0 < r N := fun N => by linarith [hr4 N]
  set x : ℕ → ℝ := fun N => √(7 * r N * (2 ^ N * V)) with hx
  have hx0 : ∀ N, 0 < x N := fun N => Real.sqrt_pos.2 (by have := hr0 N; positivity)
  have hx2 : ∀ N, x N ^ 2 = 7 * r N * (2 ^ N * V) := fun N => Real.sq_sqrt (by have := hr0 N; positivity)
  set w : ℕ → ℝ := fun N => x N / r N with hw
  have hw0 : ∀ N, 0 ≤ w N := fun N => (div_pos (hx0 N) (hr0 N)).le
  have hw2 : ∀ N, w N ^ 2 = 7 * (2 ^ N * V) / r N := fun N => by
    have := (hr0 N).ne'
    rw [hw]; simp only [div_pow]; rw [hx2]; field_simp
  have hgrow : ∀ N, 8 / 7 * w N ≤ w (N + 1) := fun N => by
    refine le_of_sq_le_sq ?_ (hw0 _)
    rw [mul_pow, hw2, hw2, ← mul_div_assoc, div_le_div_iff₀ (hr0 N) (hr0 (N + 1)), pow_succ]
    have h1 := lilMomentOrder_succ_le N
    have h2 := hr0 N
    have h3 : (0 : ℝ) < 2 ^ N * V := by positivity
    calc (8 / 7 : ℝ) ^ 2 * (7 * (2 ^ N * V)) * r (N + 1)
        ≤ (8 / 7 : ℝ) ^ 2 * (7 * (2 ^ N * V)) * (3 / 2 * r N) := by gcongr
      _ ≤ 7 * (2 ^ N * 2 * V) * r N := by nlinarith [mul_pos h3 h2]
  -- the probabilities at the dyadic scales
  have hprob : ∀ N, μ {ω | ∃ k ≤ 2 ^ N, 4 * x N ≤ |∑ i ∈ Finset.range k, X i ω|} ≤
      ENNReal.ofReal (4 * (((N : ℝ) + 1) ^ 2)⁻¹) + ENNReal.ofReal (4 / (7 * V)) *
        ∫⁻ u in Ioo 0 1, {N | ENNReal.ofReal (w N) < mixingLength a u * q u}.indicator
          (fun N => ENNReal.ofReal (w N)) N * q u := fun N => by
    have h1 := measure_exists_le_abs_sum_le_fukNagaev (n := 2 ^ N) (v := 2 ^ N * V) (x := x N) (r := r N) hq ha hXm
      hX2 hX0 hmix hXq (hx0 N) (by linarith [hr4 N]) (by positivity) (by simpa using hVn (2 ^ N))
    refine h1.trans (add_le_add ?_ (le_of_eq ?_))
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      have hN : (0 : ℝ) < N + 1 := by positivity
      have h2 : x N ^ 2 / (r N * (2 ^ N * V)) = 7 := by
        have := (hr0 N).ne'
        rw [hx2]; field_simp
      have h3 : 2 ≤ Real.log 8 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_gt_d9]
      rw [h2, show (1 : ℝ) + 7 = 8 by norm_num, Real.rpow_def_of_pos (by norm_num), ← Real.exp_log (pow_pos hN 2),
        ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
      have h4 : r N = 4 + 2 * Real.log (N + 1) := rfl
      have h5 : 0 ≤ Real.log ((N : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
      push_cast
      nlinarith [hr0 N]
    · have hm : MeasurableSet {u | ENNReal.ofReal (x N / r N) < mixingLength a u * q u} :=
        measurableSet_lt measurable_const (hLm.mul hqm)
      rw [inter_comm, ← Measure.restrict_restrict hm, ← lintegral_indicator hm]
      have h2 : ∀ u, {N | ENNReal.ofReal (w N) < mixingLength a u * q u}.indicator
          (fun N => ENNReal.ofReal (w N)) N * q u = ENNReal.ofReal (w N) *
            {u | ENNReal.ofReal (x N / r N) < mixingLength a u * q u}.indicator q u := fun u => by
        simp only [Set.indicator, mem_ofPred_eq, hw]
        split_ifs <;> simp
      simp_rw [h2]
      rw [lintegral_const_mul _ (hqm.indicator hm), ← mul_assoc, ← mul_assoc]
      congr 1
      have h3 : ((2 ^ N : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 ^ N) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      rw [h3, ← ENNReal.ofReal_mul (by have := hx0 N; positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have h4 := hx2 N
      have h5 := (hx0 N).ne'
      have h6 := (hr0 N).ne'
      simp only [hw]
      field_simp
      linarith
  have hsum : ∑' N, μ {ω | ∃ k ≤ 2 ^ N, 4 * x N ≤ |∑ i ∈ Finset.range k, X i ω|} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hprob)
    rw [tsum_add]
    refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
    · have h1 : Summable fun N : ℕ => 4 * (((N : ℝ) + 1) ^ 2)⁻¹ := by
        have h2 := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 (one_lt_two))
        refine Summable.mul_left 4 ?_
        simpa using h2
      exact h1.tsum_ofReal_ne_top
    · rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
      have hm : ∀ N, Measurable fun u => {N | ENNReal.ofReal (w N) < mixingLength a u * q u}.indicator
          (fun N => ENNReal.ofReal (w N)) N * q u := fun N => by
        have hs : MeasurableSet {u | ENNReal.ofReal (w N) < mixingLength a u * q u} :=
          measurableSet_lt measurable_const (hLm.mul hqm)
        exact ((measurable_const (a := ENNReal.ofReal (w N))).indicator hs).mul hqm
      rw [← lintegral_tsum fun N => (hm N).aemeasurable]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 8 / 7 / (8 / 7 - 1))) hI) ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun u => ?_
      rw [ENNReal.tsum_mul_right]
      refine (mul_le_mul' (tsum_indicator_lt_le (by norm_num) hw0 hgrow _) le_rfl).trans (le_of_eq ?_)
      ring
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  have hN : Tendsto (fun n : ℕ => Nat.log 2 n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_atTop_atTop.2 fun b => ⟨2 ^ b, fun n hn =>
      (Nat.log_pow one_lt_two b).symm.le.trans (Nat.log_mono_right hn)⟩)
  filter_upwards [hN.eventually hω, eventually_lil_scale_le hV] with n h1 h2
  simp only [not_exists, not_and, not_le] at h1
  exact (h1 n (Nat.lt_pow_succ_log_self one_lt_two n).le).le.trans h2

/-- The partial sums are almost surely of order `√(n log log n)` under the condition on the mixing rates and
the tails of the central limit theorem. -/
theorem exists_ae_eventually_abs_sum_le_of_mixing (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u)
    (hI : ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2 ≠ ∞) :
    ∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * Real.log (Real.log n)) := by
  set I := (∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2).toReal with hIdef
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  have hV : 0 < 4 * I + 1 := by positivity
  refine ⟨22 * √(4 * I + 1), ?_⟩
  have h := ae_eventually_abs_sum_le_of_mixing hq ha hXm hX2 hX0 hmix hXq hI hV fun n => by
    have h1 := sum_sum_ofReal_abs_covariance_le hq (fun i => ((hXm i).mono (𝒢.le i)).measurable) hX2 hX0
      (tailMixingLE_of_sequenceFutureSigmaAlgebra hXm hmix) hXq n
    have h2 : ENNReal.ofReal (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ|) ≤
        ENNReal.ofReal (4 * (n * I)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_toReal hI,
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
      exact ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  filter_upwards [h] with ω hω
  filter_upwards [hω] with n hn
  refine hn.trans (le_of_eq ?_)
  rw [mul_assoc (4 * I + 1), Real.sqrt_mul hV.le, mul_assoc]

end StrongMixing
