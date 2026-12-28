/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.IteratedLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Martingale.BorelCantelli

/-!
# The law of the iterated logarithm: lower bounds

Let `X` be martingale differences with conditional variance process `V`, and suppose that
`|X j| ≤ B j`, where `B j` is known at time `j` and `B j ² log log V (j + 1) / V (j + 1) → 0`.
Then `limsup S n / √(2 V n log log V n) ≥ 1` almost surely on `V n → ∞`.

The usual proof estimates conditional probabilities from below in blocks and applies the
conditional Borel–Cantelli lemma at stopping times. The proof here uses one submartingale instead.
With `r k = 2 ^ (-k)`, let `M k n = exp (r k S n - (1 - 2 γ) r k ² V n / 2)`, started at time `k` and
frozen when `r k B j` first exceeds `γ`. Each `M k` is a submartingale, and so is
`U n = ∑_{k<n} (M k n - 1) / (k + 1)`. If `S n ≤ (1 - 4 γ) √(2 V n log log V n)` for all large `n`,
then `U n → -∞`, because `M k n` is negligible for the indices `k` with `r k ² V n ≫ 1`, and
`∑ 1 / (k + 1) = ∞`. But a submartingale with bounded increments that is bounded above converges.

## Main statements

* `ae_frequently_lt_iteratedLog`: the lower bound.
* `ae_limsup_iteratedLog_eq_one`: the law of the iterated logarithm.
* `ae_limsup_iteratedLog_eq_one_of_abs_le`: bounded increments.

## References

* W. F. Stout (1970), *A martingale analogue of Kolmogorov's law of the iterated logarithm*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 15. There `B n = α n √(V (n + 1) / log log V (n + 1))`
  with `α n → 0`.
* P. Hall and C. C. Heyde (1980), *Martingale Limit Theory and Its Application*, Chapter 4.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

/-! ### The deterministic part -/

section Pathwise

open Classical in
/-- The exponent of index `k` at time `n`: increments count from time `k` until `2 ^ (-k) b i`
first exceeds `γ`. -/
private noncomputable def lilExp (γ : ℝ) (x q b : ℕ → ℝ) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, if k ≤ j ∧ ∀ i ≤ j, k ≤ i → (1 / 2) ^ k * b i ≤ γ then
    (1 / 2) ^ k * x j - (1 - 2 * γ) * ((1 / 2) ^ k) ^ 2 * q j / 2 else 0

/-- The test process. -/
private noncomputable def lilTest (γ : ℝ) (x q b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (Real.exp (lilExp γ x q b k n) - 1) / (k + 1)

open Classical in
/-- A bound, known at time `j`, for the increment of the test process. -/
private noncomputable def lilBound (γ : ℝ) (x q b : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), if k ≤ j ∧ ∀ i ≤ j, k ≤ i → (1 / 2) ^ k * b i ≤ γ then
    Real.exp (lilExp γ x q b k j) * ((1 / 2) ^ k * b j) / (k + 1) else 0

variable {γ : ℝ} {x q b : ℕ → ℝ}

private theorem lilExp_self (k : ℕ) : lilExp γ x q b k k = 0 :=
  Finset.sum_eq_zero fun j hj => ite_eq_right fun h => by
    have := Finset.mem_range.1 hj
    omega

private theorem lilExp_eq {k n : ℕ} (hkn : k ≤ n)
    (h : ∀ j < n, k ≤ j → (1 / 2) ^ k * b j ≤ γ) :
    lilExp γ x q b k n = (1 / 2) ^ k * (∑ j ∈ Finset.range n, x j - ∑ j ∈ Finset.range k, x j) -
      (1 - 2 * γ) * ((1 / 2) ^ k) ^ 2 *
        (∑ j ∈ Finset.range n, q j - ∑ j ∈ Finset.range k, q j) / 2 := by
  induction n, hkn using Nat.le_induction with
  | base => rw [lilExp_self]; ring
  | succ n hn ih =>
    have h1 := ih fun j hj => h j (hj.trans n.lt_succ_self)
    rw [lilExp, Finset.sum_range_succ, ← lilExp, h1, ite_eq_left ⟨hn, fun i hi hk =>
      h i (Nat.lt_succ_iff.2 hi) hk⟩, Finset.sum_range_succ x n, Finset.sum_range_succ q n]
    ring

/-- The exponent is frozen at some time `T`. -/
private theorem exists_lilExp_freeze {k n : ℕ} (hkn : k ≤ n) :
    ∃ T, k ≤ T ∧ T ≤ n ∧ lilExp γ x q b k n = lilExp γ x q b k T ∧
      (∀ j < T, k ≤ j → (1 / 2) ^ k * b j ≤ γ) ∧ (T = n ∨ γ < (1 / 2) ^ k * b T) := by
  induction n, hkn using Nat.le_induction with
  | base => exact ⟨k, le_rfl, le_rfl, rfl, fun j h1 h2 => by omega, Or.inl rfl⟩
  | succ n hn ih =>
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := ih
    by_cases h : γ < (1 / 2) ^ k * b T
    · refine ⟨T, h1, h2.trans n.le_succ, ?_, h4, Or.inr h⟩
      rw [lilExp, Finset.sum_range_succ, ← lilExp, h3, ite_eq_right, add_zero]
      exact fun h' => absurd (h'.2 T h2 h1) (not_le.2 h)
    · have hT : T = n := h5.resolve_right h
      subst hT
      refine ⟨T + 1, h1.trans T.le_succ, le_rfl, rfl, fun j hj hk => ?_, Or.inl rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
      · exact h4 j h' hk
      · exact not_lt.1 h

private theorem lilTest_succ_sub (j : ℕ) :
    lilTest γ x q b (j + 1) - lilTest γ x q b j = ∑ k ∈ Finset.range (j + 1),
      Real.exp (lilExp γ x q b k j) / (k + 1) *
        (Real.exp (lilExp γ x q b k (j + 1) - lilExp γ x q b k j) - 1) := by
  have h : lilTest γ x q b j =
      ∑ k ∈ Finset.range (j + 1), (Real.exp (lilExp γ x q b k j) - 1) / (k + 1) := by
    rw [Finset.sum_range_succ, lilExp_self, Real.exp_zero, sub_self, zero_div, add_zero, lilTest]
  rw [h, lilTest, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.exp_sub]
  field_simp
  ring

/-- `∑_{k<J} 4 ^ k / (k + 1) ≤ 4 ^ J / (J + 1)`. -/
private theorem sum_four_pow_div_le (J : ℕ) :
    ∑ k ∈ Finset.range J, (4 : ℝ) ^ k / (k + 1) ≤ 4 ^ J / (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    push_cast
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    have : (0 : ℝ) < 4 ^ J := by positivity
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith [mul_nonneg this.le hJ]

/-- The weighted sum over the indices with `2 ^ k` below the scale `√(2 v ℓ)` is bounded. -/
private theorem sum_weighted_exp_le {γ v ℓ : ℝ} (hγ : 0 < γ) (hv : 1 ≤ v) (hℓ : 1 ≤ ℓ)
    (hvℓ : Real.exp ℓ = Real.log v) {J : ℕ} (hJ1 : √(2 * v * ℓ) ≤ 2 ^ J)
    (hJ2 : (4 : ℝ) ^ J ≤ 4 * (2 * v * ℓ)) :
    ∑ k ∈ Finset.range J, Real.exp ((1 - 4 * γ) * ℓ - γ * ((1 / 2) ^ k) ^ 2 * v) / (k + 1) ≤
      4 / γ ^ 2 := by
  have hv0 : 0 < v := by linarith
  have hJ3 : Real.exp ℓ / 2 ≤ (J : ℝ) + 1 := by
    have h1 : √v ≤ 2 ^ J := (Real.sqrt_le_sqrt (by nlinarith)).trans hJ1
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_sqrt hv0.le, Real.log_pow] at h2
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    rw [hvℓ]
    have : (J : ℝ) * Real.log 2 ≤ J * 1 := by gcongr
    linarith
  have h1 : ∀ k ∈ Finset.range J,
      Real.exp ((1 - 4 * γ) * ℓ - γ * ((1 / 2) ^ k) ^ 2 * v) / (k + 1) ≤
        Real.exp ((1 - 4 * γ) * ℓ) / (γ * v) * ((4 : ℝ) ^ k / (k + 1)) := fun k _ => by
    have h4 : ((1 / 2 : ℝ) ^ k) ^ 2 = (4 ^ k)⁻¹ := by
      rw [← pow_mul, mul_comm, pow_mul, ← inv_pow]; norm_num
    have h5 : Real.exp (-(γ * ((1 / 2) ^ k) ^ 2 * v)) ≤ 4 ^ k / (γ * v) := by
      have h6 : 0 < γ * ((1 / 2 : ℝ) ^ k) ^ 2 * v := by positivity
      rw [Real.exp_neg]
      refine (inv_anti₀ h6 ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))).trans
        (le_of_eq ?_)
      rw [h4]; field_simp
    rw [sub_eq_add_neg, Real.exp_add]
    calc _ ≤ Real.exp ((1 - 4 * γ) * ℓ) * (4 ^ k / (γ * v)) / (k + 1) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  have h7 : ℓ * Real.exp (-(4 * γ * ℓ)) ≤ 1 / (4 * γ) := by
    have h8 : 4 * γ * ℓ ≤ Real.exp (4 * γ * ℓ) := by
      linarith [Real.add_one_le_exp (4 * γ * ℓ)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith
  calc _ ≤ Real.exp ((1 - 4 * γ) * ℓ) / (γ * v) * (4 * (2 * v * ℓ) / (Real.exp ℓ / 2)) := by
        gcongr
        exact (sum_four_pow_div_le J).trans (by gcongr)
    _ = 16 / γ * (ℓ * Real.exp (-(4 * γ * ℓ))) := by
        rw [show (1 - 4 * γ) * ℓ = ℓ + -(4 * γ * ℓ) by ring, Real.exp_add]
        field_simp
        ring
    _ ≤ 16 / γ * (1 / (4 * γ)) := by gcongr
    _ = _ := by field_simp; ring

private theorem exists_scale {v ℓ : ℝ} (hv : 1 ≤ v) (hℓ : 1 ≤ ℓ) :
    ∃ J : ℕ, √(2 * v * ℓ) ≤ 2 ^ J ∧ (4 : ℝ) ^ J ≤ 4 * (2 * v * ℓ) := by
  have h0 : 1 ≤ 2 * v * ℓ := by nlinarith
  obtain ⟨m, h1, h2⟩ := exists_nat_pow_near (Real.one_le_sqrt.2 h0) (one_lt_two (α := ℝ))
  refine ⟨m + 1, h2.le, ?_⟩
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  rw [Real.sq_sqrt (by positivity), ← pow_mul, mul_comm, pow_mul] at h3
  norm_num at h3
  rw [pow_succ]
  linarith

/-- Conditions that hold at all large times. -/
private structure LilGood (γ : ℝ) (x q b : ℕ → ℝ) (n : ℕ) : Prop where
  one_le_var : 1 ≤ ∑ j ∈ Finset.range n, q j
  one_le_log : 1 ≤ Real.log (Real.log (∑ j ∈ Finset.range n, q j))
  exp_eq : Real.exp (Real.log (Real.log (∑ j ∈ Finset.range n, q j))) =
    Real.log (∑ j ∈ Finset.range n, q j)
  sum_le : ∑ j ∈ Finset.range n, x j ≤ (1 - 4 * γ) * lilBoundary (∑ j ∈ Finset.range n, q j)
  sq_le : b n ^ 2 * Real.log (Real.log (∑ j ∈ Finset.range (n + 1), q j)) ≤
    γ ^ 3 / 4 * ∑ j ∈ Finset.range (n + 1), q j

private theorem eventually_lilGood (hγ : 0 < γ)
    (hv : Tendsto (fun n => ∑ j ∈ Finset.range n, q j) atTop atTop)
    (hbv : Tendsto (fun n => b n ^ 2 * Real.log (Real.log (∑ j ∈ Finset.range (n + 1), q j)) /
      ∑ j ∈ Finset.range (n + 1), q j) atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ∑ j ∈ Finset.range n, x j ≤
      (1 - 4 * γ) * lilBoundary (∑ j ∈ Finset.range n, q j)) :
    ∀ᶠ n in atTop, LilGood γ x q b n := by
  have h1 := Real.tendsto_log_atTop.comp hv
  have h2 := Real.tendsto_log_atTop.comp h1
  filter_upwards [hv.eventually_ge_atTop 1, h1.eventually_gt_atTop 0, h2.eventually_ge_atTop 1, hs,
    hbv.eventually_le_const (show 0 < γ ^ 3 / 4 by positivity),
    (hv.comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop 0] with n h3 h4 h5 h6 h7 h8
  exact ⟨h3, h5, Real.exp_log h4, h6, (div_le_iff₀ h8).1 h7⟩

private theorem LilGood.exponent_le {n : ℕ} (h : LilGood γ x q b n) (hγ : γ ≤ 1 / 4) {r : ℝ}
    (hr : 0 ≤ r) :
    r * ∑ j ∈ Finset.range n, x j - (1 - 2 * γ) * r ^ 2 * (∑ j ∈ Finset.range n, q j) / 2 ≤
      (1 - 4 * γ) * Real.log (Real.log (∑ j ∈ Finset.range n, q j)) -
        γ * r ^ 2 * ∑ j ∈ Finset.range n, q j := by
  set v := ∑ j ∈ Finset.range n, q j
  set ℓ := Real.log (Real.log v)
  have hv : 0 ≤ v := zero_le_one.trans h.one_le_var
  have hℓ : 0 ≤ ℓ := zero_le_one.trans h.one_le_log
  have h1 : r * ∑ j ∈ Finset.range n, x j ≤ r * ((1 - 4 * γ) * lilBoundary v) :=
    mul_le_mul_of_nonneg_left h.sum_le hr
  have h2 : r * lilBoundary v ≤ (r ^ 2 * v + 2 * ℓ) / 2 := by
    have h3 : lilBoundary v = √v * √(2 * ℓ) := by
      rw [lilBoundary, ← Real.sqrt_mul hv]; congr 1; ring
    have h4 := two_mul_le_add_sq (r * √v) √(2 * ℓ)
    rw [mul_pow, Real.sq_sqrt hv, Real.sq_sqrt (by positivity)] at h4
    rw [h3]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - 4 * γ by linarith)
  linarith

variable (hq : ∀ j, 0 ≤ q j) (hqb : ∀ j, q j ≤ b j ^ 2) (hxb : ∀ j, |x j| ≤ b j)
include hq hqb hxb

omit hxb in
private theorem LilGood.var_succ_le {n : ℕ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4)
    (h : LilGood γ x q b n) :
    b n ^ 2 ≤ (∑ j ∈ Finset.range n, q j) / 16 ∧
      ∑ j ∈ Finset.range (n + 1), q j ≤ 2 * ∑ j ∈ Finset.range n, q j ∧
      Real.log (Real.log (∑ j ∈ Finset.range n, q j)) ≤
        Real.log (Real.log (∑ j ∈ Finset.range (n + 1), q j)) := by
  have h1 := h.one_le_var
  have h2 := h.one_le_log
  have h3 := h.sq_le
  have hle : ∑ j ∈ Finset.range n, q j ≤ ∑ j ∈ Finset.range (n + 1), q j := by
    rw [Finset.sum_range_succ]; linarith [hq n]
  have h4 : Real.log (Real.log (∑ j ∈ Finset.range n, q j)) ≤
      Real.log (Real.log (∑ j ∈ Finset.range (n + 1), q j)) := by
    have h5 : 0 < Real.log (∑ j ∈ Finset.range n, q j) := by
      rw [← h.exp_eq]; exact Real.exp_pos _
    exact Real.log_le_log h5 (Real.log_le_log (by linarith) hle)
  have h6 : b n ^ 2 ≤ γ ^ 3 / 4 * ∑ j ∈ Finset.range (n + 1), q j :=
    le_trans (le_mul_of_one_le_right (sq_nonneg _) (h2.trans h4)) h3
  have h7 : γ ^ 3 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ hγ0.le hγ 3
    norm_num at this ⊢
    exact this
  have h8 : b n ^ 2 ≤ 1 / 256 * ∑ j ∈ Finset.range (n + 1), q j :=
    h6.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have h9 := hqb n
  rw [Finset.sum_range_succ] at h8 ⊢
  exact ⟨by linarith, by linarith, by rw [← Finset.sum_range_succ]; exact h4⟩

/-- At the starting time `k` the sums are small on the scale `2 ^ k`. -/
private theorem exists_start_bound (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4)
    (hv : Tendsto (fun n => ∑ j ∈ Finset.range n, q j) atTop atTop)
    (hg : ∀ᶠ n in atTop, LilGood γ x q b n) :
    ∃ C, 0 ≤ C ∧ ∀ k, (1 / 2 : ℝ) ^ k * |∑ j ∈ Finset.range k, x j| +
      ((1 / 2) ^ k) ^ 2 * (∑ j ∈ Finset.range k, q j) / 2 ≤ C * (3 / 4) ^ k := by
  set p : ℕ → ℝ := fun k => |∑ j ∈ Finset.range k, x j| + ∑ j ∈ Finset.range k, q j with hp
  have hp0 : ∀ k, 0 ≤ p k := fun k =>
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => hq j)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.and (hv.eventually_ge_atTop 8))
  have h1 : ∀ n ≥ N, p (n + 1) ≤ 3 / 2 * p n := fun n hn => by
    obtain ⟨h2, h3⟩ := hN n hn
    have h4 := (h2.var_succ_le hq hqb hγ0 hγ).1
    have h5 := hqb n
    have h6 := hxb n
    have h7 : b n ≤ 1 + b n ^ 2 := by nlinarith [sq_nonneg (b n - 1)]
    have h8 := abs_add_le (∑ j ∈ Finset.range n, x j) (x n)
    have h9 := abs_nonneg (∑ j ∈ Finset.range n, x j)
    simp only [hp, Finset.sum_range_succ]
    linarith
  have h2 : ∀ n, N ≤ n → p n ≤ p N * (3 / 2) ^ n := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact le_mul_of_one_le_right (hp0 N) (one_le_pow₀ (by norm_num))
    | succ n hn ih =>
      rw [pow_succ]
      linarith [h1 n hn]
  refine ⟨∑ i ∈ Finset.range (N + 1), p i, Finset.sum_nonneg fun i _ => hp0 i, fun k => ?_⟩
  have h3 : p k ≤ (∑ i ∈ Finset.range (N + 1), p i) * (3 / 2) ^ k := by
    rcases le_total N k with h | h
    · refine (h2 k h).trans ?_
      gcongr
      exact Finset.single_le_sum (fun i _ => hp0 i) (Finset.self_mem_range_succ N)
    · refine (Finset.single_le_sum (f := p) (fun i _ => hp0 i)
        (Finset.mem_range.2 (Nat.lt_succ_iff.2 h))).trans ?_
      exact le_mul_of_one_le_right (Finset.sum_nonneg fun i _ => hp0 i)
        (one_le_pow₀ (by norm_num))
  have h4 : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h5 : ((1 / 2 : ℝ) ^ k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h6 : 0 ≤ ∑ j ∈ Finset.range k, q j := Finset.sum_nonneg fun j _ => hq j
  calc _ ≤ (1 / 2 : ℝ) ^ k * p k := by
        have : ((1 / 2 : ℝ) ^ k) ^ 2 * (∑ j ∈ Finset.range k, q j) ≤
            (1 / 2) ^ k * ∑ j ∈ Finset.range k, q j := by
          gcongr
          rw [sq]
          exact mul_le_of_le_one_left h4.le h5
        have h7 : 0 ≤ (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.range k, q j := by positivity
        simp only [hp, mul_add]
        linarith
    _ ≤ (1 / 2 : ℝ) ^ k * ((∑ i ∈ Finset.range (N + 1), p i) * (3 / 2) ^ k) := by gcongr
    _ = _ := by
        rw [mul_left_comm, ← mul_pow]; norm_num

omit hqb hxb in
/-- The exponent before the freezing time. -/
private theorem lilExp_le_of_active (hγ0 : 0 < γ) {C : ℝ}
    (hC : ∀ k, (1 / 2 : ℝ) ^ k * |∑ j ∈ Finset.range k, x j| +
      ((1 / 2) ^ k) ^ 2 * (∑ j ∈ Finset.range k, q j) / 2 ≤ C * (3 / 4) ^ k) {k n : ℕ}
    (hkn : k ≤ n) (h : ∀ j < n, k ≤ j → (1 / 2) ^ k * b j ≤ γ) :
    lilExp γ x q b k n ≤ C * (3 / 4) ^ k + ((1 / 2) ^ k * ∑ j ∈ Finset.range n, x j -
      (1 - 2 * γ) * ((1 / 2) ^ k) ^ 2 * (∑ j ∈ Finset.range n, q j) / 2) := by
  rw [lilExp_eq hkn h]
  have h1 := hC k
  have h2 := mul_le_mul_of_nonneg_left (neg_le_abs (∑ j ∈ Finset.range k, x j))
    (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)
  have h3 : 0 ≤ γ * (((1 / 2 : ℝ) ^ k) ^ 2 * ∑ j ∈ Finset.range k, q j) :=
    mul_nonneg hγ0.le (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => hq j))
  linarith

omit hxb in
/-- The exponent after a late freezing time. -/
private theorem exp_lilExp_le_of_frozen (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k, (1 / 2 : ℝ) ^ k * |∑ j ∈ Finset.range k, x j| +
      ((1 / 2) ^ k) ^ 2 * (∑ j ∈ Finset.range k, q j) / 2 ≤ C * (3 / 4) ^ k) {k T : ℕ}
    (hkT : k ≤ T) (h : ∀ j < T, k ≤ j → (1 / 2) ^ k * b j ≤ γ) (hT : γ < (1 / 2) ^ k * b T)
    (hg : LilGood γ x q b T) :
    Real.exp (lilExp γ x q b k T) ≤ 2 * Real.exp C / (k + 1) := by
  have h1 := lilExp_le_of_active hq hγ0 hC hkT h
  have h2 := hg.exponent_le hγ (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)
  obtain ⟨-, h3, h4⟩ := hg.var_succ_le hq hqb hγ0 hγ
  set r : ℝ := (1 / 2) ^ k with hr
  have hr0 : 0 < r := by positivity
  set v := ∑ j ∈ Finset.range T, q j
  set v' := ∑ j ∈ Finset.range (T + 1), q j
  set ℓ := Real.log (Real.log v)
  set ℓ' := Real.log (Real.log v')
  have hℓ : 1 ≤ ℓ := hg.one_le_log
  have hv : 1 ≤ v := hg.one_le_var
  -- `4 ℓ' ≤ γ r² v'`
  have h5 : 4 * ℓ' ≤ γ * r ^ 2 * v' := by
    have h6 : γ ^ 2 ≤ r ^ 2 * b T ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hγ0.le hT.le 2
    have h7 := mul_le_mul_of_nonneg_left hg.sq_le (sq_nonneg r)
    have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ ℓ' by linarith)
    have h9 : γ ^ 2 * (4 * ℓ') ≤ γ ^ 2 * (γ * r ^ 2 * v') := by
      change r ^ 2 * (b T ^ 2 * ℓ') ≤ r ^ 2 * (γ ^ 3 / 4 * v') at h7
      nlinarith
    exact le_of_mul_le_mul_left h9 (by positivity)
  have h10 : γ * r ^ 2 * v' ≤ 2 * (γ * r ^ 2 * v) := by
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ γ * r ^ 2 by positivity)
    linarith
  have h11 : C * (3 / 4 : ℝ) ^ k ≤ C :=
    mul_le_of_le_one_right hC0 (pow_le_one₀ (by norm_num) (by norm_num))
  have h12 : lilExp γ x q b k T ≤ C - ℓ := by
    have : (1 - 4 * γ) * ℓ ≤ ℓ := by nlinarith
    linarith
  -- `(k + 1) / 2 ≤ log v`
  have h13 : ((k : ℝ) + 1) / 2 ≤ Real.exp ℓ := by
    have h14 : (2 : ℝ) ^ k ≤ v := by
      have h15 : 1 ≤ r ^ 2 * v := by nlinarith [mul_pos (pow_pos hr0 2) (by linarith : 0 < v)]
      have h16 : r ^ 2 * v * (2 ^ k * 2 ^ k) = v := by
        rw [hr, one_div, inv_pow]; field_simp
      have h17 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_right h15 (show (0 : ℝ) ≤ 2 ^ k * 2 ^ k by positivity)]
    have h18 := Real.log_le_log (by positivity) h14
    rw [Real.log_pow] at h18
    have h19 : Real.exp ℓ = Real.log v := hg.exp_eq
    have h20 := Real.add_one_le_exp ℓ
    have h21 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h22 : (k : ℝ) * (1 / 2) ≤ k * Real.log 2 := by gcongr
    by_cases hk : (k : ℝ) + 1 ≤ 4
    · linarith
    · have h23 : (k : ℝ) * (0.69 : ℝ) ≤ k * Real.log 2 := by
        gcongr; linarith [Real.log_two_gt_d9]
      rw [h19]; norm_num at h23; linarith
  refine (Real.exp_le_exp.2 h12).trans ?_
  rw [Real.exp_sub, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  have := mul_le_mul_of_nonneg_left h13 (Real.exp_pos C).le
  linarith

/-- For each index the exponential is bounded in time. -/
private theorem exists_exp_lilExp_le (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4)
    (hv : Tendsto (fun n => ∑ j ∈ Finset.range n, q j) atTop atTop)
    (hg : ∀ᶠ n in atTop, LilGood γ x q b n) (k : ℕ) :
    ∃ D, ∀ n, Real.exp (lilExp γ x q b k n) ≤ D := by
  obtain ⟨C, hC0, hC⟩ := exists_start_bound hq hqb hxb hγ0 hγ hv hg
  suffices h : ∃ D, ∀ᶠ n in atTop, Real.exp (lilExp γ x q b k n) ≤ D by
    obtain ⟨D, hD⟩ := h
    obtain ⟨N, hN⟩ := eventually_atTop.1 hD
    refine ⟨D + ∑ i ∈ Finset.range N, Real.exp (lilExp γ x q b k i), fun n => ?_⟩
    have hS : 0 ≤ ∑ i ∈ Finset.range N, Real.exp (lilExp γ x q b k i) :=
      Finset.sum_nonneg fun i _ => (Real.exp_pos _).le
    rcases le_or_gt N n with h | h
    · linarith [hN n h]
    · have h1 := Finset.single_le_sum (f := fun i => Real.exp (lilExp γ x q b k i))
        (fun i _ => (Real.exp_pos _).le) (Finset.mem_range.2 h)
      have h2 : 0 ≤ D := (Real.exp_pos _).le.trans (hN N le_rfl)
      linarith
  by_cases h : ∀ j, k ≤ j → (1 / 2) ^ k * b j ≤ γ
  · refine ⟨Real.exp C, ?_⟩
    have h1 : ∀ᶠ y : ℝ in atTop, Real.log y ≤ γ * ((1 / 2) ^ k) ^ 2 * y := by
      have h2 := Real.isLittleO_log_id_atTop.bound
        (show 0 < γ * ((1 / 2 : ℝ) ^ k) ^ 2 by positivity)
      filter_upwards [h2, eventually_ge_atTop 0] with y h3 h4
      rw [id, Real.norm_of_nonneg h4] at h3
      exact (Real.le_norm_self _).trans h3
    filter_upwards [hg, hv.eventually h1, eventually_ge_atTop k] with n h3 h4 h5
    have h6 := lilExp_le_of_active hq hγ0 hC h5 fun j _ => h j
    have h7 := h3.exponent_le hγ (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)
    have h8 : C * (3 / 4 : ℝ) ^ k ≤ C :=
      mul_le_of_le_one_right hC0 (pow_le_one₀ (by norm_num) (by norm_num))
    have h9 := h3.one_le_log
    have h10 := h3.exp_eq
    have h11 := Real.add_one_le_exp (Real.log (Real.log (∑ j ∈ Finset.range n, q j)))
    refine Real.exp_le_exp.2 ?_
    nlinarith
  · push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    refine ⟨Real.exp (lilExp γ x q b k j), ?_⟩
    filter_upwards [eventually_ge_atTop j] with n hn
    refine le_of_eq (congrArg _ ?_)
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [lilExp, Finset.sum_range_succ, ← lilExp, ih, ite_eq_right, add_zero]
      exact fun h' => absurd (h'.2 j hn hj) (not_le.2 hj')

omit hqb hxb in
/-- The exponential before the freezing time, for indices above the scale. -/
private theorem exp_lilExp_le_of_scale (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ k, (1 / 2 : ℝ) ^ k * |∑ j ∈ Finset.range k, x j| +
      ((1 / 2) ^ k) ^ 2 * (∑ j ∈ Finset.range k, q j) / 2 ≤ C * (3 / 4) ^ k) {k n J : ℕ}
    (hkn : k ≤ n) (h : ∀ j < n, k ≤ j → (1 / 2) ^ k * b j ≤ γ) (hg : LilGood γ x q b n)
    (hJ : lilBoundary (∑ j ∈ Finset.range n, q j) ≤ 2 ^ J) (hJk : J ≤ k) :
    Real.exp (lilExp γ x q b k n) - 1 ≤
      Real.exp (C + 1) * (C * (3 / 4) ^ k + (1 / 2) ^ (k - J)) := by
  have h1 := lilExp_le_of_active hq hγ0 hC hkn h
  have hr : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hb : 0 ≤ lilBoundary (∑ j ∈ Finset.range n, q j) := Real.sqrt_nonneg _
  have h2 : (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.range n, x j ≤ (1 / 2) ^ (k - J) := by
    calc _ ≤ (1 / 2 : ℝ) ^ k * 2 ^ J := by
          gcongr
          refine hg.sum_le.trans (le_trans ?_ hJ)
          nlinarith
      _ = _ := by
          rw [← Nat.sub_add_cancel hJk, pow_add, mul_assoc, ← mul_pow, Nat.sub_add_cancel hJk]
          norm_num
  have h3 : 0 ≤ (1 - 2 * γ) * ((1 / 2 : ℝ) ^ k) ^ 2 * (∑ j ∈ Finset.range n, q j) / 2 := by
    have : 0 ≤ 1 - 2 * γ := by linarith
    have := hg.one_le_var
    positivity
  set y : ℝ := C * (3 / 4) ^ k + (1 / 2) ^ (k - J) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyC : y ≤ C + 1 := add_le_add
    (mul_le_of_le_one_right hC0 (pow_le_one₀ (by norm_num) (by norm_num)))
    (pow_le_one₀ (by norm_num) (by norm_num))
  have h4 : Real.exp (lilExp γ x q b k n) ≤ Real.exp y := Real.exp_le_exp.2 (by linarith)
  have h5 : Real.exp y - 1 ≤ Real.exp y * y := by
    have h6 := Real.add_one_le_exp (-y)
    have h7 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [mul_le_mul_of_nonneg_left h6 (Real.exp_pos y).le]
  calc _ ≤ Real.exp y * y := by linarith
    _ ≤ _ := by gcongr

/-- If the partial sums stay below the boundary, the test process tends to `-∞`. -/
private theorem tendsto_lilTest_atBot (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4)
    (hv : Tendsto (fun n => ∑ j ∈ Finset.range n, q j) atTop atTop)
    (hg : ∀ᶠ n in atTop, LilGood γ x q b n) :
    Tendsto (lilTest γ x q b) atTop atBot := by
  obtain ⟨C, hC0, hC⟩ := exists_start_bound hq hqb hxb hγ0 hγ hv hg
  obtain ⟨N, hN⟩ := eventually_atTop.1 hg
  choose D hD using exists_exp_lilExp_le hq hqb hxb hγ0 hγ hv hg
  have hD0 : ∀ k, 0 ≤ D k := fun k => (Real.exp_pos _).le.trans (hD k 0)
  set E := Real.exp (C + 1) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hCE : Real.exp C ≤ E := Real.exp_le_exp.2 (by linarith)
  -- a summable majorant
  set u : ℕ → ℝ := fun k => 2 * E * (1 / ((k : ℝ) + 1) ^ 2) + E * (C * (3 / 4) ^ k) with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => by positivity
  have hus : Summable u := by
    refine Summable.add (Summable.mul_left _ ?_) (Summable.mul_left _ (Summable.mul_left _ ?_))
    · have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
      simpa using this
    · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have key : ∀ n ≥ N, ∀ J : ℕ,
      √(2 * (∑ j ∈ Finset.range n, q j) *
        Real.log (Real.log (∑ j ∈ Finset.range n, q j))) ≤ 2 ^ J →
      (4 : ℝ) ^ J ≤ 4 * (2 * (∑ j ∈ Finset.range n, q j) *
        Real.log (Real.log (∑ j ∈ Finset.range n, q j))) →
      lilTest γ x q b n ≤ (∑ k ∈ Finset.range N, D k + ∑' k, u k + 2 * E + E * (4 / γ ^ 2)) -
        ∑ k ∈ Finset.range (min J n), 1 / ((k : ℝ) + 1) := by
    intro n hn J hJ1 hJ2
    have hgn := hN n hn
    set ℓ := Real.log (Real.log (∑ j ∈ Finset.range n, q j))
    set v := ∑ j ∈ Finset.range n, q j
    set e : ℕ → ℝ := fun k => Real.exp ((1 - 4 * γ) * ℓ - γ * ((1 / 2) ^ k) ^ 2 * v) / (k + 1)
      with he
    have he0 : ∀ k, 0 ≤ e k := fun k => by positivity
    have hterm : ∀ k ∈ Finset.range n, (Real.exp (lilExp γ x q b k n) - 1) / (k + 1) ≤
        (if k < N then D k else 0) + u k + E * (if J ≤ k then (1 / 2 : ℝ) ^ (k - J) else 0) +
          E * (if k < J then e k else 0) - if k < J then 1 / ((k : ℝ) + 1) else 0 := by
      intro k hk
      have hkn := (Finset.mem_range.1 hk).le
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      have hk2 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hi1 : 0 ≤ E * (if J ≤ k then (1 / 2 : ℝ) ^ (k - J) else 0) := by
        split_ifs <;> positivity
      have hi2 : 0 ≤ E * (if k < J then e k else 0) := by
        split_ifs
        · exact mul_nonneg hE0.le (he0 k)
        · simp
      have hi3 : (if k < J then 1 / ((k : ℝ) + 1) else 0) ≤ 1 / ((k : ℝ) + 1) := by
        split_ifs
        · exact le_rfl
        · positivity
      have hi4 : 0 ≤ if k < N then D k else 0 := by
        split_ifs
        · exact hD0 k
        · exact le_rfl
      have hu' := hu0 k
      rw [sub_div]
      by_cases hkN : k < N
      · have h1 : Real.exp (lilExp γ x q b k n) / (k + 1) ≤ D k :=
          (div_le_self (Real.exp_pos _).le hk2).trans (hD k n)
        rw [ite_eq_left hkN] at hi4 ⊢
        linarith
      obtain ⟨T, h1, h2, h3, h4, h5⟩ := exists_lilExp_freeze (γ := γ) (x := x) (q := q) (b := b) hkn
      rcases h5 with rfl | h5
      · by_cases hkJ : k < J
        · have h6 := lilExp_le_of_active hq hγ0 hC hkn h4
          have h7 := hgn.exponent_le hγ (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)
          have h8 : C * (3 / 4 : ℝ) ^ k ≤ C :=
            mul_le_of_le_one_right hC0 (pow_le_one₀ (by norm_num) (by norm_num))
          have h9 : Real.exp (lilExp γ x q b k T) ≤
              E * Real.exp ((1 - 4 * γ) * ℓ - γ * ((1 / 2) ^ k) ^ 2 * v) := by
            rw [hE, ← Real.exp_add]
            exact Real.exp_le_exp.2 (by linarith)
          have h10 : Real.exp (lilExp γ x q b k T) / (k + 1) ≤ E * e k := by
            rw [he, ← mul_div_assoc]
            gcongr
          rw [ite_eq_left hkJ (t := e k)]
          linarith
        · have h6 := exp_lilExp_le_of_scale hq hγ0 hγ hC0 hC hkn h4 hgn hJ1 (not_lt.1 hkJ)
          have h7 : (Real.exp (lilExp γ x q b k T) - 1) / (k + 1) ≤
              E * (C * (3 / 4) ^ k + (1 / 2) ^ (k - J)) := by
            rw [div_le_iff₀ hk1]
            exact h6.trans (le_mul_of_one_le_right (by positivity) hk2)
          rw [sub_div] at h7
          rw [ite_eq_left (not_lt.1 hkJ), ite_eq_right hkJ (t := 1 / ((k : ℝ) + 1))]
          have : E * (C * (3 / 4) ^ k) ≤ u k := by
            have : 0 ≤ 2 * E * (1 / ((k : ℝ) + 1) ^ 2) := by positivity
            simp only [hu]; linarith
          linarith
      · have h6 := exp_lilExp_le_of_frozen hq hqb hγ0 hγ hC0 hC h1 h4 h5
          (hN T ((not_lt.1 hkN).trans h1))
        have h7 : Real.exp (lilExp γ x q b k n) / (k + 1) ≤ u k := by
          rw [h3]
          have h8 : 2 * Real.exp C / (k + 1) / (k + 1) ≤ 2 * E * (1 / ((k : ℝ) + 1) ^ 2) := by
            rw [div_div, ← sq, mul_one_div]
            gcongr
          have : 0 ≤ E * (C * (3 / 4 : ℝ) ^ k) := by positivity
          have h9 : Real.exp (lilExp γ x q b k T) / (k + 1) ≤
              2 * Real.exp C / (k + 1) / (k + 1) := by gcongr
          simp only [hu]; linarith
        linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hs1 : ∑ k ∈ Finset.range n, (if k < N then D k else 0) ≤ ∑ k ∈ Finset.range N, D k := by
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2) fun k _ _ => hD0 k
    have hs2 : ∑ k ∈ Finset.range n, u k ≤ ∑' k, u k := hus.sum_le_tsum _ fun k _ => hu0 k
    have hs3 := mul_le_mul_of_nonneg_left (sum_half_pow_sub_le J n) hE0.le
    have hs4 : ∑ k ∈ Finset.range n, (if k < J then e k else 0) ≤ 4 / γ ^ 2 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2) fun k _ _ => he0 k).trans ?_
      exact sum_weighted_exp_le hγ0 hgn.one_le_var hgn.one_le_log hgn.exp_eq hJ1 hJ2
    have hs5 : ∑ k ∈ Finset.range n, (if k < J then 1 / ((k : ℝ) + 1) else 0) =
        ∑ k ∈ Finset.range (min J n), 1 / ((k : ℝ) + 1) := by
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hs5]
    have := mul_le_mul_of_nonneg_left hs4 hE0.le
    linarith
  set A := ∑ k ∈ Finset.range N, D k + ∑' k, u k + 2 * E + E * (4 / γ ^ 2)
  rw [tendsto_atBot]
  intro a
  obtain ⟨m, hm⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop).eventually_ge_atTop
    (A - a)).exists
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop m,
    hv.eventually_ge_atTop (4 ^ m)] with n hn hnm hvm
  have hgn := hN n hn
  obtain ⟨J, hJ1, hJ2⟩ := exists_scale hgn.one_le_var hgn.one_le_log
  have hmJ : m ≤ J := by
    have h1 : (2 : ℝ) ^ m ≤ 2 ^ J := by
      refine le_trans (Real.le_sqrt_of_sq_le ?_) hJ1
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
      have h2 := hgn.one_le_var
      have h3 := hgn.one_le_log
      nlinarith
    exact (pow_le_pow_iff_right₀ (one_lt_two)).1 h1
  refine (key n hn J hJ1 hJ2).trans ?_
  have h4 : ∑ k ∈ Finset.range m, 1 / ((k : ℝ) + 1) ≤
      ∑ k ∈ Finset.range (min J n), 1 / ((k : ℝ) + 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_min hmJ hnm)) fun _ _ _ => by positivity
  linarith

/-- If the partial sums stay below the boundary, the increments of the test process are bounded. -/
private theorem exists_lilBound_le (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4)
    (hv : Tendsto (fun n => ∑ j ∈ Finset.range n, q j) atTop atTop)
    (hg : ∀ᶠ n in atTop, LilGood γ x q b n) :
    ∃ R : ℕ, ∀ j, lilBound γ x q b j ≤ R := by
  obtain ⟨C, hC0, hC⟩ := exists_start_bound hq hqb hxb hγ0 hγ hv hg
  set E := Real.exp (C + 1) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hb0 : ∀ j, 0 ≤ b j := fun j => (abs_nonneg _).trans (hxb j)
  suffices h : ∀ᶠ j in atTop, lilBound γ x q b j ≤
      E * (4 / γ ^ 2) + (1 + E * (C + 1)) * 2 by
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    obtain ⟨R, hR⟩ := exists_nat_ge (E * (4 / γ ^ 2) + (1 + E * (C + 1)) * 2 +
      ∑ i ∈ Finset.range N, |lilBound γ x q b i|)
    refine ⟨R, fun j => le_trans ?_ hR⟩
    have h0 : 0 ≤ ∑ i ∈ Finset.range N, |lilBound γ x q b i| :=
      Finset.sum_nonneg fun i _ => abs_nonneg _
    rcases le_or_gt N j with h | h
    · linarith [hN j h]
    · have h1 := Finset.single_le_sum (f := fun i => |lilBound γ x q b i|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.2 h)
      have h2 : 0 ≤ E * (4 / γ ^ 2) + (1 + E * (C + 1)) * 2 := by positivity
      have h3 := le_abs_self (lilBound γ x q b j)
      linarith
  filter_upwards [hg] with n hgn
  obtain ⟨J, hJ1, hJ2⟩ := exists_scale hgn.one_le_var hgn.one_le_log
  set ℓ := Real.log (Real.log (∑ j ∈ Finset.range n, q j)) with hℓ
  set v := ∑ j ∈ Finset.range n, q j with hvd
  set e : ℕ → ℝ := fun k => Real.exp ((1 - 4 * γ) * ℓ - γ * ((1 / 2) ^ k) ^ 2 * v) / (k + 1)
    with he
  have he0 : ∀ k, 0 ≤ e k := fun k => by positivity
  have hbJ : b n ≤ 2 ^ J := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) hJ1
    have h1 := (hgn.var_succ_le hq hqb hγ0 hγ).1
    have h2 := hgn.one_le_var
    have h3 := hgn.one_le_log
    change b n ^ 2 ≤ v / 16 at h1
    change 1 ≤ v at h2
    change 1 ≤ ℓ at h3
    nlinarith
  have hterm : ∀ k ∈ Finset.range (n + 1), (if k ≤ n ∧ ∀ i ≤ n, k ≤ i → (1 / 2) ^ k * b i ≤ γ then
      Real.exp (lilExp γ x q b k n) * ((1 / 2) ^ k * b n) / (k + 1) else 0) ≤
        E * (if k < J then e k else 0) +
          (1 + E * (C + 1)) * (if J ≤ k then (1 / 2 : ℝ) ^ (k - J) else 0) := by
    intro k _
    have hk2 : (1 : ℝ) ≤ k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hbk : 0 ≤ (1 / 2 : ℝ) ^ k * b n := mul_nonneg (by positivity) (hb0 n)
    by_cases hc : k ≤ n ∧ ∀ i ≤ n, k ≤ i → (1 / 2) ^ k * b i ≤ γ
    · rw [ite_eq_left hc]
      have hact : ∀ j < n, k ≤ j → (1 / 2) ^ k * b j ≤ γ := fun j hj => hc.2 j hj.le
      by_cases hkJ : k < J
      · rw [ite_eq_left hkJ, ite_eq_right (not_le.2 hkJ), mul_zero, add_zero]
        have h6 := lilExp_le_of_active hq hγ0 hC hc.1 hact
        have h7 := hgn.exponent_le hγ (show (0 : ℝ) ≤ (1 / 2) ^ k by positivity)
        have h8 : C * (3 / 4 : ℝ) ^ k ≤ C :=
          mul_le_of_le_one_right hC0 (pow_le_one₀ (by norm_num) (by norm_num))
        have h9 : Real.exp (lilExp γ x q b k n) ≤
            E * Real.exp ((1 - 4 * γ) * ℓ - γ * ((1 / 2) ^ k) ^ 2 * v) := by
          rw [hE, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith)
        rw [he, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact (mul_le_of_le_one_right (Real.exp_pos _).le
          ((hc.2 n le_rfl hc.1).trans (by linarith))).trans h9
      · have hJk := not_lt.1 hkJ
        rw [ite_eq_right hkJ, ite_eq_left hJk, mul_zero, zero_add]
        have h6 := exp_lilExp_le_of_scale hq hγ0 hγ hC0 hC hc.1 hact hgn hJ1 hJk
        have h7 : Real.exp (lilExp γ x q b k n) ≤ 1 + E * (C + 1) := by
          have h8 : C * (3 / 4 : ℝ) ^ k + (1 / 2) ^ (k - J) ≤ C + 1 := add_le_add
            (mul_le_of_le_one_right hC0 (pow_le_one₀ (by norm_num) (by norm_num)))
            (pow_le_one₀ (by norm_num) (by norm_num))
          have := mul_le_mul_of_nonneg_left h8 hE0.le
          linarith
        have h9 : (1 / 2 : ℝ) ^ k * b n ≤ (1 / 2) ^ (k - J) := by
          calc _ ≤ (1 / 2 : ℝ) ^ k * 2 ^ J := by gcongr
            _ = _ := by
              rw [← Nat.sub_add_cancel hJk, pow_add, mul_assoc, ← mul_pow,
                Nat.sub_add_cancel hJk]
              norm_num
        refine (div_le_self (mul_nonneg (Real.exp_pos _).le hbk) hk2).trans ?_
        exact mul_le_mul h7 h9 hbk (by positivity)
    · rw [ite_eq_right hc]
      have h1 : 0 ≤ if k < J then e k else 0 := by
        split_ifs
        · exact he0 k
        · exact le_rfl
      have h2 : 0 ≤ if J ≤ k then (1 / 2 : ℝ) ^ (k - J) else 0 := by split_ifs <;> positivity
      positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hE0.le)
    (mul_le_mul_of_nonneg_left (sum_half_pow_sub_le J _) (by positivity))
  rw [← Finset.sum_filter]
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2) fun k _ _ => he0 k).trans ?_
  exact sum_weighted_exp_le hγ0 hgn.one_le_var hgn.one_le_log hgn.exp_eq hJ1 hJ2

end Pathwise

/-! ### The probabilistic part -/

/-- A second-order lower bound for the exponential near zero. -/
theorem one_add_add_le_exp_of_abs_le {γ u : ℝ} (hγ : γ ≤ 1 / 4) (hu : |u| ≤ γ) :
    1 + u + (1 - γ) * u ^ 2 / 2 ≤ Real.exp u := by
  have h1 := Real.exp_bound (hu.trans (hγ.trans (by norm_num))) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  have h2 : |u| ^ 3 ≤ γ * u ^ 2 := by
    rw [pow_succ', sq_abs]; gcongr
  have h3 := (abs_le.1 h1).1
  have h4 := sq_nonneg u
  nlinarith [mul_nonneg ((abs_nonneg u).trans hu) h4]

/-- The compensating factor of the second-order lower bound. -/
theorem one_le_exp_neg_mul {γ t : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 4) (ht0 : 0 ≤ t)
    (ht : t ≤ γ ^ 2) :
    1 ≤ Real.exp (-((1 - 2 * γ) * t / 2)) * (1 + (1 - γ) * t / 2) := by
  set z := (1 - γ) * t / 2 with hz
  have hz0 : 0 ≤ z := by
    have : 0 ≤ 1 - γ := by linarith
    positivity
  have hzγ : z ≤ γ := by nlinarith
  have h1 : (1 - 2 * γ) * t / 2 ≤ z / (1 + z) := by
    rw [le_div_iff₀ (by positivity)]
    have h2 : (1 - 2 * γ) * (1 + z) ≤ 1 - γ := by nlinarith
    have := mul_le_mul_of_nonneg_right h2 ht0
    rw [hz] at this ⊢
    linarith
  have h2 : 1 / (1 + z) ≤ Real.exp (-((1 - 2 * γ) * t / 2)) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg h1))
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  calc (1 : ℝ) = 1 / (1 + z) * (1 + z) := by field_simp
    _ ≤ _ := by gcongr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- If `Y ≥ a₀ + a₁ W + a₂ W²` with coefficients known in `m`, `E[W | m] = 0`, and
`a₀ + a₂ E[W² | m] ≥ 0`, then `E[Y | m] ≥ 0`. -/
theorem condExp_nonneg_of_quadratic {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    [IsFiniteMeasure μ] {W Y a₀ a₁ a₂ : Ω → ℝ} (hW : MemLp W 2 μ) (hW0 : μ[W | m] =ᵐ[μ] 0)
    (hY : Integrable Y μ) (h₀ : StronglyMeasurable[m] a₀) (h₁ : StronglyMeasurable[m] a₁)
    (h₂ : StronglyMeasurable[m] a₂) (i₀ : Integrable a₀ μ) (i₁ : Integrable (a₁ * W) μ)
    (i₂ : Integrable (a₂ * fun ω => W ω ^ 2) μ)
    (h : ∀ᵐ ω ∂μ, a₀ ω + a₁ ω * W ω + a₂ ω * W ω ^ 2 ≤ Y ω)
    (hpos : ∀ᵐ ω ∂μ, 0 ≤ a₀ ω + a₂ ω * (μ[fun ω => W ω ^ 2 | m]) ω) :
    0 ≤ᵐ[μ] μ[Y | m] := by
  have h1 := condExp_mono (m := m) ((i₀.add i₁).add i₂) hY h
  have h2 := condExp_add (i₀.add i₁) i₂ m
  have h3 := condExp_add i₀ i₁ m
  rw [condExp_of_stronglyMeasurable hm h₀ i₀] at h3
  filter_upwards [h1, h2, h3, hpos, hW0,
    condExp_mul_of_stronglyMeasurable_left h₁ i₁ (hW.integrable one_le_two),
    condExp_mul_of_stronglyMeasurable_left h₂ i₂ hW.integrable_sq] with ω h1 h2 h3 h4 h5 h6 h7
  rw [h2, Pi.add_apply, h3, Pi.add_apply, h6, h7, Pi.mul_apply, Pi.mul_apply, h5, Pi.zero_apply,
    mul_zero, add_zero] at h1
  exact h4.trans h1

section Lower

variable [IsProbabilityMeasure μ] {X B : ℕ → Ω → ℝ} {γ : ℝ}

/-- The event that index `k` is active at time `j`. -/
private def lilActive (B : ℕ → Ω → ℝ) (γ : ℝ) (k j : ℕ) : Set Ω :=
  {ω | k ≤ j ∧ ∀ i ≤ j, k ≤ i → (1 / 2) ^ k * B i ω ≤ γ}

omit [IsProbabilityMeasure μ] in
private theorem measurableSet_lilActive (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j)) (k j : ℕ) :
    MeasurableSet[ℱ j] (lilActive B γ k j) := by
  have h : lilActive B γ k j =
      {_ω | k ≤ j} ∩ ⋂ i, ⋂ (_ : i ≤ j), ⋂ (_ : k ≤ i), {ω | (1 / 2) ^ k * B i ω ≤ γ} := by
    ext ω
    simp only [lilActive, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [h]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter
    fun hi => MeasurableSet.iInter fun _ => ?_)
  exact measurableSet_le (((hBm i).mono (ℱ.mono hi)).measurable.const_mul _) measurable_const

/-- The conditional variance of `X j`. -/
noncomputable def condSecondMoment (X : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (j : ℕ) :
    Ω → ℝ := μ[fun ω => X j ω ^ 2 | ℱ j]

omit [IsProbabilityMeasure μ] in
private theorem measurable_lilExp (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j)) (k n : ℕ) :
    Measurable[ℱ n] fun ω => lilExp γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) k n := by
  unfold lilExp
  refine Finset.measurable_fun_sum _ fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  refine Measurable.ite (ℱ.mono hj'.le _ (measurableSet_lilActive hBm k j)) ?_ measurable_const
  have h1 := ((hXm j).mono (ℱ.mono (Nat.succ_le_iff.2 hj'))).measurable
  have h2 : Measurable[ℱ n] (condSecondMoment X ℱ μ j) :=
    (stronglyMeasurable_condExp.mono (ℱ.mono hj'.le)).measurable
  exact (h1.const_mul _).sub ((h2.const_mul _).div_const 2)

omit [IsProbabilityMeasure μ] in
private theorem measurable_lilTest (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j)) (n : ℕ) :
    Measurable[ℱ n] fun ω => lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) n := by
  unfold lilTest
  exact Finset.measurable_fun_sum _ fun k _ =>
    ((measurable_lilExp hXm hBm k n).exp.sub_const 1).div_const _

omit [IsProbabilityMeasure μ] in
private theorem measurable_lilBound (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j)) (n : ℕ) :
    Measurable[ℱ n] fun ω => lilBound γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) n := by
  unfold lilBound
  refine Finset.measurable_fun_sum _ fun k _ => ?_
  refine Measurable.ite (measurableSet_lilActive hBm k n) ?_ measurable_const
  exact ((measurable_lilExp hXm hBm k n).exp.mul ((hBm n).measurable.const_mul _)).div_const _

omit [IsProbabilityMeasure μ] in
/-- The increment of the exponent. -/
private theorem lilExp_succ_sub (k j : ℕ) (ω : Ω) :
    lilExp γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) k (j + 1) -
      lilExp γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) k j = (lilActive B γ k j).indicator
        (fun ω => (1 / 2) ^ k * X j ω -
          (1 - 2 * γ) * ((1 / 2) ^ k) ^ 2 * condSecondMoment X ℱ μ j ω / 2) ω := by
  rw [lilExp, Finset.sum_range_succ, ← lilExp, add_sub_cancel_left]
  by_cases h : ω ∈ lilActive B γ k j
  · rw [indicator_of_mem h]; exact ite_eq_left h
  · rw [indicator_of_notMem h]; exact ite_eq_right h

/-- A predictable bound for the increments bounds the conditional variances. -/
theorem ae_condSecondMoment (hX : ∀ j, MemLp (X j) 2 μ)
    (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j)) (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) (j : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ condSecondMoment X ℱ μ j ω ∧ condSecondMoment X ℱ μ j ω ≤ B j ω ^ 2 := by
  have h0 : 0 ≤ᵐ[μ] condSecondMoment X ℱ μ j := condExp_nonneg (ae_of_all _ fun ω => sq_nonneg (X j ω))
  -- truncate the bound, which need not be square integrable
  have h1 : ∀ N : ℕ, ∀ᵐ ω ∂μ, |B j ω| ≤ N → condSecondMoment X ℱ μ j ω ≤ B j ω ^ 2 := fun N => by
    set A : Set Ω := {ω | |B j ω| ≤ N} with hA
    have hAm : MeasurableSet[ℱ j] A :=
      measurableSet_le (continuous_abs.measurable.comp (hBm j).measurable) measurable_const
    have hBs : StronglyMeasurable[ℱ j] (A.indicator fun ω => B j ω ^ 2) :=
      ((hBm j).pow 2).indicator hAm
    have hi : Integrable (A.indicator fun ω => B j ω ^ 2) μ := by
      refine Integrable.of_bound (hBs.mono (ℱ.le j)).aestronglyMeasurable ((N : ℝ) ^ 2) (ae_of_all _ fun ω => ?_)
      by_cases h : ω ∈ A
      · rw [indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      · rw [indicator_of_notMem h, norm_zero]; positivity
    have h2 := condExp_mono (m := ℱ j) ((hX j).integrable_sq.indicator (ℱ.le j _ hAm)) hi (by
      filter_upwards [hXB j] with ω hω
      refine indicator_le_indicator ?_
      rw [← sq_abs (X j ω)]
      exact pow_le_pow_left₀ (abs_nonneg _) hω 2)
    rw [condExp_of_stronglyMeasurable (ℱ.le j) hBs hi] at h2
    filter_upwards [h2, condExp_indicator (hX j).integrable_sq hAm] with ω h3 h4 h5
    rw [h4, indicator_of_mem h5, indicator_of_mem h5] at h3
    exact h3
  filter_upwards [h0, ae_all_iff.2 h1] with ω h2 h3
  obtain ⟨N, hN⟩ := exists_nat_ge |B j ω|
  exact ⟨h2, h3 N hN⟩

/-- One step: the factor `exp (Δ) - 1` is bounded by `4 (2 ^ (-k)) B j`, vanishes when `k` is not
active, and has nonnegative conditional expectation. -/
private theorem lilStep (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4)
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) (k j : ℕ) {Y : Ω → ℝ}
    (hY : Y = fun ω => Real.exp ((lilActive B γ k j).indicator (fun ω => (1 / 2) ^ k * X j ω -
          (1 - 2 * γ) * ((1 / 2) ^ k) ^ 2 * condSecondMoment X ℱ μ j ω / 2) ω) - 1) :
    (∀ᵐ ω ∂μ, |Y ω| ≤ (lilActive B γ k j).indicator (fun ω => 4 * ((1 / 2) ^ k * B j ω)) ω) ∧
      Integrable Y μ ∧ 0 ≤ᵐ[μ] μ[Y | ℱ j] := by
  set r : ℝ := (1 / 2) ^ k with hr
  have hr0 : 0 < r := by positivity
  set A := lilActive B γ k j with hA
  have hAm : MeasurableSet[ℱ j] A := measurableSet_lilActive hBm k j
  have hAB : ∀ ω ∈ A, r * B j ω ≤ γ := fun ω hω => hω.2 j le_rfl hω.1
  have hvar := ae_condSecondMoment (ℱ := ℱ) hX hBm hXB j
  have hqm : StronglyMeasurable[ℱ j] (condSecondMoment X ℱ μ j) := stronglyMeasurable_condExp
  have hYm : AEStronglyMeasurable Y μ := by
    rw [hY]
    refine (Measurable.sub_const (Measurable.exp (Measurable.indicator ?_ (ℱ.le j _ hAm)))
      1).aestronglyMeasurable
    exact (((hXm j).mono (ℱ.le _)).measurable.const_mul _).sub
      (((hqm.mono (ℱ.le _)).measurable.const_mul _).div_const 2)
  have hbd : ∀ᵐ ω ∂μ, |Y ω| ≤ A.indicator (fun ω => 4 * (r * B j ω)) ω := by
    filter_upwards [hvar, hXB j] with ω ⟨h1, h2⟩ h3
    rw [hY]
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω]
      have h4 := hAB ω hω
      have hB0 : 0 ≤ B j ω := (abs_nonneg _).trans h3
      have h5 : 0 ≤ r * B j ω := by positivity
      have h6 : |r * X j ω| ≤ r * B j ω := by
        rw [abs_mul, abs_of_pos hr0]; gcongr
      have h7 : r ^ 2 * condSecondMoment X ℱ μ j ω ≤ (r * B j ω) * (r * B j ω) := by
        rw [← sq, mul_pow]; gcongr
      have h8 : 0 ≤ r ^ 2 * condSecondMoment X ℱ μ j ω := by positivity
      have h9 : (r * B j ω) * (r * B j ω) ≤ r * B j ω * (1 / 4) := by gcongr; linarith
      have h10 : |r * X j ω - (1 - 2 * γ) * r ^ 2 * condSecondMoment X ℱ μ j ω / 2| ≤ 2 * (r * B j ω) := by
        have h11 : 0 ≤ (1 - 2 * γ) * (r ^ 2 * condSecondMoment X ℱ μ j ω) :=
          mul_nonneg (by linarith) h8
        have h12 : (1 - 2 * γ) * (r ^ 2 * condSecondMoment X ℱ μ j ω) ≤ r ^ 2 * condSecondMoment X ℱ μ j ω :=
          mul_le_of_le_one_left h8 (by linarith)
        obtain ⟨h13, h14⟩ := abs_le.1 h6
        exact abs_le.2 ⟨by linarith, by linarith⟩
      refine (Real.abs_exp_sub_one_le (h10.trans (by linarith))).trans ?_
      linarith
    · simp [indicator_of_notMem hω]
  have hYi : Integrable Y μ := by
    refine Integrable.of_bound hYm 1 ?_
    filter_upwards [hbd] with ω h1
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]; linarith [hAB ω hω]
    · rw [indicator_of_notMem hω]; exact zero_le_one
  refine ⟨hbd, hYi, ?_⟩
  set y : Ω → ℝ := fun ω => Real.exp (-((1 - 2 * γ) * (r ^ 2 * condSecondMoment X ℱ μ j ω) / 2)) with hyd
  have hym : StronglyMeasurable[ℱ j] y :=
    (((hqm.measurable.const_mul _).const_mul _).div_const 2).neg.exp.stronglyMeasurable
  have hy1 : ∀ᵐ ω ∂μ, 0 ≤ y ω ∧ y ω ≤ 1 := by
    filter_upwards [hvar] with ω ⟨h1, _⟩
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)⟩
    have : 0 ≤ 1 - 2 * γ := by linarith
    positivity
  have hcoef : ∀ C : ℝ, 0 ≤ C → StronglyMeasurable[ℱ j] (A.indicator fun ω => y ω * C) ∧
      ∀ᵐ ω ∂μ, ‖A.indicator (fun ω => y ω * C) ω‖ ≤ C := fun C hC => by
    refine ⟨(hym.mul_const C).indicator hAm, ?_⟩
    filter_upwards [hy1] with ω ⟨h1, h2⟩
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_of_nonneg (mul_nonneg h1 hC)]
    exact mul_le_of_le_one_left hC h2
  have hc0 : StronglyMeasurable[ℱ j] (A.indicator fun ω => y ω - 1) :=
    (hym.sub stronglyMeasurable_const).indicator hAm
  obtain ⟨hc1, hb1⟩ := hcoef r hr0.le
  obtain ⟨hc2, hb2⟩ := hcoef ((1 - γ) * r ^ 2 / 2) (by
    have : 0 ≤ 1 - γ := by linarith
    positivity)
  refine condExp_nonneg_of_quadratic (ℱ.le j) (hX j) (hmd j) hYi hc0 hc1 hc2 ?_
    (((hX j).integrable one_le_two).bdd_mul (hc1.mono (ℱ.le j)).aestronglyMeasurable hb1)
    ((hX j).integrable_sq.bdd_mul (hc2.mono (ℱ.le j)).aestronglyMeasurable hb2) ?_ ?_
  · refine Integrable.of_bound (hc0.mono (ℱ.le j)).aestronglyMeasurable 1 ?_
    filter_upwards [hy1] with ω ⟨h1, h2⟩
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · filter_upwards [hXB j] with ω h1
    rw [hY]
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω]
      have h2 : |r * X j ω| ≤ γ := by
        rw [abs_mul, abs_of_pos hr0]
        exact (mul_le_mul_of_nonneg_left h1 hr0.le).trans (hAB ω hω)
      have h3 := one_add_add_le_exp_of_abs_le hγ h2
      have h4 : Real.exp (r * X j ω - (1 - 2 * γ) * r ^ 2 * condSecondMoment X ℱ μ j ω / 2) =
          y ω * Real.exp (r * X j ω) := by
        rw [hyd, ← Real.exp_add]; congr 1; ring
      rw [h4]
      have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos
        (-((1 - 2 * γ) * (r ^ 2 * condSecondMoment X ℱ μ j ω) / 2))).le
      change y ω * _ ≤ y ω * _ at h5
      linarith
    · simp [indicator_of_notMem hω]
  · filter_upwards [hvar, hXB j] with ω ⟨h1, h2⟩ h3
    change 0 ≤ _ + _ * condSecondMoment X ℱ μ j ω
    by_cases hω : ω ∈ A
    · simp only [indicator_of_mem hω]
      have hB0 : 0 ≤ B j ω := (abs_nonneg _).trans h3
      have h4 : r ^ 2 * condSecondMoment X ℱ μ j ω ≤ γ ^ 2 := by
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hAB ω hω) 2)
        rw [mul_pow]; gcongr
      have h5 := one_le_exp_neg_mul hγ0.le hγ (by positivity) h4
      change 1 ≤ y ω * _ at h5
      linarith
    · simp [indicator_of_notMem hω]

/-- The stopped test process is a submartingale with bounded increments. -/
private theorem lilTest_submartingale (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4)
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) (R : ℕ) {U : ℕ → Ω → ℝ}
    (hU : U = fun n ω => ∑ j ∈ Finset.range n,
      {ω | lilBound γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j ≤ R}.indicator
        (fun ω => lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) (j + 1) -
          lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j) ω) :
    Submartingale U ℱ μ ∧ ∀ᵐ ω ∂μ, ∀ j, |U (j + 1) ω - U j ω| ≤ 4 * R := by
  set G : ℕ → Set Ω := fun j => {ω | lilBound γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j ≤ R} with hG
  set d : ℕ → Ω → ℝ := fun j => (G j).indicator
    (fun ω => lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) (j + 1) -
          lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j) with hd
  have hGm : ∀ j, MeasurableSet[ℱ j] (G j) := fun j =>
    measurableSet_le (measurable_lilBound hXm hBm j) measurable_const
  have hdiff : ∀ j, U (j + 1) - U j = d j := fun j => by
    funext ω
    rw [hU]
    simp only [Pi.sub_apply, Finset.sum_range_succ, add_sub_cancel_left]
    rfl
  have hdm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d j) := fun j =>
    (((measurable_lilTest hXm hBm (j + 1)).sub ((measurable_lilTest hXm hBm j).mono
      (ℱ.mono j.le_succ) le_rfl)).indicator (ℱ.mono j.le_succ _ (hGm j))).stronglyMeasurable
  have hUm : ∀ n, StronglyMeasurable[ℱ n] (U n) := fun n => by
    rw [hU]
    exact Finset.stronglyMeasurable_fun_sum _ fun j hj =>
      (hdm j).mono (ℱ.mono (Nat.succ_le_iff.2 (Finset.mem_range.1 hj)))
  -- the terms of an increment
  set c : ℕ → ℕ → Ω → ℝ := fun j k => (G j ∩ lilActive B γ k j).indicator fun ω =>
    Real.exp (lilExp γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) k j) / (k + 1) with hc
  set Y : ℕ → ℕ → Ω → ℝ := fun j k ω =>
    Real.exp ((lilActive B γ k j).indicator (fun ω => (1 / 2) ^ k * X j ω -
          (1 - 2 * γ) * ((1 / 2) ^ k) ^ 2 * condSecondMoment X ℱ μ j ω / 2) ω) - 1 with hY
  have hstep := fun k j => lilStep (ℱ := ℱ) hγ0 hγ hXm hX hmd hBm hXB k j (Y := Y j k) rfl
  have hdsum : ∀ j, d j = ∑ k ∈ Finset.range (j + 1), c j k * Y j k := fun j => by
    funext ω
    rw [Finset.sum_apply]
    by_cases hω : ω ∈ G j
    · simp only [hd, indicator_of_mem hω]
      rw [lilTest_succ_sub]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [lilExp_succ_sub, Pi.mul_apply]
      by_cases hA : ω ∈ lilActive B γ k j
      · simp only [hc, indicator_of_mem (mem_inter hω hA), hY]
      · simp only [hY, indicator_of_notMem hA, Real.exp_zero, sub_self, mul_zero]
    · simp only [hd, indicator_of_notMem hω]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      rw [Pi.mul_apply, hc]
      simp only
      rw [indicator_of_notMem (fun h : ω ∈ G j ∩ lilActive B γ k j => hω h.1), zero_mul]
  have hcm : ∀ j k, StronglyMeasurable[ℱ j] (c j k) := fun j k =>
    (((measurable_lilExp hXm hBm k j).exp.div_const _).indicator
      ((hGm j).inter (measurableSet_lilActive hBm k j))).stronglyMeasurable
  have hc0 : ∀ j k ω, 0 ≤ c j k ω := fun j k ω => indicator_nonneg (fun ω _ => by positivity) ω
  -- pointwise bounds
  have hbd : ∀ j, ∀ᵐ ω ∂μ, (∑ k ∈ Finset.range (j + 1), |c j k ω * Y j k ω|) ≤ 4 * R := fun j => by
    filter_upwards [ae_all_iff.2 fun k => (hstep k j).1] with ω h1
    by_cases hω : ω ∈ G j
    · calc _ ≤ ∑ k ∈ Finset.range (j + 1), 4 * (if k ≤ j ∧ ∀ i ≤ j, k ≤ i →
            (1 / 2) ^ k * B i ω ≤ γ then
              Real.exp (lilExp γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) k j) *
                ((1 / 2) ^ k * B j ω) / (k + 1) else 0) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (hc0 j k ω)]
            by_cases hA : ω ∈ lilActive B γ k j
            · have h2 := h1 k
              rw [indicator_of_mem hA] at h2
              rw [ite_eq_left (show k ≤ j ∧ ∀ i ≤ j, k ≤ i → (1 / 2) ^ k * B i ω ≤ γ from hA)]
              simp only [hc, indicator_of_mem (mem_inter hω hA)]
              calc _ ≤ Real.exp (lilExp γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) k j) / (k + 1) *
                    (4 * ((1 / 2) ^ k * B j ω)) := by gcongr
                _ = _ := by ring
            · rw [ite_eq_right (show ¬(k ≤ j ∧ ∀ i ≤ j, k ≤ i → (1 / 2) ^ k * B i ω ≤ γ) from hA)]
              simp only [hc, indicator_of_notMem fun h : ω ∈ G j ∩ lilActive B γ k j => hA h.2]
              simp
        _ = 4 * lilBound γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j := by
            rw [← Finset.mul_sum]; rfl
        _ ≤ 4 * R := by
            have : lilBound γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j ≤ R := hω
            linarith
    · refine (le_of_eq (Finset.sum_eq_zero fun k _ => ?_)).trans (by positivity)
      simp only [hc, indicator_of_notMem fun h : ω ∈ G j ∩ lilActive B γ k j => hω h.1, zero_mul,
        abs_zero]
  have hprod : ∀ j, ∀ k ∈ Finset.range (j + 1), Integrable (c j k * Y j k) μ := fun j k hk => by
    refine Integrable.of_bound (((hcm j k).mono (ℱ.le j)).aestronglyMeasurable.mul
      (hstep k j).2.1.aestronglyMeasurable) (4 * R) ?_
    filter_upwards [hbd j] with ω h1
    rw [Real.norm_eq_abs, Pi.mul_apply]
    exact (Finset.single_le_sum (f := fun k => |c j k ω * Y j k ω|)
      (fun _ _ => abs_nonneg _) hk).trans h1
  have hdi : ∀ j, Integrable (d j) μ := fun j => by
    rw [hdsum]; exact integrable_finsetSum' _ (hprod j)
  have hUi : ∀ n, Integrable (U n) μ := fun n => by
    rw [hU]; exact integrable_finsetSum _ fun j _ => hdi j
  refine ⟨submartingale_of_condExp_sub_nonneg_nat hUm hUi fun j => ?_, ?_⟩
  · rw [hdiff, hdsum]
    have h1 := condExp_finsetSum (m := ℱ j) (hprod j)
    have h2 : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.range (j + 1), 0 ≤ (μ[c j k * Y j k | ℱ j]) ω := by
      refine (Finset.eventually_all _).2 fun k hk => ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (hcm j k) (hprod j k hk)
        (hstep k j).2.1, (hstep k j).2.2] with ω h3 h4
      rw [h3, Pi.mul_apply]
      exact mul_nonneg (hc0 j k ω) h4
    filter_upwards [h1, h2] with ω h3 h4
    rw [h3, Finset.sum_apply]
    exact Finset.sum_nonneg h4
  · filter_upwards [ae_all_iff.2 hbd] with ω h1 j
    rw [← Pi.sub_apply, hdiff, hdsum, Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (h1 j)

/-- **Law of the iterated logarithm for martingales, lower bound.** Let `|X j| ≤ B j` with `B j`
known at time `j`. For every `c < 1`, almost surely on the event where `V n → ∞` and
`B n ² log log V (n + 1) / V (n + 1) → 0`, one has `S n > c √(2 V n log log V n)` infinitely
often. Here `V n = ∑_{j<n} E[X j ² | ℱ j]`. -/
theorem ae_frequently_lt_iteratedLog
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) {c : ℝ} (hc : c < 1) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      Tendsto (fun n => B n ω ^ 2 *
        Real.log (Real.log (compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω)) /
          compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω) atTop (𝓝 0) →
      ∃ᶠ n in atTop, c * lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) <
        ∑ j ∈ Finset.range n, X j ω := by
  set γ : ℝ := min (1 / 4) ((1 - c) / 4) with hγd
  have hγ0 : 0 < γ := lt_min (by norm_num) (by linarith)
  have hγ : γ ≤ 1 / 4 := min_le_left _ _
  have hγc : c ≤ 1 - 4 * γ := by linarith [min_le_right (1 / 4 : ℝ) ((1 - c) / 4)]
  have hsub := fun R : ℕ => lilTest_submartingale (ℱ := ℱ) hγ0 hγ hXm hX hmd hBm hXB R rfl
  filter_upwards [ae_all_iff.2 fun R : ℕ => (hsub R).1.bddAbove_iff_exists_tendsto (R := 4 * R)
      (by simpa using (hsub R).2), ae_all_iff.2 (ae_condSecondMoment (ℱ := ℱ) hX hBm hXB),
      ae_all_iff.2 hXB] with ω h1 h2 h3 hV hB
  by_contra hcon
  rw [not_frequently] at hcon
  have hs : ∀ᶠ n in atTop, ∑ j ∈ Finset.range n, X j ω ≤
      (1 - 4 * γ) * lilBoundary (∑ j ∈ Finset.range n, condSecondMoment X ℱ μ j ω) := by
    filter_upwards [hcon] with n hn
    refine (not_lt.1 hn).trans (mul_le_mul_of_nonneg_right hγc (Real.sqrt_nonneg _))
  have hg := eventually_lilGood (γ := γ) (x := (X · ω)) (q := (condSecondMoment X ℱ μ · ω)) (b := (B · ω))
    hγ0 hV hB hs
  obtain ⟨R, hR⟩ := exists_lilBound_le (fun j => (h2 j).1) (fun j => (h2 j).2) h3 hγ0 hγ hV hg
  have ht := tendsto_lilTest_atBot (fun j => (h2 j).1) (fun j => (h2 j).2) h3 hγ0 hγ hV hg
  have hU : ∀ n, (∑ j ∈ Finset.range n,
      {ω | lilBound γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j ≤ R}.indicator
        (fun ω => lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) (j + 1) -
          lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) j) ω) =
      lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) n := fun n => by
    refine (Finset.sum_congr rfl fun j _ => indicator_of_mem (hR j) _).trans ?_
    rw [Finset.sum_range_sub (fun n => lilTest γ (X · ω) (condSecondMoment X ℱ μ · ω) (B · ω) n)]
    simp [lilTest]
  have h4 := h1 R
  simp only [hU] at h4
  obtain ⟨a, ha⟩ := h4.1 (bddAbove_range_of_tendsto_atTop_atBot ht)
  exact not_tendsto_nhds_of_tendsto_atBot ht a ha

/-- **The law of the iterated logarithm for martingales** (Stout). Let `|X j| ≤ B j` with `B j`
known at time `j`. Almost surely on the event where `V n → ∞` and
`B n ² log log V (n + 1) / V (n + 1) → 0`, `limsup S n / √(2 V n log log V n) = 1`. -/
theorem ae_limsup_iteratedLog_eq_one
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      Tendsto (fun n => B n ω ^ 2 *
        Real.log (Real.log (compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω)) /
          compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω) atTop (𝓝 0) →
      limsup (fun n => (∑ j ∈ Finset.range n, X j ω) /
        lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω)) atTop = 1 := by
  filter_upwards [ae_all_iff.2 fun m : ℕ => ae_eventually_le_iteratedLog_of_predictable_bound
      (ℱ := ℱ) hXm hX hmd hBm hXB (c := 1 + 1 / ((m : ℝ) + 1)) (lt_add_of_pos_right _
        (by positivity)),
    ae_all_iff.2 fun m : ℕ => ae_frequently_lt_iteratedLog (ℱ := ℱ) hXm hX hmd hBm hXB
      (c := 1 - 1 / ((m : ℝ) + 1)) (sub_lt_self _ (by positivity))] with ω h1 h2 hV hB
  have hpos : ∀ᶠ n in atTop, 0 < lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) := by
    filter_upwards [hV.eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hV)).eventually_gt_atTop 0] with n h3 h4
    exact Real.sqrt_pos.2 (mul_pos (by linarith) h4)
  have h3 : ∀ m : ℕ, ∀ᶠ n in atTop, (∑ j ∈ Finset.range n, X j ω) /
      lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) ≤ 1 + 1 / ((m : ℝ) + 1) := fun m => by
    filter_upwards [h1 m hV hB, hpos] with n h4 h5
    exact (div_le_iff₀ h5).2 h4
  have h4 : ∀ m : ℕ, ∃ᶠ n in atTop, 1 - 1 / ((m : ℝ) + 1) ≤ (∑ j ∈ Finset.range n, X j ω) /
      lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) := fun m =>
    ((h2 m hV hB).and_eventually hpos).mono fun n h => (le_div_iff₀ h.2).2 h.1.le
  have hl := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine le_antisymm ?_ ?_
  · refine ge_of_tendsto' (f := fun m : ℕ => 1 + 1 / ((m : ℝ) + 1))
      (by simpa using hl.const_add 1) fun m => ?_
    exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (h4 0)) (h3 m)
  · refine le_of_tendsto' (f := fun m : ℕ => 1 - 1 / ((m : ℝ) + 1))
      (by simpa using hl.const_sub 1) fun m => ?_
    exact le_limsup_of_frequently_le (h4 m) ⟨_, eventually_map.2 (h3 0)⟩

/-- **The law of the iterated logarithm for bounded martingale differences**: almost surely on
`∑ E[X j ² | ℱ j] = ∞`, `limsup S n / √(2 V n log log V n) = 1`. -/
theorem ae_limsup_iteratedLog_eq_one_of_abs_le
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {b : ℝ}
    (hXb : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ b) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      limsup (fun n => (∑ j ∈ Finset.range n, X j ω) /
        lilBoundary (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω)) atTop = 1 := by
  have hX : ∀ j, MemLp (X j) 2 μ := fun j =>
    MemLp.of_bound ((hXm j).mono (ℱ.le _)).aestronglyMeasurable b (hXb j)
  filter_upwards [ae_limsup_iteratedLog_eq_one (ℱ := ℱ) hXm hX hmd
    (B := fun _ _ => b) (fun _ => stronglyMeasurable_const) hXb] with ω h hV
  refine h hV ?_
  have h1 : Tendsto (fun v : ℝ => Real.log (Real.log v) / v) atTop (𝓝 0) := by
    have h2 : Tendsto (fun v : ℝ => Real.log v / v) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_gt_atTop 0, (Real.tendsto_log_atTop.comp
        Real.tendsto_log_atTop).eventually_ge_atTop 0] with v h3 h4
      exact div_nonneg h4 h3.le
    · filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 0]
        with v h3 h4
      exact div_le_div_of_nonneg_right (Real.log_le_self h4) h3.le
  have h2 := ((h1.comp (hV.comp (tendsto_add_atTop_nat 1))).const_mul (b ^ 2))
  rw [mul_zero] at h2
  exact h2.congr fun n => (mul_div_assoc _ _ _).symm

end Lower

end MartingaleLimit
