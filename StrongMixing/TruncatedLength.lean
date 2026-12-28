/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Moments
import StrongMixing.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Inequalities for slowly decaying mixing rates

The first `n` variables involve only the lags below `n`. In the inequalities for the first `n` partial sums,
`mixingLength a`, one plus the number of lags with `u < 2 a k`, can therefore be replaced by `mixingLengthUpTo a n`, which
counts only the lags below `n`. It is at most `n + 1`, so the bounds are informative also when the mixing rates are not
summable. This is the form `α⁻¹(u) ∧ n` of Rio (2017), Corollary 1.1(a) and Theorems 3.1 and 6.3. The proofs replace
the variables from index `n` on by zero.

If the rates are of order `(k + 1) ^ (-p / (2 (1 - p s)))` and the quantile functions of order `u ^ (-s)`, `p s < 1`,
then `∫ mixingLength ^ (p - 1) q ^ p` can be infinite, but the moments of order `p` of the partial sums still have the
order `n ^ (p / 2)`.

## Main results

* `lintegral_iSup_sum_sq_le_upTo`: the second moment of the maximum of the partial sums, with finitely many lags.
* `lintegral_iSup_rpow_le_upTo`: the Rosenthal-type inequality, with finitely many lags.
* `exists_forall_lintegral_iSup_rpow_le_of_rate`: the order `n ^ (p / 2)` at the boundary rate (Rio 2017,
  Corollary 6.1 and Remark 6.3, with a constant that is not explicit).
* `normQuantile_le_of_weak_moment`: a weak moment of order `r` bounds the quantile function by `L u ^ (-1 / r)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set LongRunVariance
open scoped ENNReal

namespace StrongMixing

/-- One plus the number of lags below `n` with `u < 2 a k`. -/
noncomputable def mixingLengthUpTo (a : ℕ → ℝ) (n : ℕ) (u : ℝ) : ℝ≥0∞ :=
  1 + ∑ k ∈ Finset.range n, (Iio (2 * a k)).indicator 1 u

theorem mixingLengthUpTo_le (a : ℕ → ℝ) (n : ℕ) (u : ℝ) : mixingLengthUpTo a n u ≤ 1 + n := by
  refine add_le_add le_rfl ((Finset.sum_le_sum fun k _ => indicator_le_self _ (1 : ℝ → ℝ≥0∞) u).trans ?_)
  simp

theorem mixingLengthUpTo_le_mixingLength (a : ℕ → ℝ) (n : ℕ) (u : ℝ) : mixingLengthUpTo a n u ≤ mixingLength a u :=
  add_le_add le_rfl (sum_le_tsum _)

/-- The rates `a`, set to zero from lag `n` on. -/
def zeroPaddedRate (a : ℕ → ℝ) (n k : ℕ) : ℝ := if k < n then a k else 0

theorem zeroPaddedRate_of_lt {a : ℕ → ℝ} {n k : ℕ} (h : k < n) : zeroPaddedRate a n k = a k := ite_eq_left h

theorem zeroPaddedRate_of_not_lt {a : ℕ → ℝ} {n k : ℕ} (h : ¬ k < n) : zeroPaddedRate a n k = 0 := ite_eq_right h

theorem antitone_zeroPaddedRate {a : ℕ → ℝ} (ha : Antitone a) (ha0 : ∀ i, 0 ≤ a i) (n : ℕ) : Antitone (zeroPaddedRate a n) :=
  fun i j hij => by
    unfold zeroPaddedRate
    split_ifs
    · exact ha hij
    · omega
    · exact ha0 _
    · exact le_rfl

theorem mixingLength_zeroPaddedRate (a : ℕ → ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    mixingLength (zeroPaddedRate a n) u = mixingLengthUpTo a n u := by
  rw [mixingLength, mixingLengthUpTo, tsum_eq_sum (s := Finset.range n)]
  · congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [zeroPaddedRate_of_lt (Finset.mem_range.1 hk)]
  · intro k hk
    refine indicator_of_notMem ?_ _
    rw [zeroPaddedRate_of_not_lt (by simpa using hk)]
    simpa using hu.le

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem mixingIntegral_zeroPaddedRate (a : ℕ → ℝ) (n : ℕ) (Y : Ω → ℝ) :
    mixingIntegral μ (zeroPaddedRate a n) Y =
      ∑ i ∈ Finset.range n, ∫⁻ u in Ioo 0 (2 * a i), normQuantile μ Y u ^ 2 := by
  rw [mixingIntegral, tsum_eq_sum (s := Finset.range n)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [zeroPaddedRate_of_lt (Finset.mem_range.1 hk)]
  · intro k hk
    rw [zeroPaddedRate_of_not_lt (by simpa using hk)]
    simp

/-- The variables `X`, set to zero from index `n` on. -/
def zeroPaddedSeq (X : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ := if i < n then X i ω else 0

variable [IsProbabilityMeasure μ] {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {q : ℝ → ℝ≥0∞}

omit mΩ in
theorem zeroPaddedSeq_of_lt {n i : ℕ} (h : i < n) : zeroPaddedSeq X n i = X i := funext fun ω => by simp [zeroPaddedSeq, h]

omit mΩ in
theorem zeroPaddedSeq_of_not_lt {n i : ℕ} (h : ¬ i < n) : zeroPaddedSeq X n i = fun _ => 0 :=
  funext fun ω => by simp [zeroPaddedSeq, h]

omit mΩ in
theorem iSup_sum_zeroPaddedSeq (n : ℕ) (g : ℝ → ℝ≥0∞) (ω : Ω) :
    ⨆ k ≤ n, g (∑ i ∈ Finset.range k, zeroPaddedSeq X n i ω) = ⨆ k ≤ n, g (∑ i ∈ Finset.range k, X i ω) :=
  iSup_congr fun k => iSup_congr fun hk => by
    rw [Finset.sum_congr rfl fun i hi =>
      congrFun (zeroPaddedSeq_of_lt (X := X) ((Finset.mem_range.1 hi).trans_le hk)) ω]

/-- A property of all the variables that holds for zero carries over to the cut sequence. -/
theorem zeroPaddedSeq_induction {P : ℕ → (Ω → ℝ) → Prop} (h : ∀ i, P i (X i)) (h0 : ∀ i, P i fun _ => 0) (n i : ℕ) :
    P i (zeroPaddedSeq X n i) := by
  by_cases hi : i < n
  · rw [zeroPaddedSeq_of_lt hi]; exact h i
  · rw [zeroPaddedSeq_of_not_lt hi]; exact h0 i

theorem levelMixingLE_zeroPaddedSeq (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i)) (n j i : ℕ) :
    LevelMixingLE μ (𝒢 j) (zeroPaddedSeq X n (j + i)) (zeroPaddedRate a n i) := by
  by_cases h : j + i < n
  · rw [zeroPaddedSeq_of_lt h, zeroPaddedRate_of_lt (by omega)]; exact hmix j i
  · have h0 : 0 ≤ zeroPaddedRate a n i := by
      unfold zeroPaddedRate
      split_ifs
      · exact (hmix j i).nonneg
      · exact le_rfl
    rw [zeroPaddedSeq_of_not_lt h]
    intro A _ t
    by_cases ht : t < 0 <;> simpa [ht] using h0

theorem alphaMixingLE_zeroPaddedSeq (hmix : ∀ j i, AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i)) (n j i : ℕ) :
    AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra (zeroPaddedSeq X n) (j + i)) (zeroPaddedRate a n i) := by
  by_cases h : i < n
  · rw [zeroPaddedRate_of_lt h]
    refine (hmix j i).mono le_rfl (iSup₂_le fun k hk => measurable_iff_comap_le.1 ?_) le_rfl
    by_cases hkn : k < n
    · rw [zeroPaddedSeq_of_lt hkn]; exact measurable_sequenceFutureSigmaAlgebra X hk
    · rw [zeroPaddedSeq_of_not_lt hkn]; exact @measurable_const _ _ _ (sequenceFutureSigmaAlgebra X (j + i)) _
  · rw [zeroPaddedRate_of_not_lt h]
    have hbot : sequenceFutureSigmaAlgebra (zeroPaddedSeq X n) (j + i) ≤ ⊥ := iSup₂_le fun k hk => measurable_iff_comap_le.1 <| by
      rw [zeroPaddedSeq_of_not_lt (show ¬ k < n by omega)]; exact @measurable_const _ _ _ ⊥ _
    intro A B _ hB
    rcases MeasurableSpace.measurableSet_bot_iff.1 (hbot B hB) with rfl | rfl <;> simp

/-- **Maximal inequality under mixing, with finitely many lags** (Rio 2017, Theorem 3.1, with a larger
constant). -/
theorem lintegral_iSup_sum_sq_le_upTo (hX : ∀ i, MemLp (X i) 2 μ) (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hmix : ∀ j i, LevelMixingLE μ (𝒢 j) (X (j + i)) (a i)) (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) (n : ℕ) :
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ 2 ∂μ ≤
      64 * ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n, ∫⁻ u in Ioo 0 (2 * a i), normQuantile μ (X k) u ^ 2 := by
  have h := lintegral_iSup_sum_sq_le_of_mixing (𝒢 := 𝒢) (X := zeroPaddedSeq X n) (a := zeroPaddedRate a n)
    (zeroPaddedSeq_induction (P := fun _ Y => MemLp Y 2 μ) hX (fun _ => memLp_const 0) n)
    (zeroPaddedSeq_induction (P := fun i Y => StronglyMeasurable[𝒢 i] Y) hXm (fun _ => stronglyMeasurable_const) n)
    (levelMixingLE_zeroPaddedSeq hmix n)
    (zeroPaddedSeq_induction (P := fun _ Y => ∫ ω, Y ω ∂μ = 0) hmean (fun _ => by simp) n) n
  simp_rw [iSup_sum_zeroPaddedSeq n (fun x => ‖x‖ₑ ^ 2), mixingIntegral_zeroPaddedRate] at h
  refine h.trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun k hk => ?_)))
  rw [zeroPaddedSeq_of_lt (Finset.mem_range.1 hk)]

/-- **Rosenthal-type inequality under strong mixing, with finitely many lags** (Rio 2017, Theorem 6.3, with one plus
the number of lags). -/
theorem lintegral_iSup_rpow_le_upTo (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1) *
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ|) ^ (p / 2)) +
        ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
          (n * ∫⁻ u in Ioo 0 1, mixingLengthUpTo a n u ^ (p - 1) * q u ^ p) := by
  have h := lintegral_iSup_rpow_le_of_covariance (𝒢 := 𝒢) (X := zeroPaddedSeq X n) (a := zeroPaddedRate a n) hq
    (antitone_zeroPaddedRate ha (fun i => (hmix 0 i).nonneg) n)
    (zeroPaddedSeq_induction (P := fun i Y => StronglyMeasurable[𝒢 i] Y) hXm (fun _ => stronglyMeasurable_const) n)
    (zeroPaddedSeq_induction (P := fun _ Y => MemLp Y 2 μ) hX2 (fun _ => memLp_const 0) n)
    (zeroPaddedSeq_induction (P := fun _ Y => ∫ ω, Y ω ∂μ = 0) hX0 (fun _ => by simp) n)
    (alphaMixingLE_zeroPaddedSeq hmix n)
    (zeroPaddedSeq_induction (P := fun _ Y => ∀ u, 0 < u → normQuantile μ Y u ≤ q u) hXq (fun _ u _ =>
      le_trans (tailQuantile_le_of_ae_le (c := 0) (.of_forall fun ω => by simp) u) zero_le) n) hp n
  have e2 : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, zeroPaddedSeq X n i ω * zeroPaddedSeq X n j ω ∂μ| =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ| :=
    Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
      rw [zeroPaddedSeq_of_lt (Finset.mem_range.1 hi), zeroPaddedSeq_of_lt (Finset.mem_range.1 hj)]
  have e3 : ∫⁻ u in Ioo 0 1, mixingLength (zeroPaddedRate a n) u ^ (p - 1) * q u ^ p =
      ∫⁻ u in Ioo 0 1, mixingLengthUpTo a n u ^ (p - 1) * q u ^ p :=
    setLIntegral_congr_fun measurableSet_Ioo fun u hu => by simp only [mixingLength_zeroPaddedRate a n hu.1]
  simp_rw [iSup_sum_zeroPaddedSeq n (fun x => ‖x‖ₑ ^ p)] at h
  rwa [e2, e3] at h

/-! ### The order `n ^ (p / 2)` at the boundary rate -/

/-- Sums of powers with an exponent above `-1`. -/
theorem sum_rpow_sub_one_le {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (s - 1) ≤ max 1 s⁻¹ * (n : ℝ) ^ s := by
  rcases le_total 1 s with h | h
  · calc ∑ k ∈ Finset.range n, ((k : ℝ) + 1) ^ (s - 1) ≤ ∑ _k ∈ Finset.range n, (n : ℝ) ^ (s - 1) :=
          Finset.sum_le_sum fun k hk => Real.rpow_le_rpow (by positivity)
            (by exact_mod_cast Finset.mem_range.1 hk) (by linarith)
      _ ≤ 1 * (n : ℝ) ^ s := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_mul]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp [Real.zero_rpow hs.ne']
          · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
            rw [Real.rpow_sub_one hn0.ne', mul_div_cancel₀ _ hn0.ne']
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right 1 s⁻¹) (by positivity))
    induction n with
    | zero => simp [Real.zero_rpow hs.ne']
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      -- Bernoulli's inequality
      have h1 := rpow_one_add_le_one_add_mul_self (s := -((n : ℝ) + 1)⁻¹)
        (by rw [neg_le_neg_iff]; exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])) hs.le h
      have h2 : (n : ℝ) ^ s = ((n : ℝ) + 1) ^ s * (1 + -((n : ℝ) + 1)⁻¹) ^ s := by
        rw [← Real.mul_rpow hn0.le]
        · congr 1; field_simp; ring
        · rw [← sub_eq_add_neg, sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
      have h3 : (n : ℝ) ^ s ≤ ((n : ℝ) + 1) ^ s - s * ((n : ℝ) + 1) ^ (s - 1) := by
        rw [h2, Real.rpow_sub_one hn0.ne']
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
        field_simp
        ring
      push_cast
      have h4 : ((n : ℝ) + 1) ^ (s - 1) = s⁻¹ * (s * ((n : ℝ) + 1) ^ (s - 1)) := by field_simp
      rw [h4]
      nlinarith [inv_pos.2 hs, mul_le_mul_of_nonneg_left h3 (inv_pos.2 hs).le]

/-- The integral of the quantile bound over the levels below `2 a k`. -/
theorem lintegral_indicator_mul_rpow_le {L s p κ β : ℝ} (hL : 0 ≤ L) (hp : 0 < p) (hps : p * s < 1) (hκ : 0 ≤ κ)
    (hqL : ∀ u, 0 < u → q u ≤ ENNReal.ofReal (L * u ^ (-s))) {k : ℕ} (hak : a k ≤ κ * ((k : ℝ) + 1) ^ (-β)) :
    ∫⁻ u in Ioo 0 1, (Iio (2 * a k)).indicator 1 u * q u ^ p ≤
      ENNReal.ofReal (L ^ p * (2 * κ) ^ (1 - p * s) / (1 - p * s) * ((k : ℝ) + 1) ^ (-(β * (1 - p * s)))) := by
  have hθ : 0 < 1 - p * s := by linarith
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set b := 2 * κ * ((k : ℝ) + 1) ^ (-β) with hb
  have hb0 : 0 ≤ b := by positivity
  have hab : 2 * a k ≤ b := by rw [hb]; linarith
  calc ∫⁻ u in Ioo 0 1, (Iio (2 * a k)).indicator 1 u * q u ^ p
      ≤ ∫⁻ u in Ioo 0 b, ENNReal.ofReal (L ^ p) * ENNReal.ofReal (u ^ ((1 - p * s) - 1)) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        refine lintegral_mono fun u => ?_
        by_cases hu : u ∈ Ioo (0 : ℝ) 1 ∧ u < 2 * a k
        · have hu0 := hu.1.1
          rw [indicator_of_mem hu.1, indicator_of_mem (mem_Iio.2 hu.2),
            indicator_of_mem (show u ∈ Ioo 0 b from ⟨hu0, hu.2.trans_le hab⟩), Pi.one_apply, one_mul]
          refine (ENNReal.rpow_le_rpow (hqL u hu0) hp.le).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.mul_rpow hL (by positivity),
            ← Real.rpow_mul hu0.le, ENNReal.ofReal_mul (by positivity)]
          congr 3; ring
        · refine le_trans (le_of_eq ?_) zero_le
          by_cases h1 : u ∈ Ioo (0 : ℝ) 1
          · rw [indicator_of_mem h1, indicator_of_notMem (fun h => hu ⟨h1, h⟩), zero_mul]
          · rw [indicator_of_notMem h1]
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioo_rpow hθ hb0,
          ← ENNReal.ofReal_mul (by positivity), hb, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk0.le]
        congr 1
        rw [neg_mul]; ring

/-- **Moments of partial sums at the boundary rate** (Rio 2017, Corollary 6.1 and Remark 6.3). Let `p > 2`. If the
quantile functions are at most `L u ^ (-s)` with `p s < 1`, and the mixing rates are at most
`κ (k + 1) ^ (-p / (2 (1 - p s)))`, then `E max_{k ≤ n} |S_k|^p ≤ C n ^ (p / 2)`. With `s = 1 / r`, the first
condition is a bound for the weak moments of order `r > p`, and with `s = 0`, the variables are bounded. -/
theorem exists_forall_lintegral_iSup_rpow_le_of_rate (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i)) {p s L κ : ℝ} (hp : 2 < p) (hs : 0 ≤ s)
    (hps : p * s < 1) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hXL : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ ENNReal.ofReal (L * u ^ (-s)))
    (haκ : ∀ k, a k ≤ κ * ((k : ℝ) + 1) ^ (-(p / (2 * (1 - p * s))))) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
      ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤ C * (n : ℝ≥0∞) ^ (p / 2) := by
  have hθ : 0 < 1 - p * s := by linarith
  have hp2 : 0 ≤ p / 2 := by linarith
  have h2s : 2 * s < 1 := by nlinarith
  set q : ℝ → ℝ≥0∞ := fun u => ⨆ k, normQuantile μ (X k) u with hqdef
  have hq : IsQuantileBound q := isQuantileBound_iSup fun k => isQuantileBound_tailQuantile μ _
  have hqm := hq.antitone.measurable
  have hqL : ∀ u, 0 < u → q u ≤ ENNReal.ofReal (L * u ^ (-s)) := fun u hu => iSup_le fun k => hXL k u hu
  have hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u := fun k u _ => le_iSup (fun k => normQuantile μ (X k) u) k
  -- the terms without mixing coefficients
  have hJ : ∀ r : ℝ, 0 < r → r * s < 1 → ∫⁻ u in Ioo 0 1, q u ^ r ≠ ∞ := fun r hr hrs => by
    have h := lintegral_indicator_mul_rpow_le (a := fun _ => 1 / 2) (β := 0) hL hr hrs (by norm_num : (0 : ℝ) ≤ 1 / 2)
      hqL (k := 0) (by simp)
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) h)
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    rw [indicator_of_mem (by rw [mem_Iio]; linarith [hu.2]), Pi.one_apply, one_mul]
  -- the variance term
  have hI₂ : ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2 ≠ ∞ := by
    have hγ : 1 < p / (2 * (1 - p * s)) * (1 - 2 * s) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; nlinarith
    have hm : ∀ k, Measurable fun u => (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u * q u ^ (2 : ℝ) := fun k =>
      (measurable_one.indicator measurableSet_Iio).mul (hqm.pow_const _)
    have e : ∀ u, mixingLength a u * q u ^ 2 =
        q u ^ (2 : ℝ) + ∑' k, (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u * q u ^ (2 : ℝ) := fun u => by
      rw [mixingLength, add_mul, one_mul, ENNReal.tsum_mul_right, ENNReal.rpow_ofNat]
    simp_rw [e]
    rw [lintegral_add_left (hqm.pow_const _), lintegral_tsum fun k => (hm k).aemeasurable]
    refine ENNReal.add_ne_top.2 ⟨hJ 2 two_pos h2s, ne_top_of_le_ne_top ?_
      (tsum_le_tsum fun k => lintegral_indicator_mul_rpow_le hL two_pos h2s hκ hqL (haκ k))⟩
    refine Summable.tsum_ofReal_ne_top (Summable.mul_left _ ?_)
    have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (neg_lt_neg hγ))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  -- the term of order `p`
  set D := L ^ p * (2 * κ) ^ (1 - p * s) / (1 - p * s) with hD
  have hD0 : 0 ≤ D := by positivity
  set M := max 1 (p / 2 - 1)⁻¹ with hM
  have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
  set J := ∫⁻ u in Ioo 0 1, q u ^ p with hJdef
  have hT : ∀ n : ℕ, ∫⁻ u in Ioo 0 1, mixingLengthUpTo a n u ^ (p - 1) * q u ^ p ≤
      2 ^ (p - 2) * (J + ENNReal.ofReal ((p - 1) * D * (M * (n : ℝ) ^ (p / 2 - 1)))) := fun n => by
    set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal ((p - 1) * ((k : ℝ) + 1) ^ (p - 1 - 1)) with hc
    have h1 : ∀ u, mixingLengthUpTo a n u ^ (p - 1) * q u ^ p ≤ 2 ^ (p - 2) * (q u ^ p +
        ∑ k ∈ Finset.range n, c k * ((Iio (2 * a k)).indicator 1 u * q u ^ p)) := fun u => by
      have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow 1
        (∑ k ∈ Finset.range n, (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u) (p := p - 1) (by linarith)
      rw [ENNReal.one_rpow, show p - 1 - 1 = p - 2 by ring] at h2
      have h3 := sum_indicator_rpow_le (fun k => Iio (2 * a k)) (r := p - 1) (by linarith) u n
      refine (mul_le_mul' (h2.trans (mul_le_mul' le_rfl (add_le_add le_rfl h3))) le_rfl).trans (le_of_eq ?_)
      rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
      simp only [hc, mul_assoc]
    have hm : ∀ k, Measurable fun u => c k * ((Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u * q u ^ p) := fun k =>
      ((measurable_one.indicator measurableSet_Iio).mul (hqm.pow_const _)).const_mul _
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
      lintegral_add_left (hqm.pow_const _), lintegral_finsetSum _ fun k _ => hm k]
    refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
    have h4 : ∀ k ∈ Finset.range n, ∫⁻ u in Ioo 0 1, c k * ((Iio (2 * a k)).indicator 1 u * q u ^ p) ≤
        ENNReal.ofReal ((p - 1) * D * ((k : ℝ) + 1) ^ (p / 2 - 1 - 1)) := fun k _ => by
      have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul' le_rfl (lintegral_indicator_mul_rpow_le hL (by linarith) hps hκ hqL (haκ k))).trans
        (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by positivity))]
      congr 1
      have e1 : p / (2 * (1 - p * s)) * (1 - p * s) = p / 2 := by field_simp
      have e2 : ((k : ℝ) + 1) ^ (p / 2 - 1 - 1) = ((k : ℝ) + 1) ^ (p - 1 - 1) * ((k : ℝ) + 1) ^ (-(p / 2)) := by
        rw [← Real.rpow_add hk0]; congr 1; ring
      rw [e1, e2, ← hD]; ring
    refine (Finset.sum_le_sum h4).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (mul_nonneg (by linarith) hD0) (by positivity),
      ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le (by linarith) n)
      (mul_nonneg (by linarith) hD0))
  set A := ENNReal.ofReal (2 ^ p * 4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1))
  set B := ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1))
  set I₂ := ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2
  set F := ENNReal.ofReal ((p - 1) * D * M)
  have h2top : (2 : ℝ≥0∞) ^ (p - 2) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  refine ⟨A * I₂ ^ (p / 2) + B * (2 ^ (p - 2) * (J + F)), ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp2 hI₂),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top h2top
        (ENNReal.add_ne_top.2 ⟨hJ p (by linarith) hps, ENNReal.ofReal_ne_top⟩))⟩, fun n => ?_⟩
  refine (lintegral_iSup_rpow_le_upTo hq ha hXm hX2 hX0 hmix hXq (by linarith) n).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine (ofReal_mul_sum_sum_abs_covariance_rpow_le hq (fun i => ((hXm i).mono (𝒢.le i)).measurable) hX2 hX0
      (tailMixingLE_of_sequenceFutureSigmaAlgebra hXm hmix) hXq (by linarith) n).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp2]; ring
  · have hn : (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ (p / 2) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · conv_lhs => rw [← ENNReal.rpow_one (n : ℝ≥0∞)]
        exact ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
    have hF : (n : ℝ≥0∞) * ENNReal.ofReal ((p - 1) * D * (M * (n : ℝ) ^ (p / 2 - 1))) ≤ F * (n : ℝ≥0∞) ^ (p / 2) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
        rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_rpow_of_pos hn0, ← ENNReal.ofReal_mul hn0.le,
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by linarith) hD0) hM0)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [Real.rpow_sub_one hn0.ne']
        field_simp
    calc B * (n * ∫⁻ u in Ioo 0 1, mixingLengthUpTo a n u ^ (p - 1) * q u ^ p)
        ≤ B * (n * (2 ^ (p - 2) * (J + ENNReal.ofReal ((p - 1) * D * (M * (n : ℝ) ^ (p / 2 - 1)))))) := by
          gcongr; exact hT n
      _ = B * (2 ^ (p - 2) * (n * J + n * ENNReal.ofReal ((p - 1) * D * (M * (n : ℝ) ^ (p / 2 - 1))))) := by ring
      _ ≤ B * (2 ^ (p - 2) * ((n : ℝ≥0∞) ^ (p / 2) * J + F * (n : ℝ≥0∞) ^ (p / 2))) := by gcongr
      _ = _ := by ring

omit [IsProbabilityMeasure μ] in
/-- A weak moment of order `r` bounds the quantile function. With `s = 1 / r`, this is the condition of
`exists_forall_lintegral_iSup_rpow_le_of_rate`. -/
theorem normQuantile_le_of_weak_moment {Y : Ω → ℝ} {r L : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (h : ∀ t : ℝ, 0 < t → μ {ω | ENNReal.ofReal t < ‖Y ω‖ₑ} ≤ ENNReal.ofReal ((L / t) ^ r)) {u : ℝ} (hu : 0 < u) :
    normQuantile μ Y u ≤ ENNReal.ofReal (L * u ^ (-r⁻¹)) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  have hc : 0 ≤ L * u ^ (-r⁻¹) := by positivity
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add hc hε'.le]
  refine tailQuantile_le_iff.2 ((h _ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_))
  have h1 : L / (L * u ^ (-r⁻¹) + ε) ≤ u ^ r⁻¹ := by
    rw [div_le_iff₀ (by linarith), mul_add, mul_left_comm, ← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero, mul_one]
    linarith [mul_pos (Real.rpow_pos_of_pos hu r⁻¹) hε']
  refine (Real.rpow_le_rpow (div_nonneg hL (by linarith)) h1 hr.le).trans (le_of_eq ?_)
  rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hr.ne', Real.rpow_one]

end StrongMixing
