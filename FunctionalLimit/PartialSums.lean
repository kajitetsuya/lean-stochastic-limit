/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.WeakFCLT

/-!
# Functional central limit theorem for interpolated partial sums

The functional central limit theorems of this library apply to every continuous process that is close
to the partial sums. This file treats the interpolated partial sums `interpolatedProcess x K u` of
`MartingaleLimit`, run by a clock `u`, which is a continuous increasing function on `[0, 1]`. For
`u t = n t` this is the usual polygonal path. The rows are `X n s`, `0 ≤ s < K n`.

The condition on the variance is a law of large numbers for the sample autocovariances at each fixed lag,
together with the convergence of the variances of the partial sums. These are conditions on the variance
at each `t` only; no condition on the modulus of continuity of the variance is needed besides the
continuity of the limit.

## Main results

* `ShortRange.tendsto_measure_exists_norm_ge`: the largest summand tends to zero in probability.
* `ShortRange.tendsto_measure_interpolatedProcess`: the interpolated path is uniformly close to the
  partial sums.
* `ShortRange.tendstoInDistribution_interpolatedProcess`: random vectors, with a general Gaussian
  martingale in the limit.
* `ShortRange.tendstoInDistribution_interpolatedProcess_timeChange`: real arrays, with `W ∘ η` in the
  limit.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

section Max

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : ∀ n, ℤ → Ω n → E}

/-- The largest summand of a short-range dependent array with negligible sizes tends to zero in
probability. -/
theorem _root_.LongRunVariance.ShortRange.tendsto_measure_exists_norm_ge (hX : ShortRange l μ I c X)
    (hc : UniformlyNegligible l I c) (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ∃ t ∈ I n, ε ≤ ‖X n t ω‖}) l (𝓝 0) := by
  obtain ⟨ℱ, b, S, D, hX⟩ := shortRange_iff.1 hX
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_nhds_zero.1 (hX.tendsto_measure_sum_antidiagonalSum hc hI
    (show 0 < ε / 3 by positivity)) (δ / 2) hδ2).curry.exists
  set J := lagRange N
  set m : ℝ := ε / (3 * (J.card + 1)) with hm
  have hm0 : 0 < m := by positivity
  filter_upwards [hN, ENNReal.tendsto_nhds_zero.1 (hX.tendsto_measure_exists_lt hc J hm0) (δ / 2) hδ2]
    with n h1 h2
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le, not_lt] at hcon
  obtain ⟨t, ht, hXt⟩ := hω
  have ht0 := hI n t ht
  obtain ⟨g1, g2⟩ := hcon
  set M := antidiagonalSum (I n) J (fun t j => D n t j ω)
  have e1 : prefixSum (I n) (fun t => X n t ω) (t + 1) =
      prefixSum (I n) (fun t => X n t ω) t + X n t ω := by
    have : (I n).filter (· < t + 1) = insert t ((I n).filter (· < t)) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h, h'⟩; rcases (Int.lt_add_one_iff.1 h').eq_or_lt with h | h'' <;> simp_all
      · rintro (rfl | ⟨h, h'⟩)
        · exact ⟨ht, by omega⟩
        · exact ⟨h, by omega⟩
    rw [prefixSum, this, Finset.sum_insert (by simp), prefixSum, add_comm]
  have e2 : ∑ s ∈ Finset.Ico 0 (t + 1), M s = ∑ s ∈ Finset.Ico 0 t, M s + M t := by
    have : Finset.Ico 0 (t + 1) = insert t (Finset.Ico 0 t) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [this, Finset.sum_insert (by simp), add_comm]
  have hM : ‖M t‖ ≤ J.card * m := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ m fun j hj => ?_).trans
      (by rw [nsmul_eq_mul]))
    split_ifs with h
    · exact g2 j hj _ h
    · simpa using hm0.le
  have hM' : J.card * m < ε / 3 := by
    rw [hm, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have k1 := g1 t ht0
  have k2 := g1 (t + 1) (by omega)
  have e3 : X n t ω = M t - (∑ s ∈ Finset.Ico 0 (t + 1), M s - prefixSum (I n) (fun t => X n t ω) (t + 1)) +
      (∑ s ∈ Finset.Ico 0 t, M s - prefixSum (I n) (fun t => X n t ω) t) := by
    rw [e1, e2]; abel
  rw [e3] at hXt
  have k3 := norm_add_le (M t - (∑ s ∈ Finset.Ico 0 (t + 1), M s -
    prefixSum (I n) (fun t => X n t ω) (t + 1)))
    (∑ s ∈ Finset.Ico 0 t, M s - prefixSum (I n) (fun t => X n t ω) t)
  have k4 := norm_sub_le (M t) (∑ s ∈ Finset.Ico 0 (t + 1), M s -
    prefixSum (I n) (fun t => X n t ω) (t + 1))
  linarith

end Max

section Interpolated

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {K : ι → ℕ} {c : ι → ℤ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {X : ∀ n, ℤ → Ω n → E} {u : ι → C(unitInterval, ℝ)}

/-- The indices below `m` in a row of length `K ≥ m`. -/
theorem filter_Ico_lt {K m : ℕ} (h : m ≤ K) :
    (Finset.Ico (0 : ℤ) K).filter (· < (m : ℤ)) = Finset.Ico 0 (m : ℤ) := by
  ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega

theorem prefixSum_Ico (x : ℤ → E) {K m : ℕ} (h : m ≤ K) :
    prefixSum (Finset.Ico (0 : ℤ) K) x m = ∑ j ∈ Finset.range m, x j := by
  rw [prefixSum, filter_Ico_lt h, sum_range_eq_sum_Ico]

theorem floor_clock_le {K : ℕ} {u : C(unitInterval, ℝ)} (hu : Monotone u) (huK : u 1 ≤ K)
    (t : unitInterval) : ⌊u t⌋₊ ≤ K := Nat.floor_le_of_le ((hu t.2.2).trans huK)

theorem aemeasurable_interpolatedProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : ℕ → Ω → E} {K : ℕ} (hX : ∀ j < K, AEStronglyMeasurable (X j) μ) (u : C(unitInterval, ℝ)) :
    AEMeasurable (fun ω => interpolatedProcess (fun j => X j ω) K u) μ := by
  have h1 : ∀ j, AEStronglyMeasurable (if j < K then X j else 0) μ := fun j => by
    split_ifs with h
    · exact hX j h
    · exact aestronglyMeasurable_zero
  refine (measurable_interpolatedProcess (X := fun j => (h1 j).mk _) (fun j =>
    (h1 j).stronglyMeasurable_mk.measurable) K u).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 fun j => (h1 j).ae_eq_mk] with ω hω
  ext t
  simp only [interpolatedProcess, ContinuousMap.coe_mk, interpolatedSum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← hω j, ite_eq_left (Finset.mem_range.1 hj)]

/-- If the largest summand tends to zero in probability, the interpolated path is uniformly close in
probability to the partial sums. -/
theorem tendsto_measure_interpolatedProcess_of_max
    (hmax : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t ∈ Finset.Ico 0 (K n : ℤ), ε ≤ ‖X n t ω‖}) l (𝓝 0))
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ∃ t, ε ≤ dist (interpolatedProcess (fun j => X n j ω) (K n) (u n) t)
      (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) ⌊u n t⌋₊)}) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmax _ (half_pos hε))
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  obtain ⟨t, ht⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hcon
  have h1 := norm_interpolatedSum_sub_le (x := fun j => X n j ω) (K := K n) (u := u n t)
    ((hu0 n).trans (hu n t.2.1)) ((hu n t.2.2).trans (huK n)) (half_pos hε).le
    fun j hj => (hcon j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).le
  rw [prefixSum_Ico _ (floor_clock_le (hu n) (huK n) t), dist_eq_norm] at ht
  exact absurd (ht.trans h1) (by linarith)

/-- The interpolated path is uniformly close in probability to the partial sums. -/
theorem _root_.LongRunVariance.ShortRange.tendsto_measure_interpolatedProcess
    (hX : ShortRange l μ (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ∃ t, ε ≤ dist (interpolatedProcess (fun j => X n j ω) (K n) (u n) t)
      (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) ⌊u n t⌋₊)}) l (𝓝 0) :=
  tendsto_measure_interpolatedProcess_of_max (fun _ hε =>
    hX.tendsto_measure_exists_norm_ge hc (fun _ _ ht => (Finset.mem_Ico.1 ht).1) hε) hu hu0 huK hε

/-- **Functional central limit theorem for interpolated partial sums of short-range dependent random
vectors.** The hypothesis on the variance concerns the rows `X n s`, `s < ⌊u n t⌋₊`; it follows from
laws of large numbers at fixed lags and the convergence of the variances of the partial sums
(`hasLongRunLimit_of_rowSumCovariance`). -/
theorem _root_.LongRunVariance.ShortRange.tendstoInDistribution_interpolatedProcess
    [l.IsCountablyGenerated] (hX : ShortRange l μ (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {Q : unitInterval → E → ℝ} (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, HasLongRunLimit l μ (fun n => Finset.Ico 0 (⌊u n t⌋₊ : ℤ)) X (directionForm v)
      fun _ _ => Q t v)
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q) :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l id μ ν := by
  have hm := hX.memLp
  refine hX.tendstoInDistribution hc (fun n t ht => (Finset.mem_Ico.1 ht).1)
    (T := fun n t => ⌊u n t⌋₊) (fun n s t hst => Nat.floor_mono (hu n hst)) hQc (fun t v => ?_) hν
    (fun n => aemeasurable_interpolatedProcess (X := fun j => X n j) (fun j hj =>
      (hm n j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).aestronglyMeasurable) _)
    fun ε hε => hX.tendsto_measure_interpolatedProcess hc hu hu0 huK hε
  simpa only [filter_Ico_lt (floor_clock_le (hu _) (huK _) t)] using hQ t v

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Functional central limit theorem for interpolated partial sums of real short-range dependent
arrays.** The limit is `W ∘ η`, where `η t` is the limit of the long-run variances up to `⌊u n t⌋₊`. -/
theorem _root_.LongRunVariance.ShortRange.tendstoInDistribution_interpolatedProcess_timeChange
    [l.IsCountablyGenerated] {X : ∀ n, ℤ → Ω n → ℝ}
    (hX : ShortRange l μ (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {η : unitInterval → ℝ≥0} (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, HasLongRunLimit l μ (fun n => Finset.Ico 0 (⌊u n t⌋₊ : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ)
      fun _ _ => (η t : ℝ))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P := by
  have hm := hX.memLp
  refine hX.tendstoInDistribution_timeChange hc (fun n t ht => (Finset.mem_Ico.1 ht).1)
    (T := fun n t => ⌊u n t⌋₊) (fun n s t hst => Nat.floor_mono (hu n hst)) hηc hηm (fun t => ?_)
    hW hWm hWc
    (fun n => aemeasurable_interpolatedProcess (X := fun j => X n j) (fun j hj =>
      (hm n j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).aestronglyMeasurable) _)
    fun ε hε => hX.tendsto_measure_interpolatedProcess hc hu hu0 huK hε
  simpa only [filter_Ico_lt (floor_clock_le (hu _) (huK _) t)] using hQ t

end Interpolated

/-! ### The condition on the variance through the variances of the partial sums -/

section Variance

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}

/-- For real arrays: laws of large numbers for the sample autocovariances at fixed lags and the
convergence of the variances of the sums give the condition on the variance. -/
theorem hasLongRunLimit_of_integral_sq {X : ∀ n, ℤ → Ω n → ℝ} (hX : ShortRange l μ I c X)
    (hlag : ∀ h, Tendsto (fun n => ∫ ω, ‖lagForm (I n) h (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) ∂μ n‖ ∂μ n) l (𝓝 0)) {v : ℝ}
    (hv : Tendsto (fun n => ∫ ω, (∑ t ∈ I n, X n t ω) ^ 2 ∂μ n) l (𝓝 v)) :
    HasLongRunLimit l μ I X (ContinuousLinearMap.mul ℝ ℝ) fun _ _ => v := by
  refine hasLongRunLimit_of_rowSumCovariance hX (fun h => .of_tendsto_integral_norm (fun n =>
    (integrable_lagForm h _ (hX.memLp n)).sub (integrable_const _)) (hlag h)) (hv.congr fun n => ?_)
  rw [rowSumCovariance_eq_integral _ (hX.memLp n)]
  simp only [ContinuousLinearMap.mul_apply', sq]

/-- For random vectors: the same in the direction `v`. -/
theorem hasLongRunLimit_of_integral_inner_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : ∀ n, ℤ → Ω n → E} (hX : ShortRange l μ I c X) {v : E}
    (hlag : ∀ h, Tendsto (fun n => ∫ ω, ‖lagForm (I n) h (directionForm v) (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h (directionForm v) (fun t => X n t ω) ∂μ n‖ ∂μ n) l (𝓝 0)) {q : ℝ}
    (hv : Tendsto (fun n => ∫ ω, ⟪v, ∑ t ∈ I n, X n t ω⟫_ℝ ^ 2 ∂μ n) l (𝓝 q)) :
    HasLongRunLimit l μ I X (directionForm v) fun _ _ => q := by
  refine hasLongRunLimit_of_rowSumCovariance hX (fun h => .of_tendsto_integral_norm (fun n =>
    (integrable_lagForm h _ (hX.memLp n)).sub (integrable_const _)) (hlag h)) (hv.congr fun n => ?_)
  rw [rowSumCovariance_eq_integral _ (hX.memLp n)]
  simp only [directionForm_apply, sq]

end Variance

end FunctionalLimit
