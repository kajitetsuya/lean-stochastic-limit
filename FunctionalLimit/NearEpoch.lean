/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.PartialSums
import LongRunVariance.NearEpoch

/-!
# Functional central limit theorem under near-epoch dependence

Let `X n s`, `0 ≤ s < K n`, be an array with mean zero that is near-epoch dependent in `L²`, of size
`-1/2`, on a strong mixing array of size `-p / (p - 2)`, with `p > 2` moments. The partial sums run by
the clock `u n` converge to a time-changed Brownian motion, or a Gaussian martingale for random vectors,
as soon as the variances of the partial sums converge to a continuous function.

This is the setting of Davidson, *Stochastic Limit Theory* (2nd ed., 2021), Theorems 31.5 and 31.9, and of
the general clocks in his Section 31.5. In place of his conditions on the constants,
`sup n max c² < ∞` and the equicontinuity of `∑ c²` over short intervals, we ask only that `max c`
tend to zero and `∑ c²` be bounded: the equicontinuity of the paths follows from the convergence of the
variances to a continuous function.

## Main results

* `tendstoInDistribution_of_nearEpoch`: real arrays, limit `W ∘ η`.
* `tendstoInDistribution_of_nearEpoch_vector`: random vectors, limit a Gaussian martingale.
* `tendstoInDistribution_timeChange_of_nearEpoch`, `tendstoInDistribution_clock_of_nearEpoch_vector`: clocks with
  integer values that may jump, and every continuous process that is close to the partial sums.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

/-- Uniformly negligible sizes are bounded by a sequence that tends to zero. -/
theorem UniformlyNegligible.exists_tendsto {ι : Type*} {l : Filter ι} {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
    (hc : UniformlyNegligible l I c) (hc0 : ∀ n t, 0 ≤ c n t) :
    ∃ r : ι → ℝ, (∀ n, ∀ t ∈ I n, c n t ^ 2 ≤ r n) ∧ Tendsto r l (𝓝 0) := by
  refine ⟨fun n => ((I n).sup fun t => (c n t).toNNReal : ℝ≥0) ^ 2, fun n t ht => ?_, ?_⟩
  · refine pow_le_pow_left₀ (hc0 n t) ?_ 2
    rw [← Real.coe_toNNReal _ (hc0 n t)]
    exact_mod_cast Finset.le_sup (f := fun t => (c n t).toNNReal) ht
  · suffices h : Tendsto (fun n => (((I n).sup fun t => (c n t).toNNReal : ℝ≥0) : ℝ)) l (𝓝 0) by
      simpa using h.pow 2
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    have : ((I n).sup fun t => (c n t).toNNReal) ≤ (ε / 2).toNNReal :=
      Finset.sup_le fun t ht => Real.toNNReal_le_toNNReal (hn t ht)
    calc _ ≤ (((ε / 2).toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast this
      _ = _ := Real.coe_toNNReal _ (half_pos hε).le

theorem UniformlyNegligible.const_mul {ι : Type*} {l : Filter ι} {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
    (hc : UniformlyNegligible l I c) {A : ℝ} (hA : 0 < A) : UniformlyNegligible l I fun n t => A * c n t := by
  intro ε hε
  filter_upwards [hc (ε / A) (by positivity)] with n hn t ht
  have := hn t ht
  rwa [le_div_iff₀ hA, mul_comm] at this

theorem UniformlyNegligible.subset {ι : Type*} {l : Filter ι} {I I' : ι → Finset ℤ} {c : ι → ℤ → ℝ}
    (hc : UniformlyNegligible l I c) (h : ∀ n, I' n ⊆ I n) : UniformlyNegligible l I' c :=
  fun ε hε => (hc ε hε).mono fun n hn t ht => hn t (h n ht)

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

theorem _root_.LongRunVariance.ShortRange.subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {I I' : ι → Finset ℤ} {c : ι → ℤ → ℝ}
    {X : ∀ n, ℤ → Ω n → E} (hX : ShortRange l μ I c X) (h : ∀ n, I' n ⊆ I n) :
    ShortRange l μ I' c X := by
  obtain ⟨ℱ, b, S, D, hX⟩ := shortRange_iff.1 hX
  exact (hX.subset h).shortRange

section NearEpoch

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  {𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n)} {α : ℕ → ℝ} {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {X : ∀ n, ℤ → Ω n → E}

/-- **Mean-zero arrays that are near-epoch dependent on a strong mixing array**: the conditions of
`exists_shortRange_of_nearEpoch`. The array has `p > 2` moments with `L^p` norms at most `c n t`, the
approximation errors are of size `-1/2`, and the mixing coefficients are of size `-p / (p - 2)`. -/
structure IsNearEpochArray (μ : ∀ n, Measure (Ω n)) (𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n)) (α : ℕ → ℝ)
    (p ε Cα Cν S : ℝ) (I : ι → Finset ℤ) (c : ι → ℤ → ℝ) (X : ∀ n, ℤ → Ω n → E) : Prop where
  two_lt : 2 < p
  eps_pos : 0 < ε
  mix_pos : 0 < Cα
  le : ∀ n s, 𝒜 n s ≤ mΩ n
  mixing : ∀ n t (m : ℕ), StrongMixing.AlphaMixingLE (μ n) (pastSigmaAlgebra (𝒜 n) t) (futureSigmaAlgebra (𝒜 n) (t + m)) (α m)
  mixing_rate : ∀ m : ℕ, α m ≤ Cα * ((m : ℝ) + 1) ^ (-((1 + 2 * ε) / (1 - 2 / p)))
  c_nonneg : ∀ n t, 0 ≤ c n t
  sum_le : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S
  memLp : ∀ n, ∀ t ∈ I n, MemLp (X n t) (ENNReal.ofReal p) (μ n)
  moment_le : ∀ n, ∀ t ∈ I n, ∫ ω, ‖X n t ω‖ ^ p ∂μ n ≤ c n t ^ p
  mean : ∀ n, ∀ t ∈ I n, ∫ ω, X n t ω ∂μ n = 0
  approx : ∀ n, ∀ t ∈ I n, ∀ m : ℕ,
    ∫ ω, ‖X n t ω - (μ n)[X n t | windowSigmaAlgebra (𝒜 n) (t - m) (t + m)] ω‖ ^ 2 ∂μ n ≤
      (c n t * (Cν * ((m : ℝ) + 1) ^ (-(1 / 2 + ε)))) ^ 2

namespace IsNearEpochArray

variable {p ε Cα Cν S : ℝ}

theorem subset (h : IsNearEpochArray μ 𝒜 α p ε Cα Cν S I c X) {I' : ι → Finset ℤ}
    (hI : ∀ n, I' n ⊆ I n) : IsNearEpochArray μ 𝒜 α p ε Cα Cν S I' c X :=
  { h with
    sum_le := fun n => (Finset.sum_le_sum_of_subset_of_nonneg (hI n) fun _ _ _ => sq_nonneg _).trans
      (h.sum_le n)
    memLp := fun n t ht => h.memLp n t (hI n ht)
    moment_le := fun n t ht => h.moment_le n t (hI n ht)
    mean := fun n t ht => h.mean n t (hI n ht)
    approx := fun n t ht => h.approx n t (hI n ht) }

theorem exists_shortRange (h : IsNearEpochArray μ 𝒜 α p ε Cα Cν S I c X) :
    ∃ A, 1 ≤ A ∧ ShortRangeWith l μ (fun n => pastFiltration (𝒜 n) (h.le n)) I (fun n t => A * c n t) X :=
  exists_shortRange_of_nearEpoch h.le h.mixing h.two_lt h.eps_pos h.mix_pos h.mixing_rate h.c_nonneg
    h.sum_le h.memLp h.moment_le h.mean h.approx

/-- The law of large numbers for sample autocovariances. -/
theorem tendsto_integral_norm_lagForm (h : IsNearEpochArray μ 𝒜 α p ε Cα Cν S I c X)
    (hc : UniformlyNegligible l I c) (j : ℤ) (B : E →L[ℝ] E →L[ℝ] G) :
    Tendsto (fun n => ∫ ω, ‖lagForm (I n) j B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) j B (fun t => X n t ω) ∂μ n‖ ∂μ n) l (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · rw [filter_eq_bot_of_isEmpty l]; exact tendsto_bot
  have hp := h.two_lt
  have hε := h.eps_pos
  have hp0 : 0 < p := by linarith
  have hX2 : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n) := fun n t ht =>
    (h.memLp n t ht).mono_exponent (by
      rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hXp : ∀ n, ∀ t ∈ I n, Integrable (fun ω => ‖X n t ω‖ ^ p) (μ n) := fun n t ht => by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (h.memLp n t ht).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
  have hθ : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hcast : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hα0 : Tendsto α atTop (𝓝 0) := by
    exact squeeze_zero (fun m => (h.mixing n₀ 0 m).nonneg) h.mixing_rate (by
      simpa using ((tendsto_rpow_neg_atTop (show 0 < (1 + 2 * ε) / (1 - 2 / p) by positivity)).comp
        hcast).const_mul Cα)
  have hν0 : Tendsto (fun m : ℕ => (Cν * ((m : ℝ) + 1) ^ (-(1 / 2 + ε))) ^ 2 * |S|) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (show 0 < 1 / 2 + ε by positivity)).comp hcast).const_mul Cν
    simpa using (h1.pow 2).mul_const |S|
  obtain ⟨r, hr, hr0⟩ := hc.exists_tendsto h.c_nonneg
  refine tendsto_integral_norm_lagForm_of_nearEpoch h.le h.mixing hα0 h.c_nonneg h.sum_le
    (.of_forall hr) hr0 hX2 (aggregateUniformIntegrable_of_rpow hp h.c_nonneg h.sum_le hX2 hXp h.moment_le)
    (fun η hη => ?_) j B
  obtain ⟨m, hm⟩ := (hν0.eventually (ge_mem_nhds hη)).exists
  refine ⟨m, .of_forall fun n => ((Finset.sum_le_sum fun t ht => h.approx n t ht m).trans ?_).trans hm⟩
  simp_rw [mul_pow (c n _), mul_comm (c n _ ^ 2)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((h.sum_le n).trans (le_abs_self S)) (sq_nonneg _)

end IsNearEpochArray

theorem Ico_floor_subset {K : ι → ℕ} {u : ι → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n))
    (huK : ∀ n, u n 1 ≤ K n) (t : unitInterval) (n : ι) :
    Finset.Ico 0 (⌊u n t⌋₊ : ℤ) ⊆ Finset.Ico 0 (K n : ℤ) :=
  Finset.Ico_subset_Ico_right (by exact_mod_cast floor_clock_le (hu n) (huK n) t)

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]
  {K : ι → ℕ} {u : ι → C(unitInterval, ℝ)} {p ε Cα Cν S : ℝ}

/-- **Functional central limit theorem under near-epoch dependence**, for real arrays. The variances
of the partial sums up to `u n t` converge to `η t`, a continuous function. The limit is `W ∘ η`, which
is Brownian motion for `η t = t`. -/
theorem tendstoInDistribution_of_nearEpoch [l.IsCountablyGenerated] {X : ∀ n, ℤ → Ω n → ℝ}
    (hX : IsNearEpochArray μ 𝒜 α p ε Cα Cν S (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {η : unitInterval → ℝ≥0} (hηc : Continuous η) (hηm : Monotone η)
    (hη : ∀ t, Tendsto (fun n => ∫ ω, (∑ s ∈ Finset.Ico 0 (⌊u n t⌋₊ : ℤ), X n s ω) ^ 2 ∂μ n) l (𝓝 (η t)))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P := by
  obtain ⟨A, hA, hSR⟩ := hX.exists_shortRange (l := l)
  have hSR := hSR.shortRange
  refine hSR.tendstoInDistribution_interpolatedProcess_timeChange (hc.const_mul (by linarith)) hu hu0 huK
    hηc hηm (fun t => ?_) hW hWm hWc
  have hsub := Ico_floor_subset hu huK t
  exact hasLongRunLimit_of_integral_sq (hSR.subset hsub)
    (fun h => (hX.subset hsub).tendsto_integral_norm_lagForm (hc.subset hsub) h _) (hη t)

/-- **Functional central limit theorem under near-epoch dependence**, for random vectors. The variances
of `⟪v, ·⟫` of the partial sums up to `u n t` converge to `Q t v`, which is continuous in `t`. The limit
is the Gaussian martingale with variance function `Q`. -/
theorem tendstoInDistribution_of_nearEpoch_vector [l.IsCountablyGenerated] [MeasurableSpace E]
    [BorelSpace E] (hX : IsNearEpochArray μ 𝒜 α p ε Cα Cν S (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {Q : unitInterval → E → ℝ} (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, Tendsto (fun n => ∫ ω, ⟪v, ∑ s ∈ Finset.Ico 0 (⌊u n t⌋₊ : ℤ), X n s ω⟫_ℝ ^ 2 ∂μ n) l
      (𝓝 (Q t v)))
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q) :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l id μ ν := by
  obtain ⟨A, hA, hSR⟩ := hX.exists_shortRange (l := l)
  have hSR := hSR.shortRange
  refine hSR.tendstoInDistribution_interpolatedProcess (hc.const_mul (by linarith)) hu hu0 huK
    hQc (fun t v => ?_) hν
  have hsub := Ico_floor_subset hu huK t
  exact hasLongRunLimit_of_integral_inner_sq (hSR.subset hsub)
    (fun h => (hX.subset hsub).tendsto_integral_norm_lagForm (hc.subset hsub) h _) (hQ t v)

/-- **Functional central limit theorem under near-epoch dependence, for general clocks.** The clock `T n` has
integer values and may jump, and `Z n` is any continuous process that is uniformly close in probability to the partial
sums up to `T n t`. -/
theorem tendstoInDistribution_timeChange_of_nearEpoch [l.IsCountablyGenerated] {X : ∀ n, ℤ → Ω n → ℝ}
    (hX : IsNearEpochArray μ 𝒜 α p ε Cα Cν S (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) (hTK : ∀ n t, T n t ≤ K n)
    {η : unitInterval → ℝ≥0} (hηc : Continuous η) (hηm : Monotone η)
    (hη : ∀ t, Tendsto (fun n => ∫ ω, (∑ s ∈ Finset.Ico 0 (T n t : ℤ), X n s ω) ^ 2 ∂μ n) l (𝓝 (η t)))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω')
    {Z : ∀ n, Ω n → C(unitInterval, ℝ)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P := by
  obtain ⟨A, hA, hSR⟩ := hX.exists_shortRange (l := l)
  have hSR := hSR.shortRange
  refine hSR.tendstoInDistribution_timeChange (hc.const_mul (by linarith))
    (fun n t ht => (Finset.mem_Ico.1 ht).1) hT hηc hηm (fun t => ?_) hW hWm hWc hZm hZ
  simp only [filter_Ico_lt (hTK _ t)]
  have hsub : ∀ n, Finset.Ico 0 (T n t : ℤ) ⊆ Finset.Ico 0 (K n : ℤ) := fun n =>
    Finset.Ico_subset_Ico_right (by exact_mod_cast hTK n t)
  exact hasLongRunLimit_of_integral_sq (hSR.subset hsub)
    (fun h => (hX.subset hsub).tendsto_integral_norm_lagForm (hc.subset hsub) h _) (hη t)

/-- The version of `tendstoInDistribution_timeChange_of_nearEpoch` for random vectors: the variances of `⟪v, ·⟫`
of the partial sums up to `T n t` converge to `Q t v`. -/
theorem tendstoInDistribution_clock_of_nearEpoch_vector [l.IsCountablyGenerated] [MeasurableSpace E]
    [BorelSpace E] (hX : IsNearEpochArray μ 𝒜 α p ε Cα Cν S (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) (hTK : ∀ n t, T n t ≤ K n)
    {Q : unitInterval → E → ℝ} (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, Tendsto (fun n => ∫ ω, ⟪v, ∑ s ∈ Finset.Ico 0 (T n t : ℤ), X n s ω⟫_ℝ ^ 2 ∂μ n) l (𝓝 (Q t v)))
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q)
    {Z : ∀ n, Ω n → C(unitInterval, E)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l id μ ν := by
  obtain ⟨A, hA, hSR⟩ := hX.exists_shortRange (l := l)
  have hSR := hSR.shortRange
  refine hSR.tendstoInDistribution (hc.const_mul (by linarith)) (fun n t ht => (Finset.mem_Ico.1 ht).1) hT
    hQc (fun t v => ?_) hν hZm hZ
  simp only [filter_Ico_lt (hTK _ t)]
  have hsub : ∀ n, Finset.Ico 0 (T n t : ℤ) ⊆ Finset.Ico 0 (K n : ℤ) := fun n =>
    Finset.Ico_subset_Ico_right (by exact_mod_cast hTK n t)
  exact hasLongRunLimit_of_integral_inner_sq (hSR.subset hsub)
    (fun h => (hX.subset hsub).tendsto_integral_norm_lagForm (hc.subset hsub) h _) (hQ t v)

end NearEpoch

end FunctionalLimit
