/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.CentralLimit
import StrongMixing.Array

/-!
# Functional central limit theorem for strongly mixing arrays

Let `X n t`, `0 ≤ t < K n`, be centered random vectors, not necessarily stationary, with strong mixing
coefficients at most `a n k` at distance `k`. This file assumes the Lindeberg condition, and that the
integrals over `(0, 2 a n k)` of the squared quantile functions of `‖X n t‖` are at most `c n ^ 2 * g k`,
where `∑ₖ g k < ∞` and `K n * c n ^ 2` is bounded. This is the condition of Doukhan, Massart, and Rio
(1994), uniformly in the array. If the variances of the partial sums up to the clock converge to a
continuous function, the partial sum process converges to a Gaussian process with independent increments;
for real arrays the limit is a Brownian motion with a changed clock.

Rio (2017, Theorem 4.4) allows more unequal second moments, but treats only sums of real variables, not
processes. The proof here is different: it goes through a martingale approximation.

## Main definitions

* `IsStrongMixingArray`: the conditions on the array.

## Main results

* `IsStrongMixingArray.isProjectiveArray`: these arrays satisfy the projective condition, so that the
  theorems of `StrongMixing.Projective` and `FunctionalLimit.MartingaleApprox` apply. This includes stable
  convergence to a mixture.
* `IsStrongMixingArray.tendsto_integral_bartlett_sub`: the law of large numbers for the Bartlett forms with
  a fixed number of lags.
* `IsStrongMixingArray.tendstoInDistribution_sum`: the central limit theorem for the sums.
* `IsStrongMixingArray.tendstoInDistribution_timeChange`,
  `IsStrongMixingArray.tendstoInDistribution_interpolatedProcess`,
  `IsStrongMixingArray.tendstoInDistribution_interpolatedProcess_timeChange`: the functional central limit
  theorem.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped InnerProductSpace ENNReal NNReal

namespace StrongMixing

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n)}
  {a : ι → ℕ → ℝ} {K : ι → ℕ} {c : ι → ℝ} {S : ℝ} {g : ℕ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {X : ∀ n, ℤ → Ω n → E}

/-- **Strongly mixing arrays under the condition of Doukhan, Massart, and Rio.** The random vector `X n t`,
`0 ≤ t < K n`, is centered and measurable for `𝒜 n t`, and the σ-fields of the past and the future of
`𝒜 n` at the distance `k` have a strong mixing coefficient of at most `a n k`, where the coefficient is the
supremum of `|P(A ∩ B) - P(A) P(B)|`. The integrals over `(0, 2 a n k)` of the squared quantile functions
of `‖X n t‖` are at most `c n ^ 2 * g k`, where `∑ₖ g k < ∞`, `K n * c n ^ 2 ≤ S`, and `c n → 0`. The
variables satisfy the Lindeberg condition. At the distance `0` one can take `a n 0 = 1 / 4`
(`alphaMixingLE_quarter`), or a larger value. -/
structure IsStrongMixingArray (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n))
    (a : ι → ℕ → ℝ) (K : ι → ℕ) (c : ι → ℝ) (S : ℝ) (g : ℕ → ℝ) (X : ∀ n, ℤ → Ω n → E) : Prop where
  le : ∀ n s, 𝒜 n s ≤ mΩ n
  mixing : ∀ n (k : ℕ) t, AlphaMixingLE (μ n) (pastSigmaAlgebra (𝒜 n) t) (futureSigmaAlgebra (𝒜 n) (t + k)) (a n k)
  g_nonneg : ∀ k, 0 ≤ g k
  summable : Summable g
  c_nonneg : ∀ n, 0 ≤ c n
  tendsto_c : Tendsto c l (𝓝 0)
  mul_sq_le : ∀ n, K n * c n ^ 2 ≤ S
  memLp : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), MemLp (X n t) 2 (μ n)
  stronglyMeasurable : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), StronglyMeasurable[𝒜 n t] (X n t)
  mean : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), ∫ ω, X n t ω ∂μ n = 0
  quantile_le : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), ∀ k,
    ∫⁻ u in Set.Ioo 0 (2 * a n k), normQuantile (μ n) (X n t) u ^ 2 ≤ ENNReal.ofReal (c n ^ 2 * g k)
  lindeberg : ∀ ε > 0, ∀ η > 0, ∀ᶠ n in l,
    ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (X n t) ≤ η

/-- The quantile functions of the components of a random vector. -/
theorem normQuantile_inner_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (v : E) (Y : Ω → E)
    (u : ℝ) : normQuantile μ (fun ω => ⟪v, Y ω⟫_ℝ) u ^ 2 ≤
      ENNReal.ofReal (‖v‖ ^ 2) * normQuantile μ Y u ^ 2 := by
  have h1 : normQuantile μ (fun ω => ⟪v, Y ω⟫_ℝ) u ≤ ‖v‖ₑ * normQuantile μ Y u := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp only [inner_zero_left, eNorm_zero, zero_mul]
      exact tailQuantile_le_of_ae_le (.of_forall fun ω => by simp) u
    · rw [normQuantile, normQuantile, ← tailQuantile_const_mul _ (by simpa using hv) eNorm_ne_top]
      refine tailQuantile_mono_ae (.of_forall fun ω => ?_) u
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
  refine (pow_le_pow_left h1 2).trans (le_of_eq ?_)
  rw [mul_pow, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

namespace IsStrongMixingArray

theorem isStrongMixingRow (hX : IsStrongMixingArray l μ 𝒜 a K c S g X) (n : ι) {k : ℕ} (hk : k ≤ K n) :
    IsStrongMixingRow (μ n) (𝒜 n) (a n) (c n) g (zeroPaddedIntRow k (X n)) := by
  have hsub : ∀ {t : ℤ}, t ∈ Finset.Ico 0 (k : ℤ) → t ∈ Finset.Ico 0 (K n : ℤ) := fun ht => by
    simp only [Finset.mem_Ico] at ht ⊢; omega
  refine ⟨hX.le n, hX.mixing n, hX.g_nonneg, hX.summable, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t j => ?_⟩ <;> by_cases h : t ∈ Finset.Ico 0 (k : ℤ)
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.memLp n t (hsub h)
  · rw [zeroPaddedIntRow_of_notMem h]; exact MemLp.zero'
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.stronglyMeasurable n t (hsub h)
  · rw [zeroPaddedIntRow_of_notMem h]; exact stronglyMeasurable_const
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.mean n t (hsub h)
  · rw [zeroPaddedIntRow_of_notMem h]; simp
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.quantile_le n t (hsub h) j
  · rw [zeroPaddedIntRow_of_notMem h]
    have h0 : ∀ u, normQuantile (μ n) (fun _ : Ω n => (0 : E)) u = 0 := fun u =>
      le_antisymm (tailQuantile_le_of_ae_le (.of_forall fun _ => by simp) u) zero_le
    simp [h0]

/-- **Strongly mixing arrays satisfy the projective condition.** -/
theorem isProjectiveArray (hX : IsStrongMixingArray l μ 𝒜 a K c S g X) :
    IsProjectiveArray l μ (fun n => pastFiltration (𝒜 n) (hX.le n)) K c S
      (fun q => 2 * Module.finrank ℝ E * tailSum g q) X where
  c_nonneg := hX.c_nonneg
  tendsto_c := hX.tendsto_c
  mul_sq_le := hX.mul_sq_le
  ρ_nonneg q := mul_nonneg (by positivity) (tailSum_nonneg hX.g_nonneg q)
  tendsto_ρ := by simpa using (tendsto_tailSum g).const_mul (2 * Module.finrank ℝ E : ℝ)
  memLp := hX.memLp
  stronglyMeasurable n t ht := (hX.stronglyMeasurable n t ht).mono (le_biSup (𝒜 n) (Set.mem_Iic.2 le_rfl))
  sum_le n q t ht := by
    have h1 := (hX.isStrongMixingRow n le_rfl).isProjectiveRow.sum_le q t (K n - t).toNat
    refine le_trans (le_of_eq ?_) h1
    simp only [Finset.mem_Ico] at ht
    refine Finset.sum_bij' (fun s _ => (s - t).toNat) (fun i _ => t + (i : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro s hs; simp only [Finset.mem_Ico] at hs; omega
    · intro i hi; simp only [Finset.mem_range] at hi; omega
    · intro s hs
      simp only [Finset.mem_Ico] at hs
      rw [show t + ((s - t).toNat : ℤ) = s by omega, zeroPaddedIntRow_of_mem (Finset.mem_Ico.2 ht),
        zeroPaddedIntRow_of_mem (Finset.mem_Ico.2 ⟨by omega, hs.2⟩)]
  lindeberg := hX.lindeberg

theorem isLindeberg (hX : IsStrongMixingArray l μ 𝒜 a K c S g X) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) :
    IsLindeberg l μ fun n => zeroPaddedIntRow (k n) (X n) where
  memLp n := (hX.isStrongMixingRow n (hk n)).memLp
  sum_le ε hε η hη := by
    classical
    filter_upwards [hX.lindeberg ε hε η hη] with n hn J
    refine le_trans ?_ hn
    have h0 : ∀ t ∉ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (k n) (X n) t) = 0 :=
      fun t ht => by rw [zeroPaddedIntRow_of_notMem ht]; simp [tailSecondMoment]
    calc _ ≤ ∑ t ∈ J ∪ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (k n) (X n) t) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
            tailSecondMoment_nonneg _ _ _
      _ = ∑ t ∈ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (k n) (X n) t) :=
          (Finset.sum_subset Finset.subset_union_right fun t _ ht => h0 t ht).symm
      _ = ∑ t ∈ Finset.Ico 0 (k n : ℤ), tailSecondMoment (μ n) ε (X n t) :=
          Finset.sum_congr rfl fun t ht => by rw [zeroPaddedIntRow_of_mem ht]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => by
          have := hk n; simp only [Finset.mem_Ico] at ht ⊢; omega) fun _ _ _ => tailSecondMoment_nonneg _ _ _

/-! ### The condition on the variance -/

/-- **The law of large numbers for the Bartlett form with a fixed number of lags** under strong mixing. -/
theorem tendsto_integral_bartlett_sub {X : ∀ n, ℤ → Ω n → ℝ} (hX : IsStrongMixingArray l μ 𝒜 a K c S g X)
    {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun n => ∫ ω, |weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) -
      ∫ ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) ∂μ n| ∂μ n) l (𝓝 0) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact tendsto_of_isEmpty
  have hS0 : 0 ≤ S := (by positivity : (0 : ℝ) ≤ K n₀ * c n₀ ^ 2).trans (hX.mul_sq_le n₀)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  let u : ∀ n, ℤ → Ω n → ℝ := fun n b => windowSum (zeroPaddedIntRow (k n) (X n)) (b - M + 1) M
  have hL : IsLindeberg l μ u := (hX.isLindeberg hk).sum_windowSum M
  have hu2 : ∀ n b, Integrable (fun ω => u n b ω ^ 2) (μ n) := fun n b => (hL.memLp n b).integrable_sq
  have e' : ∀ n ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) -
      ∫ ω, weightedForm (Finset.Ico 0 (k n : ℤ)) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) ∂μ n =
      (M : ℝ)⁻¹ * ∑ b ∈ Finset.Ico (0 : ℤ) ((k n + M : ℕ) : ℤ), (u n b ω ^ 2 - ∫ ω, u n b ω ^ 2 ∂μ n) := by
    intro n ω
    simp only [weightedForm_bartlett_eq_sum_windowSum hM (k n) (X n)]
    rw [integral_const_mul, integral_finsetSum _ fun b _ => hu2 n b, ← mul_sub, Finset.sum_sub_distrib]
  simp_rw [e', abs_mul, integral_const_mul]
  set A := 2 * M * √(S + M) * √(∑' j, windowCoeff M g j) with hA
  have hA0 : 0 ≤ A := by positivity
  rw [Metric.tendsto_nhds]
  intro θ hθ
  have hε : 0 < θ / (4 * (A + 1)) := by positivity
  filter_upwards [hL.sum_le _ hε (θ / 8) (by positivity), hX.tendsto_c.eventually (ge_mem_nhds zero_lt_one)]
    with n h1 h2
  have hc := hX.c_nonneg n
  have h3 := (hX.isStrongMixingRow n (hk n)).integral_abs_sum_sq_windowSum_sub_le hc M hε.le (k n + M) (h1 _)
  have h0 : 0 ≤ ∫ ω, |∑ b ∈ Finset.Ico (0 : ℤ) ((k n + M : ℕ) : ℤ),
      (u n b ω ^ 2 - ∫ ω, u n b ω ^ 2 ∂μ n)| ∂μ n := integral_nonneg fun _ => abs_nonneg _
  have h4 : c n * √((k n + M : ℕ) : ℝ) ≤ √(S + M) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h5 : (k n : ℝ) ≤ K n := by exact_mod_cast hk n
    have h6 : c n ^ 2 ≤ 1 := pow_le_one₀ hc h2
    push_cast
    nlinarith [hX.mul_sq_le n, sq_nonneg (c n)]
  have h7 : θ / (4 * (A + 1)) * (2 * M * (c n * √((k n + M : ℕ) : ℝ)) * √(∑' j, windowCoeff M g j)) ≤
      θ / 4 := by
    calc _ ≤ θ / (4 * (A + 1)) * A := by rw [hA]; gcongr
      _ ≤ θ / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have h8 : |(M : ℝ)⁻¹| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hM1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg _) h0)]
  refine (mul_le_of_le_one_left h0 h8).trans_lt (h3.trans_lt ?_)
  linarith

/-- For real strongly mixing arrays, the convergence of the variances of the partial sums gives the
condition on the variance. -/
theorem hasLongRunLimit {X : ∀ n, ℤ → Ω n → ℝ} (hX : IsStrongMixingArray l μ 𝒜 a K c S g X) {k : ι → ℕ}
    (hk : ∀ n, k n ≤ K n) {v : ℝ}
    (hv : Tendsto (fun n => ∫ ω, (∑ t ∈ Finset.Ico 0 (k n : ℤ), X n t ω) ^ 2 ∂μ n) l (𝓝 v)) :
    HasLongRunLimit l μ (fun n => Finset.Ico 0 (k n : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ) fun _ _ => v :=
  hX.isProjectiveArray.isMartingaleApproxArray.hasLongRunLimit_of_integral_sq hk
    (fun _ hM => hX.tendsto_integral_bartlett_sub hk hM) hv

/-- The components of a strongly mixing array of random vectors. -/
theorem innerLeft (hX : IsStrongMixingArray l μ 𝒜 a K c S g X) (v : E) :
    IsStrongMixingArray l μ 𝒜 a K (fun n => ‖v‖ * c n) (‖v‖ ^ 2 * S) g fun n t ω => ⟪v, X n t ω⟫_ℝ := by
  refine ⟨hX.le, hX.mixing, hX.g_nonneg, hX.summable, fun n => mul_nonneg (norm_nonneg v) (hX.c_nonneg n),
    ?_, fun n => ?_, fun n t ht => (hX.memLp n t ht).const_inner v,
    fun n t ht => stronglyMeasurable_const.inner (hX.stronglyMeasurable n t ht), fun n t ht => ?_,
    fun n t ht k => ?_, fun ε hε η hη => ?_⟩
  · simpa using hX.tendsto_c.const_mul ‖v‖
  · rw [mul_pow]
    calc _ = ‖v‖ ^ 2 * (K n * c n ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hX.mul_sq_le n) (sq_nonneg _)
  · rw [integral_inner ((hX.memLp n t ht).integrable one_le_two), hX.mean n t ht, inner_zero_right]
  · refine (lintegral_mono fun u => normQuantile_inner_sq_le (μ n) v (X n t) u).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow, mul_assoc, ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul_right (hX.quantile_le n t ht k) _
  · filter_upwards [hX.lindeberg (ε / (‖v‖ + 1)) (by positivity) (η / (‖v‖ ^ 2 + 1)) (by positivity)]
      with n hn
    refine (Finset.sum_le_sum fun t ht => tailSecondMoment_inner_le v (hX.memLp n t ht) ε).trans ?_
    rw [← Finset.mul_sum]
    rw [le_div_iff₀ (by positivity)] at hn
    have h3 : 0 ≤ ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) (ε / (‖v‖ + 1)) (X n t) :=
      Finset.sum_nonneg fun _ _ => tailSecondMoment_nonneg _ _ _
    nlinarith

/-- For random vectors, the convergence of the variances of the partial sums in the direction `v` gives
the condition on the variance in that direction. -/
theorem hasLongRunLimit_directionForm (hX : IsStrongMixingArray l μ 𝒜 a K c S g X)
    {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) {v : E} {q : ℝ}
    (hv : Tendsto (fun n => ∫ ω, ⟪v, ∑ t ∈ Finset.Ico 0 (k n : ℤ), X n t ω⟫_ℝ ^ 2 ∂μ n) l (𝓝 q)) :
    HasLongRunLimit l μ (fun n => Finset.Ico 0 (k n : ℤ)) X (directionForm v) fun _ _ => q :=
  (hX.innerLeft v).hasLongRunLimit hk (by simpa only [inner_sum] using hv)

/-! ### Central limit theorems -/

/-- **Central limit theorem for real strongly mixing arrays**: if the variances of the sums converge to
`v`, the sums converge in distribution to `N(0, v)`. -/
theorem tendstoInDistribution_sum [l.IsCountablyGenerated] {X : ∀ n, ℤ → Ω n → ℝ}
    (hX : IsStrongMixingArray l μ 𝒜 a K c S g X) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) {v : ℝ≥0}
    (hv : Tendsto (fun n => ∫ ω, (∑ t ∈ Finset.Ico 0 (k n : ℤ), X n t ω) ^ 2 ∂μ n) l (𝓝 (v : ℝ))) :
    TendstoInDistribution (fun n ω => ∑ s ∈ Finset.Ico 0 (k n : ℤ), X n s ω) l id μ (gaussianReal 0 v) :=
  hX.isProjectiveArray.isMartingaleApproxArray.tendstoInDistribution_sum hk (hX.hasLongRunLimit hk hv)

variable [l.IsCountablyGenerated] {u : ι → C(unitInterval, ℝ)}

/-- **Functional central limit theorem for strongly mixing arrays of random vectors**: if the variances of
`⟪v, ∑_{s < ⌊u n t⌋₊} X n s⟫` converge to `Q t v`, a continuous function of `t`, the interpolated partial
sum process converges in `C([0, 1], E)` to the Gaussian process with independent increments and variance
function `Q`. -/
theorem tendstoInDistribution_interpolatedProcess [MeasurableSpace E] [BorelSpace E]
    (hX : IsStrongMixingArray l μ 𝒜 a K c S g X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {Q : unitInterval → E → ℝ} (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, Tendsto (fun n => ∫ ω, ⟪v, ∑ s ∈ Finset.Ico 0 (⌊u n t⌋₊ : ℤ), X n s ω⟫_ℝ ^ 2 ∂μ n) l
      (𝓝 (Q t v)))
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q) :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l id μ ν :=
  hX.isProjectiveArray.tendstoInDistribution_interpolatedProcess hu hu0 huK hQc (fun t v =>
    hX.hasLongRunLimit_directionForm (fun n => floor_clock_le (hu n) (huK n) t) (hQ t v)) hν

variable {X : ∀ n, ℤ → Ω n → ℝ} {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'}
  [IsProbabilityMeasure P] {η : unitInterval → ℝ≥0} {W : ℝ≥0 → Ω' → ℝ}

/-- **Functional central limit theorem for real strongly mixing arrays.** Let `T n` be clocks that
increase with `t ∈ [0, 1]`. If the variances of `∑_{s < T n t} X n s` converge to `η t`, where `η` is
continuous, then every continuous process that is uniformly close in probability to these partial sums
converges in `C([0, 1])` to `W ∘ η`, where `W` is a Brownian motion. -/
theorem tendstoInDistribution_timeChange (hX : IsStrongMixingArray l μ 𝒜 a K c S g X)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) (hTK : ∀ n t, T n t ≤ K n)
    (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, Tendsto (fun n => ∫ ω, (∑ s ∈ Finset.Ico 0 (T n t : ℤ), X n s ω) ^ 2 ∂μ n) l
      (𝓝 (η t : ℝ)))
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    {Z : ∀ n, Ω n → C(unitInterval, ℝ)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P :=
  hX.isProjectiveArray.isMartingaleApproxArray.tendstoInDistribution_timeChange hT hηc hηm (fun t => by
    simp only [filter_Ico_lt (hTK _ t)]
    exact hX.hasLongRunLimit (fun n => hTK n t) (hQ t)) hW hWm hWc hZm hZ

/-- **Functional central limit theorem for interpolated partial sums of real strongly mixing arrays.** -/
theorem tendstoInDistribution_interpolatedProcess_timeChange (hX : IsStrongMixingArray l μ 𝒜 a K c S g X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, Tendsto (fun n => ∫ ω, (∑ s ∈ Finset.Ico 0 (⌊u n t⌋₊ : ℤ), X n s ω) ^ 2 ∂μ n) l
      (𝓝 (η t : ℝ)))
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P :=
  hX.tendstoInDistribution_timeChange (T := fun n t => ⌊u n t⌋₊)
    (fun n s t hst => Nat.floor_mono (hu n hst)) (fun n t => floor_clock_le (hu n) (huK n) t) hηc hηm hQ
    hW hWm hWc (fun n => aemeasurable_interpolatedProcess (X := fun j => X n j) (fun j hj =>
      (hX.memLp n j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).aestronglyMeasurable) _)
    fun ε hε => hX.isProjectiveArray.tendsto_measure_interpolatedProcess hu hu0 huK hε

end IsStrongMixingArray

end StrongMixing
