/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.MartingaleCLT
import MartingaleLimit.RandomNorming

/-!
# The martingale central limit theorem of Hall and Heyde

Theorem 3.2 of Hall and Heyde (1980) assumes nested filtrations, `max |X| → 0` in probability,
`E max X²` bounded, and `∑ X² → η²` in probability with `η²` random. Here it is a special case of
`stableTendsto_gaussianKernel`, with convergence that is stable relative to the full σ-field.

## Main statements

* `exists_stableTendsto_of_nested`: nested filtrations and `E max |X| → 0`. The limit variance need
  not be assumed measurable for the limit σ-field, since it has a version that is.
* `exists_stableTendsto_of_nested_condLindeberg`: nested filtrations, conditional variances, and the
  conditional Lindeberg condition, which is Corollary 3.1 of Hall and Heyde (1980).
* `tendsto_setIntegral_cexp_of_nested`: Theorem 3.2 of Hall and Heyde (1980), in the form with
  characteristic functions on events.
* `stableTendsto_studentized`: `∑ X / √(∑ X²) → N(0, 1)` stably when the limit variance is positive.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open Complex (I exp)
open scoped ENNReal NNReal RealInnerProductSpace

namespace MartingaleLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Self-normalized (studentized) martingales**: if the conditional `L¹` Lindeberg condition
holds and `∑ X² → Q > 0` in probability, then `∑ X / √(∑ X²) → N(0, 1)` stably. -/
theorem stableTendsto_studentized {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X : ι → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l) {Q : Ω → ℝ}
    (hQm : Measurable[limitSigmaAlgebra ℱ l] Q) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) l Q) :
    StableTendsto μ (fun n ω => (∑ j ∈ Finset.range (K n), X n j ω) /
        √(∑ j ∈ Finset.range (K n), X n j ω ^ 2)) l
      (@Kernel.const Ω ℝ (limitSigmaAlgebra ℱ l) _ (gaussianReal 0 1)) := by
  have hm : ∀ n j, Measurable (X n j) := fun n j => ((hXm n j).mono ((ℱ n).le _)).measurable
  exact (stableTendsto_gaussianKernel hXm hX hmd hL hQm hQ).studentize limitSigmaAlgebra_le hQm hQ0
    (fun n => (Finset.measurable_fun_sum _ fun j _ => hm n j).aemeasurable)
    (fun n => (Finset.measurable_fun_sum _ fun j _ => (hm n j).pow_const 2).aemeasurable) hQ

variable {ℱ : ℕ → Filtration ℕ mΩ} {K : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}

/-- **Nested filtrations.** If `ℱ n k ≤ ℱ (n + 1) k`, the conditional `L¹` Lindeberg condition holds, and
`∑ X² → Q` in probability for martingale differences `X n j`, then `Q` has a version `Q'` such that
`∑ X → N(0, Q')` stably relative to the full σ-field. -/
theorem exists_stableTendsto_of_nested_condLindebergL1
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0)
    (hL : CondLindebergL1 X ℱ K μ atTop)
    {Q : Ω → ℝ} (hQ : TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) atTop Q)
    (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k) :
    ∃ (Q' : Ω → ℝ) (hQ' : Measurable Q'), Q =ᵐ[μ] Q' ∧
      StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) atTop
        (gaussianKernel (measurable_const (a := (0 : ℝ))) hQ') := by
  have hle : ∀ n k, ℱ n k ≤ limitSigmaAlgebra ℱ atTop :=
    le_limitSigmaAlgebra_of_nested fun k => monotone_nat_of_le_succ fun n => hnest n k
  have hsum : ∀ (V : ℕ → ℕ → Ω → ℝ), (∀ n j, StronglyMeasurable[ℱ n (j + 1)] (V n j)) → ∀ n,
      StronglyMeasurable[limitSigmaAlgebra ℱ atTop] fun ω => ∑ j ∈ Finset.range (K n), V n j ω :=
    fun V hV n => (stronglyMeasurable_partialSum (hV n) (K n)).mono (hle n _)
  obtain ⟨Q', hQ'm, hQQ'⟩ := exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure
    (Eventually.of_forall (hsum (fun n j ω => X n j ω ^ 2) fun n j => (hXm n j).pow 2)) hQ
  have h1 := stableTendsto_gaussianKernel hXm hX hmd hL hQ'm.measurable
    (hQ.congr_right hQQ')
  exact ⟨Q', hQ'm.measurable.mono limitSigmaAlgebra_le le_rfl, hQQ',
    h1.lift limitSigmaAlgebra_le (Eventually.of_forall fun n => (hsum X hXm n).measurable)⟩

/-- **Nested filtrations.** If `ℱ n k ≤ ℱ (n + 1) k`, `E max |X| → 0`, and `∑ X² → Q` in
probability for martingale differences `X n j`, then `Q` has a version `Q'` such that
`∑ X → N(0, Q')` stably relative to the full σ-field. -/
theorem exists_stableTendsto_of_nested
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0)
    (hmax : Tendsto (fun n => ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ∂μ) atTop (𝓝 0))
    {Q : Ω → ℝ} (hQ : TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) atTop Q)
    (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k) :
    ∃ (Q' : Ω → ℝ) (hQ' : Measurable Q'), Q =ᵐ[μ] Q' ∧
      StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) atTop
        (gaussianKernel (measurable_const (a := (0 : ℝ))) hQ') :=
  exists_stableTendsto_of_nested_condLindebergL1 hXm hX hmd
    (condLindebergL1_of_tendsto_lintegral_max hXm hX hmax) hQ hnest

/-- **Conditional variances and nested filtrations** (Hall and Heyde (1980), Corollary 3.1). If
`ℱ n k ≤ ℱ (n + 1) k`, the conditional Lindeberg condition holds, and `∑ E[X² | ℱ] → Q` in
probability for square-integrable martingale differences, then `Q` has a version `Q'` such that
`∑ X → N(0, Q')` stably relative to the full σ-field. -/
theorem exists_stableTendsto_of_nested_condLindeberg
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0)
    (hL : CondLindeberg X ℱ K μ atTop)
    {Q : Ω → ℝ} (hQ : TendstoInMeasure μ
      (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) atTop Q)
    (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k) :
    ∃ (Q' : Ω → ℝ) (hQ' : Measurable Q'), Q =ᵐ[μ] Q' ∧
      StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) atTop
        (gaussianKernel (measurable_const (a := (0 : ℝ))) hQ') := by
  have hle : ∀ n k, ℱ n k ≤ limitSigmaAlgebra ℱ atTop :=
    le_limitSigmaAlgebra_of_nested fun k => monotone_nat_of_le_succ fun n => hnest n k
  have hsum : ∀ (V : ℕ → ℕ → Ω → ℝ), (∀ n j, StronglyMeasurable[ℱ n (j + 1)] (V n j)) → ∀ n,
      StronglyMeasurable[limitSigmaAlgebra ℱ atTop] fun ω => ∑ j ∈ Finset.range (K n), V n j ω :=
    fun V hV n => (stronglyMeasurable_partialSum (hV n) (K n)).mono (hle n _)
  obtain ⟨Q', hQ'm, hQQ'⟩ := exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure
    (Eventually.of_forall fun n =>
      (stronglyMeasurable_compensator (Nat.le_succ (K n))).mono (hle n _)) hQ
  have h1 := stableTendsto_gaussianKernel_of_condLindeberg hXm hX hmd hL hQ'm.measurable
    (hQ.congr_right hQQ')
  exact ⟨Q', hQ'm.measurable.mono limitSigmaAlgebra_le le_rfl, hQQ',
    h1.lift limitSigmaAlgebra_le (Eventually.of_forall fun n => (hsum X hXm n).measurable)⟩

/-- **Hall and Heyde (1980), Theorem 3.2**, in stable form. Let `ℱ n` be nested filtrations and
`X n j` square-integrable martingale differences such that `max |X| → 0` in probability,
`∑ X² → η²` in probability, and `E max X²` is bounded. Then
`E[1_A exp (i t ∑ X)] → E[1_A exp (-η² t² / 2)]` for every `t` and every event `A`. -/
theorem tendsto_setIntegral_cexp_of_nested
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) {η2 : Ω → ℝ}
    (hmax : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ j < K n, ε < |X n j ω|}) atTop (𝓝 0))
    (hQ : ∀ ε > 0, Tendsto (fun n =>
      μ {ω | ε < |∑ j ∈ Finset.range (K n), X n j ω ^ 2 - η2 ω|}) atTop (𝓝 0))
    (hbdd : ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ n, ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ^ 2 ∂μ ≤ C)
    (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k) (t : ℝ) {A : Set Ω} (hA : MeasurableSet A) :
    Tendsto (fun n => ∫ ω in A,
      exp (((t * ∑ j ∈ Finset.range (K n), X n j ω : ℝ) : ℂ) * I) ∂μ) atTop
      (𝓝 (∫ ω in A, exp ((-(η2 ω * t ^ 2 / 2) : ℝ) : ℂ) ∂μ)) := by
  have hQ' : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) atTop η2 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hQ (ε / 2) (by positivity))
      (fun _ => zero_le) fun n => measure_mono fun ω (hω : ε ≤ ‖_‖) => ?_
    change ε / 2 < |_|
    exact lt_of_lt_of_le (half_lt_self hε) hω
  obtain ⟨C, hC, hC2⟩ := hbdd
  have hXs : ∀ n j, StronglyMeasurable (X n j) := fun n j => (hXm n j).mono ((ℱ n).le _)
  have hL1 := tendsto_lintegral_max_of_sq hXs
    (fun ε hε => (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).2 (hmax ε hε)) hC
    (Eventually.of_forall hC2)
  obtain ⟨Q, hQm, hQQ, hst⟩ := exists_stableTendsto_of_nested hXm
    (fun n j => (hX n j).integrable one_le_two) hmd hL1 hQ' hnest
  have hQ0 : ∀ᵐ ω ∂μ, 0 ≤ η2 ω := ae_nonneg_of_tendstoInMeasure hQ' (Eventually.of_forall fun n =>
    ae_of_all _ fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have key := hst.tendsto_charFun le_rfl
    (fun n => (Finset.measurable_fun_sum _ fun j _ => (hXs n j).measurable).aemeasurable) t
    (Y := A.indicator fun _ => 1) ((integrable_const 1).indicator hA)
    (stronglyMeasurable_const.indicator hA)
  have e : ∀ F : Ω → ℂ, ∫ ω, ((A.indicator (fun _ => (1 : ℝ)) ω : ℝ) : ℂ) * F ω ∂μ =
      ∫ ω in A, F ω ∂μ := fun F => by
    rw [← integral_indicator hA]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h : ω ∈ A <;> simp [h]
  simp only [e] at key
  have e2 : ∫ ω in A, charFun (gaussianKernel (measurable_const (a := (0 : ℝ))) hQm ω) t ∂μ =
      ∫ ω in A, exp ((-(η2 ω * t ^ 2 / 2) : ℝ) : ℂ) ∂μ := by
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hQ0, hQQ] with ω h1 h2
    rw [gaussianKernel_apply, charFun_gaussianReal, ← h2, Real.coe_toNNReal _ h1]
    congr 1
    push_cast
    ring
  rw [e2] at key
  simpa only [RCLike.inner_apply, conj_trivial] using key

end MartingaleLimit
