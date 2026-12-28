/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.MartingaleApprox
import MartingaleLimit.StableSlutsky

/-!
# Central limit theorem for sums of dependent arrays

The functional central limit theorems of this library describe the whole path of partial sums, and their
limits are stated through a Gaussian process on `C([0, 1], E)`. This file has the version for the sums
themselves: under the same martingale approximation, `∑_{s < k n} X n s` converges to a normal
distribution if the long-run variance converges. No Gaussian process is needed in the statement.

## Main results

* `IsMartingaleApproxArray.stableTendsto_sum`: the sums of random vectors converge stably to a mixture of normal
  distributions, whose random covariance is the limit of the Bartlett estimators.
* `IsMartingaleApproxArray.stableTendsto_sum_gaussianKernel`: the case of real variables.
* `IsMartingaleApproxArray.tendstoInDistribution_sum`: the weak form with a normal limit `N(0, v)`, for rows on
  different probability spaces.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

section Stable

variable {ι : Type*} {l : Filter ι} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : ι → Filtration ℤ mΩ} {K : ι → ℕ} {c : ι → ℝ} {S τ : ℝ} {C ρ : ℕ → ℝ}

/-- **Central limit theorem for arrays with martingale approximations, stable form.** Suppose that, for
every `v`, the Bartlett estimators of the long-run variance of `⟪v, X n s⟫`, `s < k n`, converge in
probability to `Q v`, first in `n` and then in the number of lags. Then `∑_{s < k n} X n s` converges
stably to the kernel whose value at `ω` is the normal distribution with the covariance form `Q · ω`. -/
theorem IsMartingaleApproxArray.stableTendsto_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [l.IsCountablyGenerated]
    {X : ι → ℤ → Ω → E} {D : ℕ → ι → ℤ → Ω → E}
    (hX : IsMartingaleApproxArray l (fun _ => μ) ℱ K c S τ C ρ X D) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n)
    {Q : E → Ω → ℝ}
    (hQm : ∀ v, StronglyMeasurable[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l] (Q v))
    (hQ : ∀ v, HasLongRunLimit l (fun _ => μ) (fun n => Finset.Ico 0 (k n : ℤ)) X (directionForm v)
      fun _ => Q v)
    {κ : Kernel[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l] Ω E} [IsMarkovKernel κ]
    (hκ : ∀ v, ∀ᵐ ω ∂μ, charFun (κ ω) v = Complex.exp (-(Q v ω : ℂ) / 2)) :
    StableTendsto μ (fun n ω => ∑ s ∈ Finset.Ico 0 (k n : ℤ), X n s ω) l κ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact fun f Y _ _ => tendsto_of_isEmpty
  have hS := hX.S_nonneg (Classical.arbitrary ι)
  obtain ⟨L, hLc, hL, hP⟩ := hX.exists_filter
  have hsnd : Tendsto Prod.snd L l := hL.le
  suffices h : StableTendsto μ (fun p : ℕ × ι => fun ω => ∑ s ∈ Finset.Ico 0 (k p.2 : ℤ), X p.2 s ω) L κ by
    intro f Y hY hYm
    have := h f Y hY hYm
    have h1 := (tendsto_map'_iff (f := fun n => ∫ ω, Y ω *
      f (∑ s ∈ Finset.Ico 0 (k n : ℤ), X n s ω) ∂μ) (g := Prod.snd)).2 this
    rwa [hL] at h1
  have hlim := limitSigmaAlgebra_comp hL fun n => precedingFiltration (ℱ n)
  generalize limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l = m₀ at hQm κ hlim
  subst hlim
  have hrow : ∀ (p : ℕ × ι) ω, ∑ r ∈ Finset.range (k p.2), zeroPaddedRow (K p.2) (D p.1 p.2) r ω =
      ∑ s ∈ Finset.Ico 0 (k p.2 : ℤ), D p.1 p.2 s ω := fun p ω => by
    have h1 := sum_range_ite_eq (k p.2) (K p.2) fun s => D p.1 p.2 s ω
    rw [min_eq_left (hk p.2)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r < K p.2 <;> simp [zeroPaddedRow, h]
  have hL1 := hX.condLindebergL1_zeroPaddedRow (L := L) (fun i => (hP (i, 0)).mono fun p hp => hp.2.2.1)
    fun p => k p.2
  have hD : ∀ p : ℕ × ι, ∀ s ∈ Finset.Ico 0 (k p.2 : ℤ), MemLp (D p.1 p.2 s) 2 μ := fun p s hs =>
    (hX.isMartingaleDifference p.1 p.2).memLp s (by have := hk p.2; simp only [Finset.mem_Ico] at hs ⊢; omega)
  have hXs : ∀ p : ℕ × ι, ∀ s ∈ Finset.Ico 0 (k p.2 : ℤ), MemLp (X p.2 s) 2 μ := fun p s hs =>
    hX.memLp p.2 s (by have := hk p.2; simp only [Finset.mem_Ico] at hs ⊢; omega)
  have hM : StableTendsto μ (fun p : ℕ × ι => fun ω => ∑ r ∈ Finset.range (k p.2),
      zeroPaddedRow (K p.2) (D p.1 p.2) r ω) L κ := by
    refine stableTendsto_of_condLindebergL1 (X := fun p : ℕ × ι => zeroPaddedRow (K p.2) (D p.1 p.2))
      (K := fun p => k p.2) (ℱ := fun p => precedingFiltration (ℱ p.2)) (Q := Q) (κ := κ)
      (fun p r => (hX.isMartingaleDifference p.1 p.2).stronglyMeasurable_zeroPaddedRow r)
      (fun p r => ((hX.isMartingaleDifference p.1 p.2).memLp_zeroPaddedRow r).integrable one_le_two)
      (fun p r => (hX.isMartingaleDifference p.1 p.2).condExp_zeroPaddedRow r) ?_ ?_ (fun v => ?_) ?_
    · exact hL1
    · exact hQm
    swap
    · exact hκ
    -- the quadratic variation
    refine (tendstoInMeasure_quadraticVariation hX hL hS (fun j r => (hP (j, r)).mono fun p hp => hp.1)
      ((hP (0, 0)).mono fun p hp => hp.2.1) hk (directionForm v) (hQ v)).congr_left fun p =>
        ae_of_all _ fun ω => ?_
    have h1 := sum_range_ite_eq (k p.2) (K p.2) fun s =>
      directionForm v (D p.1 p.2 s ω) (D p.1 p.2 s ω)
    rw [min_eq_left (hk p.2)] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r < K p.2
    · simp only [zeroPaddedRow, h, ite_true, directionForm_apply, real_inner_comm, sq]
    · simp [zeroPaddedRow, h]
  -- the partial sums
  have hM' : StableTendsto μ (fun p : ℕ × ι => fun ω => ∑ s ∈ Finset.Ico 0 (k p.2 : ℤ),
      D p.1 p.2 s ω) L κ := by simpa only [hrow] using hM
  refine hM'.congr_of_sub limitSigmaAlgebra_le (fun p => Finset.aemeasurable_fun_sum _ fun s hs =>
    (hD p s hs).aestronglyMeasurable.aemeasurable) (fun p => Finset.aemeasurable_fun_sum _ fun s hs =>
      (hXs p s hs).aestronglyMeasurable.aemeasurable) ?_
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  filter_upwards [eventually_measure_windowSum_sub_le (fun j => (hP (j, 0)).mono fun p hp => hp.2.2.2) hε hδ]
    with p hp
  refine le_trans (measure_mono fun ω hω => ?_) hp
  refine ⟨k p.2, hk p.2, ?_⟩
  simpa only [windowSum, zero_add, Finset.sum_sub_distrib, Pi.zero_apply, sub_zero, Set.mem_ofPred_eq] using hω

/-- **Central limit theorem for real arrays with martingale approximations, stable form.** The limit is
the mixture of the normal distributions `N(0, Q ω)`. -/
theorem IsMartingaleApproxArray.stableTendsto_sum_gaussianKernel [l.IsCountablyGenerated]
    {X : ι → ℤ → Ω → ℝ} {D : ℕ → ι → ℤ → Ω → ℝ}
    (hX : IsMartingaleApproxArray l (fun _ => μ) ℱ K c S τ C ρ X D) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n)
    {Q : Ω → ℝ} (hQm : Measurable[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l] Q)
    (hQ0 : ∀ᵐ ω ∂μ, 0 ≤ Q ω)
    (hQ : HasLongRunLimit l (fun _ => μ) (fun n => Finset.Ico 0 (k n : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ)
      fun _ => Q) :
    StableTendsto μ (fun n ω => ∑ s ∈ Finset.Ico 0 (k n : ℤ), X n s ω) l (gaussianKernel
      (@measurable_const _ _ _ (limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l) (0 : ℝ)) hQm) := by
  refine hX.stableTendsto_sum hk (Q := fun v ω => v ^ 2 * Q ω)
    (fun v => (hQm.const_mul _).stronglyMeasurable) (fun v => by simpa using hQ.directionForm v)
    fun v => ?_
  filter_upwards [hQ0] with ω hω
  rw [gaussianKernel_apply, charFun_gaussianReal]
  congr 1
  rw [Real.coe_toNNReal _ hω]
  push_cast
  ring

end Stable

section Weak

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {K : ι → ℕ} {c : ι → ℝ} {S τ : ℝ} {C ρ : ℕ → ℝ}

/-- **Central limit theorem for real arrays with martingale approximations.** The rows can be defined on
different probability spaces. If the Bartlett estimators of the long-run variance converge in
probability to the constant `v`, first in `n` and then in the number of lags, then `∑_{s < k n} X n s`
converges in distribution to `N(0, v)`. -/
theorem IsMartingaleApproxArray.tendstoInDistribution_sum [l.IsCountablyGenerated]
    {X : ∀ n, ℤ → Ω n → ℝ} {D : ℕ → ∀ n, ℤ → Ω n → ℝ}
    (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) {v : ℝ≥0}
    (hQ : HasLongRunLimit l μ (fun n => Finset.Ico 0 (k n : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ)
      fun _ _ => (v : ℝ)) :
    TendstoInDistribution (fun n ω => ∑ s ∈ Finset.Ico 0 (k n : ℤ), X n s ω) l id μ (gaussianReal 0 v) := by
  set P : Measure (∀ n, Ω n) := Measure.infinitePi μ
  have hπ : ∀ n, MeasurePreserving (Function.eval n) P (μ n) := measurePreserving_eval_infinitePi μ
  have hst := (hX.comp_measurePreserving hπ).stableTendsto_sum_gaussianKernel hk (Q := fun _ => (v : ℝ))
    measurable_const (ae_of_all _ fun _ => v.2) fun ε hε δ hδ =>
      (hQ ε hε δ hδ).mono fun M hM => hM.mono fun n hn =>
        le_trans ((hπ n).measure_preimage_le {ω | ε ≤ ‖weightedForm (Finset.Ico 0 (k n : ℤ))
          (fun t s => bartlett M (s - t)) (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω)
            (fun t => X n t ω) - v‖}) hn
  have hSm : ∀ n, AEMeasurable (fun ω => ∑ s ∈ Finset.Ico 0 (k n : ℤ), X n s ω) (μ n) := fun n =>
    Finset.aemeasurable_fun_sum _ fun s hs => (hX.memLp n s (by
      have := hk n; simp only [Finset.mem_Ico] at hs ⊢; omega)).aestronglyMeasurable.aemeasurable
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hSm measurable_id.aemeasurable]
  intro f
  have h1 := hst f (fun _ => 1) (integrable_const _) stronglyMeasurable_const
  simp only [one_mul, gaussianKernel_apply, integral_const, probReal_univ, one_smul, Real.toNNReal_coe] at h1
  refine h1.congr fun n => ?_
  exact integral_comp_measurePreserving (hπ n)
    (f.continuous.measurable.comp_aemeasurable (hSm n)).aestronglyMeasurable

end Weak

end FunctionalLimit
