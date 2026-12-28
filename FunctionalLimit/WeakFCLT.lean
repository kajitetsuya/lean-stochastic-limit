/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.GaussianLimit
import FunctionalLimit.StableFCLT
import LongRunVariance.Stationary
import MartingaleLimit.VaryingSpaces

/-!
# Functional central limit theorem for short-range dependent arrays, weak form

The rows of the array can live on different probability spaces and the filtrations need not be related, as
in the usual formulation for near-epoch dependent arrays. The variance process is then deterministic and
the conclusion is convergence in distribution in `C([0, 1], E)`. The proof moves the rows to one product
space and applies the stable form.

## Main results

* `ShortRange.tendstoInDistribution`: convergence to the law of a Gaussian martingale.
* `ShortRange.tendstoInDistribution_timeChange`: real arrays; the limit is `W ∘ η`, a Brownian motion
  run by the variance function `η`.
* `ShortRange.tendstoInDistribution_brownian`: vectors; the limit is `t ↦ ∑ᵢ W i (η t) • a i` with
  independent Brownian motions `W i`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

section Pullback

variable {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂} {P : Measure Ω₁}
  {μ : Measure Ω₂} [IsProbabilityMeasure P] [IsProbabilityMeasure μ] {φ : Ω₁ → Ω₂}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {I : Finset ℤ} {b c : ℤ → ℝ} {X : ℤ → Ω₂ → E} {D : ℤ → ℤ → Ω₂ → E}

/-- The pullback of a filtration indexed by `ℤ` by a measurable map. -/
def pullbackFiltration (ℱ : Filtration ℤ m₂) (hφ : Measurable φ) : Filtration ℤ m₁ where
  seq k := (ℱ k).comap φ
  mono' _ _ h := MeasurableSpace.comap_mono (ℱ.mono h)
  le' k := (MeasurableSpace.comap_mono (ℱ.le k)).trans hφ.comap_le

theorem _root_.LongRunVariance.IsMartingaleDecomp.comp_measurePreserving {ℱ : Filtration ℤ m₂}
    (hX : IsMartingaleDecomp μ ℱ I b c X D) (hφ : MeasurePreserving φ P μ) :
    IsMartingaleDecomp P (pullbackFiltration ℱ hφ.measurable) I b c (fun t => X t ∘ φ)
      fun t j => D t j ∘ φ where
  memLp t ht := (hX.memLp t ht).comp_measurePreserving hφ
  isMartingaleDifference j :=
    { memLp := fun t ht => ((hX.isMartingaleDifference j).memLp t ht).comp_measurePreserving hφ
      stronglyMeasurable := fun t ht =>
        ((hX.isMartingaleDifference j).stronglyMeasurable t ht).comp_measurable (comap_measurable φ)
      condExp_eq_zero := fun t ht =>
        (condExp_comp_comap_vector hφ (ℱ.le _) (((hX.isMartingaleDifference j).memLp t ht).integrable one_le_two)).trans
          (hφ.quasiMeasurePreserving.ae_eq_comp ((hX.isMartingaleDifference j).condExp_eq_zero t ht)) }
  sum_le t ht J := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (hX.sum_le t ht J)
    rw [← integral_comp_measurePreserving hφ
      ((hX.isMartingaleDifference j).memLp t ht).norm.integrable_sq.aestronglyMeasurable]
    rfl
  tendsto t ht := by
    refine (hX.tendsto t ht).congr fun M => ?_
    have h : MemLp (fun ω => X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω) 2 μ :=
      (hX.memLp t ht).sub (hX.partial_memLp _ t ht)
    exact (integral_comp_measurePreserving hφ h.norm.integrable_sq.aestronglyMeasurable).symm

end Pullback

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ∀ n, ℤ → Ω n → E}

theorem IsShortRangeDecomp.comp_measurePreserving {ℱ : ∀ n, Filtration ℤ (mΩ n)} {b : ℤ → ℝ} {S : ℝ}
    {D : ∀ n, ℤ → ℤ → Ω n → E} (hX : IsShortRangeDecomp l μ ℱ I b S c X D) {Ω' : Type*}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P] {φ : ∀ n, Ω' → Ω n}
    (hφ : ∀ n, MeasurePreserving (φ n) P (μ n)) :
    IsShortRangeDecomp l (fun _ => P) (fun n => pullbackFiltration (ℱ n) (hφ n).measurable) I b S c
      (fun n t => X n t ∘ φ n) fun n t j => D n t j ∘ φ n where
  one_le := hX.one_le
  summable := hX.summable
  c_nonneg := hX.c_nonneg
  sum_le := hX.sum_le
  decomp n := (hX.decomp n).comp_measurePreserving (hφ n)
  lindeberg j η hη := by
    obtain ⟨K, hK⟩ := hX.lindeberg j η hη
    refine ⟨K, hK.mono fun n hn => le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_)) hn⟩
    have hD := ((hX.decomp n).isMartingaleDifference j).memLp t ht
    rw [(setIntegral_eq_integral_ite hD _).2,
      (setIntegral_eq_integral_ite (hD.comp_measurePreserving (hφ n)) _).2,
      ← integral_comp_measurePreserving (hφ n) (setIntegral_eq_integral_ite hD _).1.aestronglyMeasurable]
    rfl

/-- **Functional central limit theorem for short-range dependent arrays, weak form.** Let `X n t`,
`t ∈ I n ⊆ [0, ∞)`, satisfy the short-range dependence condition with sizes `c n t` that tend to zero
uniformly in `t`, and let `T n` be clocks that increase with `t ∈ [0, 1]`. Suppose that, for every `t`
and `v`, the Bartlett estimators of the long-run variance of `⟪v, X n s⟫`, `s < T n t`, converge in
probability to `Q t v`, first in `n` and then in the number of lags, where `Q t v` is continuous in `t`.
Then every continuous process that is uniformly close in probability to `t ↦ ∑_{s < T n t} X n s`
converges in distribution in `C([0, 1], E)` to the Gaussian martingale with variance function `Q`. -/
theorem _root_.LongRunVariance.ShortRange.tendstoInDistribution [l.IsCountablyGenerated]
    (hX : ShortRange l μ I c X) (hc : UniformlyNegligible l I c) (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) {Q : unitInterval → E → ℝ}
    (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, HasLongRunLimit l μ (fun n => (I n).filter (· < (T n t : ℤ))) X
      (directionForm v) fun _ _ => Q t v)
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q)
    {Z : ∀ n, Ω n → C(unitInterval, E)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (I n) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l id μ ν := by
  obtain ⟨ℱ, b, S, D, hX⟩ := shortRange_iff.1 hX
  set P : Measure (∀ n, Ω n) := Measure.infinitePi μ
  have hπ : ∀ n, MeasurePreserving (Function.eval n) P (μ n) := measurePreserving_eval_infinitePi μ
  set 𝒢 := fun n => precedingFiltration (pullbackFiltration (ℱ n) (hπ n).measurable)
  have hst := (hX.comp_measurePreserving hπ).stableTendsto (Q := fun t v _ => Q t v) hc hI hT
    (fun t v => stronglyMeasurable_const) (fun v => ae_of_all _ fun _ => hQc v)
    (fun t v ε hε δ hδ => (hQ t v ε hε δ hδ).mono fun M hM => hM.mono fun n hn =>
      le_trans ((hπ n).measure_preimage_le {ω | ε ≤ ‖weightedForm ((I n).filter (· < (T n t : ℤ)))
        (fun t s => bartlett M (s - t)) (directionForm v) (fun t => X n t ω) (fun t => X n t ω) -
          Q t v‖}) hn)
    (κ := @Kernel.const _ _ (limitSigmaAlgebra 𝒢 l) ContinuousMap.measurableSpace ν)
    (fun N v => ae_of_all _ fun _ => hν N v)
    (Z := fun n => Z n ∘ Function.eval n) (fun n => (hZm n).comp_quasiMeasurePreserving
      (hπ n).quasiMeasurePreserving) fun ε hε => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ ε hε)
        (fun _ => zero_le) fun n => le_trans (le_of_eq ?_) ((hπ n).measure_preimage_le _)
      rfl
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hZm measurable_id.aemeasurable]
  intro f
  have h1 := hst f (fun _ => 1) (integrable_const _) stronglyMeasurable_const
  simp only [one_mul, Kernel.const_apply, integral_const, probReal_univ, one_smul] at h1
  refine h1.congr fun n => ?_
  exact integral_comp_measurePreserving (hπ n)
    (f.continuous.measurable.comp_aemeasurable (hZm n)).aestronglyMeasurable

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- The function `η` as a clock in `[0, ∞)`. -/
theorem continuous_toNNReal_comp {η : unitInterval → ℝ} (hη : Continuous η) :
    Continuous fun t => (η t).toNNReal := continuous_real_toNNReal.comp hη

/-- **Functional central limit theorem for vectors.** If the long-run variance of `⟪v, X n s⟫` up to
`T n t` tends to `η t * ∑ᵢ ⟪a i, v⟫ ^ 2` for an increasing continuous function `η ≥ 0`, the limit is
`t ↦ ∑ᵢ W i (η t) • a i` with independent Brownian motions `W i`. For `η t = t` it is a Brownian motion
with covariance matrix `∑ᵢ a i ⊗ a i`. -/
theorem _root_.LongRunVariance.ShortRange.tendstoInDistribution_brownian [l.IsCountablyGenerated]
    (hX : ShortRange l μ I c X) (hc : UniformlyNegligible l I c) (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) {η : unitInterval → ℝ≥0}
    (hηc : Continuous η) (hηm : Monotone η) {d : Type*} [Fintype d] {a : d → E}
    (hQ : ∀ t v, HasLongRunLimit l μ (fun n => (I n).filter (· < (T n t : ℤ))) X
      (directionForm v) fun _ _ => η t * ∑ i, ⟪a i, v⟫_ℝ ^ 2)
    {W : d → ℝ≥0 → Ω' → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hWi : iIndepFun (fun i ω' t => W i t ω') P) (hWm : ∀ i t, Measurable (W i t))
    (hWc : ∀ i ω', Continuous fun t => W i t ω')
    {Z : ∀ n, Ω n → C(unitInterval, E)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (I n) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l (fun ω' => timeChangedBrownianPath hWc (fun _ _ => hηc) (fun i _ => a i) ((), ω'))
      μ P := by
  have hm := measurable_timeChangedBrownianPath_mk (a := fun i (_ : Unit) => a i) (C := fun _ t _ => η t) hWm hWc
    (fun _ _ => hηc) ()
  have h1 := isGaussianMartingaleLaw_map_timeChangedBrownianPath (a := fun i (_ : Unit) => a i)
    (C := fun _ t _ => η t) hW hWi hWm hWc (fun _ _ => hηc) (ω := ()) fun _ => hηm
  have : IsProbabilityMeasure (P.map fun ω' =>
      timeChangedBrownianPath hWc (fun _ _ => hηc) (fun i (_ : Unit) => a i) ((), ω')) := inferInstance
  have h2 := hX.tendstoInDistribution hc hI hT (Q := fun t v => η t * ∑ i, ⟪a i, v⟫_ℝ ^ 2)
    (fun v => (NNReal.continuous_coe.comp hηc).mul continuous_const) hQ
    (by simpa only [Finset.mul_sum] using h1) hZm hZ
  exact ⟨h2.forall_aemeasurable, hm.aemeasurable, by simpa using h2.tendsto⟩

/-- **Functional central limit theorem for real arrays.** If the long-run variance of `X n s`,
`s < T n t`, tends to `η t`, for an increasing continuous function `η ≥ 0`, the limit is `W ∘ η`, a
Brownian motion run by the clock `η`. -/
theorem _root_.LongRunVariance.ShortRange.tendstoInDistribution_timeChange [l.IsCountablyGenerated] {X : ∀ n, ℤ → Ω n → ℝ}
    (hX : ShortRange l μ I c X) (hc : UniformlyNegligible l I c) (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) {η : unitInterval → ℝ≥0}
    (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, HasLongRunLimit l μ (fun n => (I n).filter (· < (T n t : ℤ))) X
      (ContinuousLinearMap.mul ℝ ℝ) fun _ _ => (η t : ℝ))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω')
    {Z : ∀ n, Ω n → C(unitInterval, ℝ)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (I n) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ)))
      μ P := by
  have h := hX.tendstoInDistribution_brownian (d := Unit) (a := fun _ => (1 : ℝ)) hc hI hT hηc hηm
    (fun t v => ?_) (fun _ => hW) (iIndepFun.of_subsingleton) (fun _ => hWm) (fun _ => hWc) hZm hZ
  · refine h.congr (fun _ => .rfl) (.of_forall fun ω' => ?_)
    ext t; simp
  · simpa [mul_comm] using (hQ t).directionForm v

end FunctionalLimit
