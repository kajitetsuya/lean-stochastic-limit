/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.PartialSums
import MartingaleLimit.FunctionalBrownian

/-!
# Stable functional central limit theorem for nested filtrations

`IsShortRangeDecomp.stableTendsto` asks that the variance process be measurable for the limit σ-field of the
filtrations. When the filtrations are nested, in particular when all rows are built from one sequence with
one filtration, this holds automatically: the variance process is a limit of quadratic variations of
martingale differences that are measurable for the limit σ-field. It is then also nonnegative and
increasing, and the convergence is stable relative to the full σ-field.

## Main results

* `IsShortRangeDecomp.exists_version_of_nested`: the variance process has a version with nonnegative, increasing,
  and continuous paths that is measurable for the limit σ-field.
* `ShortRangeWith.exists_stableTendsto_timeChange`: for real arrays with nested filtrations, the
  interpolated partial sums converge to `W ∘ C`, stably relative to the full σ-field, where `C` is the
  random limit of the long-run variances.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : ℕ → Filtration ℤ mΩ} {b : ℤ → ℝ} {S : ℝ} {c : ℕ → ℤ → ℝ}
  {X : ℕ → ℤ → Ω → ℝ} {D : ℕ → ℤ → ℤ → Ω → ℝ}

/-- For nested filtrations, the limit σ-field contains every `ℱ n k`. -/
theorem le_limitSigmaAlgebra_precedingFiltration (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k) (n : ℕ) (k : ℤ) :
    ℱ n k ≤ limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) atTop := by
  refine le_trans ((ℱ n).mono (show k ≤ ((k + 1).toNat : ℤ) - 1 by omega)) ?_
  exact le_limitSigmaAlgebra_of_nested (ℱ := fun n => precedingFiltration (ℱ n))
    (fun j => monotone_nat_of_le_succ fun n => hnest n _) n (k + 1).toNat

/-- The variables of a short-range dependent array are measurable for any σ-field that contains the
filtration, up to null sets. -/
theorem _root_.LongRunVariance.IsMartingaleDecomp.aestronglyMeasurable {ℱ : Filtration ℤ mΩ} {I : Finset ℤ}
    {b c : ℤ → ℝ} {X : ℤ → Ω → ℝ} {D : ℤ → ℤ → Ω → ℝ} (hX : IsMartingaleDecomp μ ℱ I b c X D)
    {m₀ : MeasurableSpace Ω} (hle : ∀ k, ℱ k ≤ m₀) {t : ℤ} (ht : t ∈ I) :
    AEStronglyMeasurable[m₀] (X t) μ := by
  have hS : ∀ M : ℕ, MemLp (fun ω => ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω) 2 μ := fun M =>
    memLp_finsetSum _ fun j _ => (hX.isMartingaleDifference j).memLp t ht
  have h1 : TendstoInMeasure μ (fun (M : ℕ) ω => ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω) atTop (X t) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have h2 := (hX.tendsto t ht).div_const (ε ^ 2)
    rw [zero_div] at h2
    have h3 := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at h3
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 h3) δ hδ] with M hM
    refine le_trans ?_ hM
    refine (measure_mono fun ω hω => ?_).trans
      (meas_ge_le_ofReal_integral_div ((hX.memLp t ht).sub (hS M)).norm.integrable_sq (pow_pos hε 2)) |>.trans
      (le_of_eq ?_)
    · have hω' : ε ≤ ‖∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω - X t ω‖ := hω
      simp only [Set.mem_ofPred_eq, Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_sub_rev]
      exact pow_le_pow_left₀ hε.le hω' 2
    · simp only [norm_pow, norm_norm, Pi.sub_apply]
  obtain ⟨g, hg, hgX⟩ := exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure (m₀ := m₀)
    (.of_forall fun M => Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      ((hX.isMartingaleDifference j).stronglyMeasurable t ht).mono (hle _)) h1
  exact ⟨g, hg, hgX⟩

/-- **A limit of increasing nonnegative processes.** Let `R t p`, `t ∈ [0, 1]`, be nonnegative,
increasing in `t`, and measurable for `m₀`, with limit `C t` in probability along `F`. If the paths of `C`
are almost surely continuous, then `C` has a version with nonnegative, increasing, and continuous paths
that is measurable for `m₀`. -/
theorem exists_version_of_tendstoInMeasure {κ : Type*} {F : Filter κ} [F.NeBot] [F.IsCountablyGenerated]
    {m₀ : MeasurableSpace Ω} {R : unitInterval → κ → Ω → ℝ} {C : unitInterval → Ω → ℝ}
    (hRm : ∀ t p, StronglyMeasurable[m₀] (R t p)) (hR0 : ∀ t p ω, 0 ≤ R t p ω)
    (hRm' : ∀ p ω, Monotone fun t => R t p ω) (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω)
    (hR : ∀ t, TendstoInMeasure μ (R t) F (C t)) :
    ∃ C' : unitInterval → Ω → ℝ≥0, (∀ t, Measurable[m₀] (C' t)) ∧ (∀ ω, Continuous fun t => C' t ω) ∧
      (∀ᵐ ω ∂μ, Monotone fun t => C' t ω) ∧ ∀ᵐ ω ∂μ, ∀ t, C t ω = C' t ω := by
  have hCm : ∀ t, AEStronglyMeasurable[m₀] (C t) μ := fun t => by
    obtain ⟨g, hg, hgC⟩ := exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure (m₀ := m₀)
      (.of_forall (hRm t)) (hR t)
    exact ⟨g, hg, hgC⟩
  obtain ⟨g, hgm, hg⟩ := exists_continuousMap_version hCm hCc
  -- nonnegative and increasing, first on a dense set
  let d := TopologicalSpace.denseSeq unitInterval
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  have h0 : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ C t ω := fun t => ae_nonneg_of_tendstoInMeasure (hR t)
    (.of_forall fun p => ae_of_all _ (hR0 t p))
  have h1 : ∀ s t, s ≤ t → ∀ᵐ ω ∂μ, C s ω ≤ C t ω := fun s t hst => by
    have h2 : TendstoInMeasure μ (fun p ω => R t p ω - R s p ω) F fun ω => C t ω - C s ω :=
      (hR t).sub (hR s)
    filter_upwards [ae_nonneg_of_tendstoInMeasure h2 (.of_forall fun p => ae_of_all _ fun ω =>
      sub_nonneg.2 (hRm' p ω hst))] with ω hω
    exact sub_nonneg.1 hω
  have h2 : ∀ᵐ ω ∂μ, ∀ i j, C (d i ⊓ d j) ω ≤ C (d i ⊔ d j) ω :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => h1 _ _ inf_le_sup
  have h3 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ C (d i) ω := ae_all_iff.2 fun i => h0 _
  have h4 : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ C t ω := by
    filter_upwards [h3, hCc] with ω h3 hc t
    exact hd.induction_on (p := fun t => 0 ≤ C t ω) t (isClosed_le continuous_const hc) h3
  have h5 : ∀ᵐ ω ∂μ, Monotone fun t => C t ω := by
    filter_upwards [h2, hCc] with ω h2 hc s t hst
    have h6 : ∀ p : unitInterval × unitInterval, C (p.1 ⊓ p.2) ω ≤ C (p.1 ⊔ p.2) ω := fun p =>
      (hd.prodMap hd).induction_on (p := fun p : unitInterval × unitInterval =>
        C (p.1 ⊓ p.2) ω ≤ C (p.1 ⊔ p.2) ω) p
        (isClosed_le (hc.comp (continuous_fst.inf continuous_snd))
          (hc.comp (continuous_fst.sup continuous_snd))) fun q => h2 q.1 q.2
    simpa [hst] using h6 (s, t)
  have h6 : ∀ᵐ ω ∂μ, ∀ t, C t ω = ((g ω t).toNNReal : ℝ) := by
    filter_upwards [hg, h4] with ω h7 h8 t
    rw [← h7 t, Real.coe_toNNReal _ (h8 t)]
  refine ⟨fun t ω => (g ω t).toNNReal, fun t =>
    measurable_real_toNNReal.comp ((continuous_eval_const t).measurable.comp hgm),
    fun ω => continuous_real_toNNReal.comp (g ω).continuous, ?_, h6⟩
  filter_upwards [h5, h6] with ω h7 h8 s t hst
  have := h7 hst
  simp only [h8] at this
  exact_mod_cast this

/-- **The limit of the long-run variances for nested filtrations.** If the long-run variances up to
`m n t` converge to `C t`, and the paths of `C` are almost surely continuous, then `C` has a version with
nonnegative, increasing, and continuous paths that is measurable for the limit σ-field. -/
theorem IsShortRangeDecomp.exists_version_of_nested {I : ℕ → Finset ℤ}
    (hX : IsShortRangeDecomp atTop (fun _ => μ) ℱ I b S c X D) (hc : UniformlyNegligible atTop I c)
    (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t) (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k)
    {m : ℕ → unitInterval → ℕ} (hm : ∀ n, Monotone (m n))
    {C : unitInterval → Ω → ℝ} (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω)
    (hC : ∀ t, HasLongRunLimit atTop (fun _ => μ) (fun n => (I n).filter (· < (m n t : ℤ))) X
      (ContinuousLinearMap.mul ℝ ℝ) fun _ => C t) :
    ∃ C' : unitInterval → Ω → ℝ≥0,
      (∀ t, Measurable[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) atTop] (C' t)) ∧
      (∀ ω, Continuous fun t => C' t ω) ∧ (∀ᵐ ω ∂μ, Monotone fun t => C' t ω) ∧
      ∀ᵐ ω ∂μ, ∀ t, C t ω = C' t ω := by
  refine exists_version_of_tendstoInMeasure (F := (atTop : Filter ℕ) ×ˢ (atTop : Filter ℕ))
    (fun t p => ?_) (fun t p ω => ?_) (fun p ω s t hst => ?_) hCc
    fun t => hX.tendstoInMeasure_quadraticVariation hc hI (hC t)
  · refine Finset.stronglyMeasurable_fun_sum _ fun s _ => ?_
    have h := (stronglyMeasurable_antidiagonalSum (hX.decomp p.2) (lagRange p.1) s).mono
      (le_limitSigmaAlgebra_precedingFiltration hnest p.2 _)
    exact h.mul h
  · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_right (by exact_mod_cast hm p.2 hst)) fun _ _ _ => mul_self_nonneg _

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Stable functional central limit theorem for nested filtrations.** Let the rows `X n s`,
`0 ≤ s < K n`, be short-range dependent relative to filtrations with `ℱ n k ≤ ℱ (n + 1) k`, for example
one filtration for all rows. If the long-run variances up to `⌊u n t⌋₊` converge in probability to `C t`,
and the paths of `C` are almost surely continuous, then `C` has a version `C'` with nonnegative and
continuous paths such that the interpolated partial sums converge to `W ∘ C'`, stably relative to the full
σ-field, with `W` a Brownian motion independent of the data. -/
theorem _root_.LongRunVariance.ShortRangeWith.exists_stableTendsto_timeChange {K : ℕ → ℕ}
    (hX : ShortRangeWith atTop (fun _ => μ) ℱ (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible atTop (fun n => Finset.Ico 0 (K n : ℤ)) c) (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k)
    {u : ℕ → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0)
    (huK : ∀ n, u n 1 ≤ K n) {C : unitInterval → Ω → ℝ} (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω)
    (hC : ∀ t, HasLongRunLimit atTop (fun _ => μ) (fun n => Finset.Ico 0 (⌊u n t⌋₊ : ℤ)) X
      (ContinuousLinearMap.mul ℝ ℝ) fun _ => C t)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ∃ (C' : unitInterval → Ω → ℝ≥0) (hCm' : ∀ t, Measurable (C' t))
      (hCc' : ∀ ω, Continuous fun t => C' t ω), (∀ᵐ ω ∂μ, ∀ t, C t ω = C' t ω) ∧
      StableTendsto μ (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) atTop
        (timeChangeKernel P hWm hWc hCm' hCc') := by
  obtain ⟨b, S, D, hX⟩ := shortRangeWith_iff.1 hX
  have hI : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), 0 ≤ t := fun n t ht => (Finset.mem_Ico.1 ht).1
  have hT : ∀ n, Monotone fun t => ⌊u n t⌋₊ := fun n s t hst => Nat.floor_mono (hu n hst)
  have hC' : ∀ t, HasLongRunLimit atTop (fun _ => μ)
      (fun n => (Finset.Ico 0 (K n : ℤ)).filter (· < (⌊u n t⌋₊ : ℤ))) X
      (ContinuousLinearMap.mul ℝ ℝ) fun _ => C t := fun t => by
    simpa only [filter_Ico_lt (floor_clock_le (hu _) (huK _) t)] using hC t
  obtain ⟨C', hCm', hCc', hCmono, hCC⟩ := hX.exists_version_of_nested hc hI hnest hT hCc hC'
  have hXm : ∀ n, ∀ j < K n, (j : ℤ) ∈ Finset.Ico 0 (K n : ℤ) := fun n j hj =>
    Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩
  have hZm : ∀ n, AEMeasurable (fun ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) μ := fun n =>
    aemeasurable_interpolatedProcess (X := fun j => X n j)
      (fun j hj => ((hX.decomp n).memLp _ (hXm n j hj)).aestronglyMeasurable) _
  have h := hX.stableTendsto hc hI hT (Q := fun t (v : ℝ) ω => v ^ 2 * C' t ω)
    (fun t v => ((hCm' t).coe_nnreal_real.const_mul _).stronglyMeasurable)
    (fun v => ae_of_all _ fun ω => (NNReal.continuous_coe.comp (hCc' ω)).const_mul _)
    (fun t v ε hε δ hδ => ((hC' t).directionForm v ε hε δ hδ).mono fun M hM => hM.mono fun n hn => by
      refine le_trans (le_of_eq (measure_congr ?_)) hn
      filter_upwards [hCC] with ω hω
      rw [hω t])
    (isGaussianMartingaleKernel_timeChangeKernel hW hWm hWc hCm' hCc' hCmono) hZm
    fun ε hε => hX.shortRange.tendsto_measure_interpolatedProcess hc hu hu0 huK hε
  -- replace the variables by versions that are measurable for the limit σ-field
  have hv : ∀ n, ∀ j : ℕ, ∃ Y : Ω → ℝ, Measurable[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) atTop] Y ∧
      (j < K n → X n j =ᵐ[μ] Y) := fun n j => by
    by_cases hj : j < K n
    · obtain ⟨Y, hY, hXY⟩ := (hX.decomp n).aestronglyMeasurable
        (le_limitSigmaAlgebra_precedingFiltration hnest n) (hXm n j hj)
      exact ⟨Y, hY.measurable, fun _ => hXY⟩
    · exact ⟨0, measurable_const, fun h => (hj h).elim⟩
  choose Y hYm hXY using hv
  have he : ∀ n, (fun ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) =ᵐ[μ]
      fun ω => interpolatedProcess (fun j => Y n j ω) (K n) (u n) := fun n => by
    filter_upwards [show ∀ᵐ ω ∂μ, ∀ j, j < K n → X n j ω = Y n j ω from
      ae_all_iff.2 fun j => by
        by_cases hj : j < K n
        · exact (hXY n j hj).mono fun ω hω _ => hω
        · exact ae_of_all _ fun ω h => (hj h).elim] with ω hω
    ext t
    simp only [interpolatedProcess, ContinuousMap.coe_mk, interpolatedSum]
    exact Finset.sum_congr rfl fun j hj => by rw [hω j (Finset.mem_range.1 hj)]
  refine ⟨C', fun t => (hCm' t).mono limitSigmaAlgebra_le le_rfl, hCc', hCC, ?_⟩
  exact ((h.congr_ae (.of_forall he)).lift limitSigmaAlgebra_le (.of_forall fun n =>
    measurable_interpolatedProcess (hYm n) _ _)).congr_ae (.of_forall fun n => (he n).symm)

end FunctionalLimit
