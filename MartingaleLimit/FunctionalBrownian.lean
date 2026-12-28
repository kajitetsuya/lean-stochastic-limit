/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.FunctionalCLT
import MartingaleLimit.RandomNorming
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# The limit of the functional central limit theorem as a time-changed Brownian motion

For real martingale differences, the limit in `stableTendsto_interpolatedProcess` is `W ∘ C`, where
`C` is the variance process and `W` is a Brownian motion independent of the σ-field of `C`. This file
constructs that kernel from any Brownian motion with continuous paths. Mathlib defines Brownian
motion and does not yet construct one, so `W` is an argument.

## Main statements

* `timeChangeKernel`: the kernel `ω ↦ law of W ∘ C(ω)` on `C([0, 1], ℝ)`.
* `isGaussianMartingaleKernel_timeChangeKernel`: it is the kernel of the functional theorem.
* `stableTendsto_timeChange_of_stopping`: the functional central limit theorem with this limit, for
  clocks that are stopping times.
* `stableTendsto_timeChange`: the functional central limit theorem with this limit.
* `stableTendsto_timeChange_of_condLindeberg`: the version with conditional variances and the
  conditional Lindeberg condition.
* `exists_stableTendsto_timeChange`: the variance process needs to be measurable and continuous only
  up to null sets.
* `exists_stableTendsto_timeChange_of_nested`,
  `exists_stableTendsto_timeChange_of_nested_condLindeberg`: nested filtrations and the full σ-field.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace MartingaleLimit

variable {Ω Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ} {C : unitInterval → Ω → ℝ≥0}

section Kernel

variable {m₀ : MeasurableSpace Ω}

omit mΩ' in
/-- The path `t ↦ W (C t ω) ω'`, as a continuous function on `[0, 1]`. -/
def timeChangePath (hWc : ∀ ω', Continuous fun t => W t ω') (hCc : ∀ ω, Continuous fun t => C t ω)
    (p : Ω × Ω') : C(unitInterval, ℝ) :=
  ⟨fun t => W (C t p.1) p.2, (hWc p.2).comp (hCc p.1)⟩

theorem measurable_timeChangePath (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') (hCm : ∀ t, Measurable (C t))
    (hCc : ∀ ω, Continuous fun t => C t ω) :
    Measurable (timeChangePath hWc hCc) := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  have h1 : Measurable (Function.uncurry W) :=
    measurable_uncurry_of_continuous_of_measurable hWc hWm
  exact h1.comp (((hCm t).comp measurable_fst).prodMk measurable_snd)

/-- The kernel `ω ↦ law of the path t ↦ W (C t ω)`. -/
noncomputable def timeChangeKernel (P : Measure Ω') [IsProbabilityMeasure P]
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    (hCm : ∀ t, Measurable (C t)) (hCc : ∀ ω, Continuous fun t => C t ω) :
    Kernel Ω C(unitInterval, ℝ) where
  toFun ω := P.map fun ω' => timeChangePath hWc hCc (ω, ω')
  measurable' := by
    have h := measurable_timeChangePath hWm hWc hCm hCc
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : ∀ ω, Measurable fun ω' => timeChangePath hWc hCc (ω, ω') := fun ω =>
      h.comp measurable_prodMk_left
    simp_rw [Measure.map_apply (h1 _) hs]
    exact measurable_measure_prodMk_left (h hs)

variable [IsProbabilityMeasure P]

theorem timeChangeKernel_apply (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') (hCm : ∀ t, Measurable (C t))
    (hCc : ∀ ω, Continuous fun t => C t ω) (ω : Ω) :
    timeChangeKernel P hWm hWc hCm hCc ω = P.map fun ω' => timeChangePath hWc hCc (ω, ω') := rfl

theorem measurable_timeChangePath_mk (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') (hCc : ∀ ω, Continuous fun t => C t ω) (ω : Ω) :
    Measurable fun ω' => timeChangePath hWc hCc (ω, ω') :=
  ContinuousMap.measurable_iff_eval.2 fun t => hWm (C t ω)

instance (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    (hCm : ∀ t, Measurable (C t)) (hCc : ∀ ω, Continuous fun t => C t ω) :
    IsMarkovKernel (timeChangeKernel P hWm hWc hCm hCc) :=
  ⟨fun ω => by rw [timeChangeKernel_apply]; infer_instance⟩

end Kernel

variable [IsProbabilityMeasure P]

/-- The characteristic function of a linear combination of values of a Brownian motion. -/
theorem integral_cexp_sum_brownian (hW : IsPreBrownianReal W P) {J : Type*} [Fintype J]
    (s : J → ℝ≥0) (v : J → ℝ) :
    ∫ ω', Complex.exp ((∑ i, v i * W (s i) ω' : ℝ) * Complex.I) ∂P =
      Complex.exp (-((∑ i, ∑ k, v i * v k * min (s i) (s k) : ℝ) : ℂ) / 2) := by
  have hG : IsGaussianProcess (fun (i : J) ω' => v i • W (s i) ω') P :=
    (hW.isGaussianProcess.comp_right s).smul v
  have hY : HasGaussianLaw (fun ω' => ∑ i, v i * W (s i) ω') P :=
    hG.hasGaussianLaw_fun_sum (I := Finset.univ)
  have h2 : ∀ i, MemLp (fun ω' => v i * W (s i) ω') 2 P := fun i =>
    (hG.hasGaussianLaw_eval i).memLp_two
  have hmean : ∫ ω', ∑ i, v i * W (s i) ω' ∂P = 0 := by
    rw [integral_finsetSum _ fun i _ => (h2 i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, hW.integral_eval, mul_zero]
  have hvar : Var[fun ω' => ∑ i, v i * W (s i) ω'; P] =
      ∑ i, ∑ k, v i * v k * min (s i) (s k) := by
    rw [variance_fun_sum' fun i _ => h2 i]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hW.covariance_fun_eval]
    push_cast
    ring
  have h3 := hY.map_eq_gaussianReal
  rw [hmean, hvar] at h3
  have h4 : 0 ≤ ∑ i, ∑ k, v i * v k * ((min (s i) (s k) : ℝ≥0) : ℝ) := by
    have := variance_nonneg (fun ω' => ∑ i, v i * W (s i) ω') P
    rw [hvar] at this
    simpa using this
  have h5 := charFun_gaussianReal (μ := 0)
    (v := (∑ i, ∑ k, v i * v k * ((min (s i) (s k) : ℝ≥0) : ℝ)).toNNReal) 1
  push_cast at h3 h4 h5
  rw [← h3, charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)] at h5
  convert h5 using 2
  · funext ω'; push_cast; ring_nf
  · rw [Real.coe_toNNReal _ h4]; push_cast; ring_nf

/-- The law of `W ∘ C` satisfies the description of the limit in the functional theorem, with
variance process `v² C t`. -/
theorem isGaussianMartingaleKernel_timeChangeKernel {m₀ mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    (hCm : ∀ t, Measurable[m₀] (C t)) (hCc : ∀ ω, Continuous fun t => C t ω)
    (hCmono : ∀ᵐ ω ∂μ, Monotone fun t => C t ω) :
    IsGaussianMartingaleKernel μ (timeChangeKernel P hWm hWc hCm hCc)
      (fun t (v : ℝ) ω => v ^ 2 * C t ω) := by
  intro N v
  filter_upwards [hCmono] with ω hω
  rw [timeChangeKernel_apply,
    integral_map (measurable_timeChangePath_mk hWm hWc hCc ω).aemeasurable]
  · have h := integral_cexp_sum_brownian hW (fun i : N => C i ω) v
    have e1 : ∀ i k : N, polarization (fun w : ℝ => w ^ 2 * (C (min (i : unitInterval) k) ω : ℝ)) (v i)
        (v k) = v i * v k * ((min (C i ω) (C k ω) : ℝ≥0) : ℝ) := fun i k => by
      rw [hω.map_min]
      simp only [polarization]
      ring
    have e2 : ∀ (ω' : Ω') (i : N), ⟪timeChangePath hWc hCc (ω, ω') i, v i⟫ =
        v i * W (C i ω) ω' := fun ω' i => rfl
    simp only [e1, e2]
    exact h
  · have : Continuous fun x : C(unitInterval, ℝ) =>
        Complex.exp ((∑ i : N, ⟪x i, v i⟫ : ℝ) * Complex.I) := by
      have h : ∀ i : N, Continuous fun x : C(unitInterval, ℝ) => x i := fun i =>
        continuous_eval_const (i : unitInterval)
      fun_prop
    exact this.measurable.aestronglyMeasurable

/-- A continuous limit of sums of squares up to increasing clocks is almost surely increasing. -/
theorem ae_monotone_of_sum_sq {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} {l : Filter ι} [l.NeBot]
    {C : unitInterval → Ω → ℝ≥0} {X : ι → ℕ → Ω → ℝ} {T : ι → unitInterval → Ω → ℕ}
    (hT : ∀ n ω, Monotone fun t => T n t ω) (hCc : ∀ ω, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (T n t ω), X n j ω ^ 2) l
      (fun ω => C t ω)) : ∀ᵐ ω ∂μ, Monotone fun t => C t ω := by
  have h1 : ∀ s t : unitInterval, s ≤ t → ∀ᵐ ω ∂μ, C s ω ≤ C t ω := fun s t hst => by
    have h := ae_nonneg_of_tendstoInMeasure ((hC t).sub (hC s)) (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => sub_nonneg.2 (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (hT n ω hst)) fun _ _ _ => sq_nonneg _))
    filter_upwards [h] with ω h
    exact_mod_cast sub_nonneg.1 h
  let D := TopologicalSpace.denseSeq unitInterval
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  have h2 : ∀ᵐ ω ∂μ, ∀ i j, C (min (D i) (D j)) ω ≤ C (max (D i) (D j)) ω :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => h1 _ _ min_le_max
  filter_upwards [h2] with ω h s t hst
  have h3 : ∀ p : unitInterval × unitInterval, C (min p.1 p.2) ω ≤ C (max p.1 p.2) ω := by
    intro p
    refine (hD.prodMap hD).induction_on (p := fun p => C (min p.1 p.2) ω ≤ C (max p.1 p.2) ω) p
      (isClosed_le ((hCc ω).comp (by fun_prop)) ((hCc ω).comp (by fun_prop))) fun q => h q.1 q.2
  simpa [hst] using h3 (s, t)

/-- **Stable functional martingale central limit theorem with random clocks, real case.** Let
`T n t ≤ K n` be stopping times that increase with `t ∈ [0, 1]`, and let the sums of squares up to
`T n t` converge in probability to `C t` for every `t`, where `C` is random and continuous in `t`.
Then every continuous process `S n` that is uniformly close in probability to
`t ↦ ∑_{j < T n t} X n j` converges stably in `C([0, 1], ℝ)` to `W ∘ C`, where the Brownian motion `W`
is independent of the limit σ-field. -/
theorem stableTendsto_timeChange_of_stopping {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X : ι → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {T : ι → unitInterval → Ω → ℕ} (hTm : ∀ n t j, MeasurableSet[ℱ n j] {ω | T n t ω ≤ j})
    (hT : ∀ n ω, Monotone fun t => T n t ω) (hTK : ∀ n ω, T n 1 ω ≤ K n)
    (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    (hCm : ∀ t, Measurable[limitSigmaAlgebra ℱ l] (C t)) (hCc : ∀ ω, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (T n t ω), X n j ω ^ 2) l
      (fun ω => C t ω))
    {S : ι → Ω → C(unitInterval, ℝ)} (hSm : ∀ n, AEMeasurable (S n) μ)
    (hS : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ t, ε ≤
      dist (S n ω t) (∑ j ∈ Finset.range (T n t ω), X n j ω)}) l (𝓝 0)) :
    StableTendsto μ S l (timeChangeKernel P hWm hWc hCm hCc) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ _ => tendsto_bot
  refine stableTendsto_of_stopping (Q := fun t (v : ℝ) ω => v ^ 2 * C t ω) hXm hX hmd hL hTm hT
    hTK (fun t v => ((hCm t).coe_nnreal_real.const_mul _).stronglyMeasurable)
    (fun v => ae_of_all _ fun ω => ?_) (fun t v => ?_)
    (isGaussianMartingaleKernel_timeChangeKernel hW hWm hWc hCm hCc
      (ae_monotone_of_sum_sq hT hCc hC)) hSm hS
  · exact continuous_const.mul (NNReal.continuous_coe.comp (hCc ω))
  · refine ((hC t).const_mul (v ^ 2)).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun _ => rfl)
    simp only [Finset.mul_sum, RCLike.inner_apply, conj_trivial, mul_pow]

/-- **Stable functional martingale central limit theorem, real case.** If the sums of squares up to
the clock `u n t` converge in probability to `C t` for every `t`, where `C` is random and continuous
in `t`, then the interpolated partial sums converge stably in `C([0, 1], ℝ)` to `W ∘ C`,
where the Brownian motion `W` is independent of the limit σ-field. -/
theorem stableTendsto_timeChange {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X : ι → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {u : ι → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0)
    (huK : ∀ n, u n 1 ≤ K n) (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    (hCm : ∀ t, Measurable[limitSigmaAlgebra ℱ l] (C t)) (hCc : ∀ ω, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range ⌊u n t⌋₊, X n j ω ^ 2) l
      (fun ω => C t ω)) :
    StableTendsto μ (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (timeChangeKernel P hWm hWc hCm hCc) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ _ => tendsto_bot
  refine stableTendsto_interpolatedProcess (Q := fun t (v : ℝ) ω => v ^ 2 * C t ω) hXm hX hmd hL hu
    hu0 huK (fun t v => ((hCm t).coe_nnreal_real.const_mul _).stronglyMeasurable)
    (fun v => ae_of_all _ fun ω => ?_) (fun t v => ?_)
    (isGaussianMartingaleKernel_timeChangeKernel hW hWm hWc hCm hCc (ae_monotone_of_sum_sq
      (T := fun n t _ => ⌊u n t⌋₊) (fun n _ _ _ h => Nat.floor_mono (hu n h)) hCc hC))
  · exact continuous_const.mul (NNReal.continuous_coe.comp (hCc ω))
  · refine ((hC t).const_mul (v ^ 2)).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun _ => rfl)
    simp only [Finset.mul_sum, RCLike.inner_apply, conj_trivial, mul_pow]

/-- **Conditional variances.** If the martingale differences
are square-integrable, the conditional Lindeberg condition holds, and the conditional variances up to
the clock `u n t` converge in probability to `C t` for every `t`, where `C` is random and continuous
in `t`, then the interpolated partial sums converge stably in `C([0, 1], ℝ)` to `W ∘ C`. -/
theorem stableTendsto_timeChange_of_condLindeberg {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X : ι → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ l)
    {u : ι → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0)
    (huK : ∀ n, u n 1 ≤ K n) (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    (hCm : ∀ t, Measurable[limitSigmaAlgebra ℱ l] (C t)) (hCc : ∀ ω, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ
      (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ ⌊u n t⌋₊) l (fun ω => C t ω)) :
    StableTendsto μ (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (timeChangeKernel P hWm hWc hCm hCc) :=
  stableTendsto_timeChange hXm (fun n j => (hX n j).integrable one_le_two) hmd
    (hL.condLindebergL1 hX) hu hu0 huK hW hWm hWc hCm hCc fun t =>
      (hL.of_le fun n => Nat.floor_le_of_le ((hu n t.2.2).trans (huK n))).tendstoInMeasure_sum_sq
        (K := fun n => ⌊u n t⌋₊) hXm hX
        ((hCm t).mono limitSigmaAlgebra_le le_rfl).coe_nnreal_real.aemeasurable (hC t)

/-! ### Variance processes that are regular up to null sets -/

/-- A process on `[0, 1]` whose values are measurable for `m` up to null sets and whose paths are
almost surely continuous has a version that is an `m`-measurable random element of `C([0, 1], ℝ)`. -/
theorem exists_continuousMap_version {m mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    {C : unitInterval → Ω → ℝ} (hCm : ∀ t, AEStronglyMeasurable[m] (C t) μ)
    (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω) :
    ∃ C' : Ω → C(unitInterval, ℝ), Measurable[m] C' ∧ ∀ᵐ ω ∂μ, ∀ t, C t ω = C' ω t := by
  let D := TopologicalSpace.denseSeq unitInterval
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  let e : C(unitInterval, ℝ) → ℕ → ℝ := fun x i => x (D i)
  have hec : Continuous e := continuous_pi fun i => continuous_eval_const (D i)
  have hei : Function.Injective e := fun x y h =>
    ContinuousMap.coe_injective (hD.equalizer x.continuous y.continuous (funext fun i =>
      congrFun h i))
  have he : MeasurableEmbedding e := hec.measurableEmbedding hei
  let G : Ω → ℕ → ℝ := fun ω i => (hCm (D i)).mk _ ω
  have hG : Measurable[m] G :=
    @Measurable.of_eval _ _ _ m _ _ fun i => (hCm (D i)).stronglyMeasurable_mk.measurable
  refine ⟨fun ω => Function.extend e id (fun _ => 0) (G ω),
    (he.measurable_extend measurable_id measurable_const).comp hG, ?_⟩
  filter_upwards [hCc, ae_all_iff.2 fun i => (hCm (D i)).ae_eq_mk] with ω h1 h2 t
  have h3 : G ω = e ⟨fun t => C t ω, h1⟩ := funext fun i => (h2 i).symm
  rw [h3, hei.extend_apply]
  rfl

/-- **The functional theorem for a variance process given up to null sets.** Let `C` be a real process
on `[0, 1]` whose values are measurable for the limit σ-field up to null sets and whose paths are
almost surely continuous. If the sums of squares up to the clock `u n t` converge in probability to
`C t` for every `t`, then `C` has a version `C'` with values in `[0, ∞)` and continuous paths such
that the interpolated partial sums converge stably to `W ∘ C'`. -/
theorem exists_stableTendsto_timeChange {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X : ι → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {u : ι → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0)
    (huK : ∀ n, u n 1 ≤ K n) (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    {C : unitInterval → Ω → ℝ} (hCm : ∀ t, AEStronglyMeasurable[limitSigmaAlgebra ℱ l] (C t) μ)
    (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range ⌊u n t⌋₊, X n j ω ^ 2) l (C t)) :
    ∃ (C' : unitInterval → Ω → ℝ≥0) (hCm' : ∀ t, Measurable[limitSigmaAlgebra ℱ l] (C' t))
      (hCc' : ∀ ω, Continuous fun t => C' t ω), (∀ᵐ ω ∂μ, ∀ t, C t ω = C' t ω) ∧
      StableTendsto μ (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
        (timeChangeKernel P hWm hWc hCm' hCc') := by
  obtain ⟨c, hcm, hc⟩ := exists_continuousMap_version hCm hCc
  have h0 : ∀ᵐ ω ∂μ, ∀ t, 0 ≤ C t ω := by
    let D := TopologicalSpace.denseSeq unitInterval
    have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
    have h1 : ∀ᵐ ω ∂μ, ∀ i, 0 ≤ C (D i) ω := ae_all_iff.2 fun i =>
      ae_nonneg_of_tendstoInMeasure (hC (D i)) (Eventually.of_forall fun n =>
        ae_of_all _ fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    filter_upwards [h1, hCc] with ω h1 h2 t
    exact hD.induction_on (p := fun t => 0 ≤ C t ω) t (isClosed_le continuous_const h2) h1
  have hCC : ∀ᵐ ω ∂μ, ∀ t, C t ω = ((c ω t).toNNReal : ℝ) := by
    filter_upwards [hc, h0] with ω h1 h2 t
    rw [← h1 t, Real.coe_toNNReal _ (h2 t)]
  have hm : ∀ t, Measurable[limitSigmaAlgebra ℱ l] fun ω => (c ω t).toNNReal := fun t =>
    measurable_real_toNNReal.comp ((continuous_eval_const t).measurable.comp hcm)
  refine ⟨fun t ω => (c ω t).toNNReal, hm,
    fun ω => continuous_real_toNNReal.comp (c ω).continuous, hCC, ?_⟩
  exact stableTendsto_timeChange hXm hX hmd hL hu hu0 huK hW hWm hWc hm _ fun t =>
    (hC t).congr_right (hCC.mono fun ω h => h t)

/-- **The functional theorem for nested filtrations.** If `ℱ n k ≤ ℱ (n + 1) k`, the conditional `L¹`
Lindeberg condition holds, and the sums of squares up to the clock `u n t` converge in probability to
`C t` for every `t`, where the paths of `C` are almost surely continuous, then `C` has a version `C'`
such that the interpolated partial sums converge to `W ∘ C'` stably relative to the full σ-field. No
measurability of `C` for the limit σ-field is assumed. -/
theorem exists_stableTendsto_timeChange_of_nested {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : ℕ → Filtration ℕ mΩ} {K : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ atTop)
    (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k)
    {u : ℕ → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0)
    (huK : ∀ n, u n 1 ≤ K n) (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    {C : unitInterval → Ω → ℝ} (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range ⌊u n t⌋₊, X n j ω ^ 2) atTop
      (C t)) :
    ∃ (C' : unitInterval → Ω → ℝ≥0) (hCm' : ∀ t, Measurable (C' t))
      (hCc' : ∀ ω, Continuous fun t => C' t ω), (∀ᵐ ω ∂μ, ∀ t, C t ω = C' t ω) ∧
      StableTendsto μ (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) atTop
        (timeChangeKernel P hWm hWc hCm' hCc') := by
  have hle : ∀ n k, ℱ n k ≤ limitSigmaAlgebra ℱ atTop :=
    le_limitSigmaAlgebra_of_nested fun k => monotone_nat_of_le_succ fun n => hnest n k
  have hCm : ∀ t, AEStronglyMeasurable[limitSigmaAlgebra ℱ atTop] (C t) μ := fun t => by
    obtain ⟨g, hg, hCg⟩ := exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure
      (Eventually.of_forall fun n => (stronglyMeasurable_partialSum
        (X := fun j ω => X n j ω ^ 2) (fun j => (hXm n j).pow 2) ⌊u n t⌋₊).mono (hle n _)) (hC t)
    exact ⟨g, hg, hCg⟩
  obtain ⟨C', hCm', hCc', hCC, h⟩ :=
    exists_stableTendsto_timeChange hXm hX hmd hL hu hu0 huK hW hWm hWc hCm hCc hC
  exact ⟨C', fun t => (hCm' t).mono limitSigmaAlgebra_le le_rfl, hCc', hCC,
    h.lift limitSigmaAlgebra_le (Eventually.of_forall fun n => measurable_interpolatedProcess
      (mΩ := limitSigmaAlgebra ℱ atTop) (fun j => ((hXm n j).mono (hle n _)).measurable) _ _)⟩

/-- **Nested filtrations and conditional variances.** If `ℱ n k ≤ ℱ (n + 1) k`, the conditional
Lindeberg condition holds, and the conditional variances up to the clock `u n t` converge in
probability to `C t` for every `t`, where the paths of `C` are almost surely continuous, then `C` has
a version `C'` such that the interpolated partial sums converge to `W ∘ C'` stably relative to the
full σ-field. For a single filtration this is Häusler and Luschgy (2015), Theorem 7.1, on `[0, 1]`. -/
theorem exists_stableTendsto_timeChange_of_nested_condLindeberg {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : ℕ → Filtration ℕ mΩ} {K : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ atTop)
    (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k)
    {u : ℕ → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0)
    (huK : ∀ n, u n 1 ≤ K n) (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω')
    {C : unitInterval → Ω → ℝ} (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ
      (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ ⌊u n t⌋₊) atTop (C t)) :
    ∃ (C' : unitInterval → Ω → ℝ≥0) (hCm' : ∀ t, Measurable (C' t))
      (hCc' : ∀ ω, Continuous fun t => C' t ω), (∀ᵐ ω ∂μ, ∀ t, C t ω = C' t ω) ∧
      StableTendsto μ (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) atTop
        (timeChangeKernel P hWm hWc hCm' hCc') :=
  exists_stableTendsto_timeChange_of_nested hXm (fun n j => (hX n j).integrable one_le_two) hmd
    (hL.condLindebergL1 hX) hnest hu hu0 huK hW hWm hWc hCc fun t =>
      (hL.of_le fun n => Nat.floor_le_of_le ((hu n t.2.2).trans (huK n))).tendstoInMeasure_sum_sq
        (K := fun n => ⌊u n t⌋₊) hXm hX
        ((hC t).aemeasurable fun _ => (measurable_compensator _).aemeasurable) (hC t)

end MartingaleLimit
