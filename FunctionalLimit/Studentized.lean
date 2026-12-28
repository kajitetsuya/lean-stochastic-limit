/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.Stationary
import MartingaleLimit.SelfNormalized

/-!
# Studentized partial sum processes

Dividing the partial sum process by the square root of a consistent estimator of the long-run variance
removes the variance from the limit. For stationary sequences this holds without ergodicity: the limit
variance may be random, and the studentized process still converges to a standard Brownian motion, stably
relative to the full σ-field. The kernel estimators of `LongRunVariance` are consistent under the
conditions of the functional limit theorem, with bandwidths `o(n)`.

Statistics such as CUSUM statistics are continuous functions of the path; their limits follow from
`StableTendsto.continuous_comp` and `TendstoInDistribution.continuous_comp`.

## Main results

* `stableTendsto_studentized`: studentizing a stable limit `W (t V)` with random `V`.
* `tendstoInDistribution_studentized`: studentizing a limit in distribution when the rows live on different
  probability spaces.
* `stableTendsto_stationary_studentized`: stationary sequences, any consistent estimator.
* `ShortRange.tendstoInDistribution_studentized`: arrays, estimators with admissible weights.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

theorem continuousAt_inv_sqrt {x : ℝ} (hx : 0 < x) : ContinuousAt (fun x : ℝ => (√x)⁻¹) x :=
  Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.2 hx).ne'

theorem measurable_inv_sqrt : Measurable fun x : ℝ => (√x)⁻¹ := by fun_prop

/-- The inverse square root of a consistent estimator of a positive variance is consistent. -/
theorem tendstoInMeasure_inv_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Vhat : ι → Ω → ℝ} {V : Ω → ℝ}
    (hm : ∀ n, AEMeasurable (Vhat n) μ) (h : TendstoInMeasure μ Vhat l V) (hV : ∀ᵐ ω ∂μ, 0 < V ω) :
    TendstoInMeasure μ (fun n ω => (√(Vhat n ω))⁻¹) l fun ω => (√(V ω))⁻¹ := by
  have hc : ∀ᵐ ω ∂μ, ContinuousAt (fun x : ℝ => (√x)⁻¹) (V ω) := hV.mono fun ω hω =>
    continuousAt_inv_sqrt hω
  exact tendstoInMeasure_comp_of_continuousAt (Φ := fun x : ℝ => (√x)⁻¹) hm h measurable_inv_sqrt hc

section Stable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- Brownian scaling: `t ↦ V ^ (-1/2) W (t V)` is a Brownian motion. -/
theorem map_smul_timeChangeKernel {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') {V : Ω → ℝ≥0}
    (hVm : Measurable V) {ω : Ω} (hω : 0 < V ω) :
    brownianPathLaw P hWc = (timeChangeKernel P hWm hWc (measurable_scaleClock hVm)
      (continuous_scaleClock V) ω).map fun x => (√(V ω : ℝ))⁻¹ • x := by
  have hW' := hW.smul hω.ne'
  have hWc' : ∀ ω', Continuous fun t => (√(V ω : ℝ))⁻¹ * W (V ω * t) ω' := fun ω' =>
    continuous_const.mul ((hWc ω').comp (by fun_prop))
  rw [brownianPathLaw_eq hW hWm hWc hW' (fun t => (hWm _).const_mul _) hWc',
    timeChangeKernel_apply, Measure.map_map (continuous_const_smul _).measurable
      (measurable_timeChangePath_mk hWm hWc (continuous_scaleClock V) ω)]
  unfold brownianPathLaw
  congr 1
  funext ω'
  ext t
  change (√(V ω : ℝ))⁻¹ * W (V ω * unitInterval.toNNReal t) ω' =
    (√(V ω : ℝ))⁻¹ * W (scaleClock V t ω) ω'
  rw [scaleClock, mul_comm (V ω)]
  rfl

/-- **Studentizing a random variance.** If `S n` converges stably to `t ↦ W (t V)` with `V > 0`, and
`Vhat n → V` in probability, then `S n / √(Vhat n)` converges stably to a standard Brownian motion. -/
theorem stableTendsto_studentized {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') {S : ι → Ω → C(unitInterval, ℝ)}
    (hSm : ∀ n, AEMeasurable (S n) μ) {V : Ω → ℝ≥0} (hVm : Measurable V)
    (hS : StableTendsto μ S l
      (timeChangeKernel P hWm hWc (measurable_scaleClock hVm) (continuous_scaleClock V)))
    (hV0 : ∀ᵐ ω ∂μ, 0 < V ω) {Vhat : ι → Ω → ℝ} (hVhm : ∀ n, AEMeasurable (Vhat n) μ)
    (hVh : TendstoInMeasure μ Vhat l fun ω => (V ω : ℝ)) :
    StableTendsto μ (fun n ω => (√(Vhat n ω))⁻¹ • S n ω) l
      (Kernel.const Ω (brownianPathLaw P hWc)) := by
  have hΦ := measurable_inv_sqrt
  have hκ : ∀ᵐ ω ∂μ, Kernel.const Ω (brownianPathLaw P hWc) ω = (timeChangeKernel P hWm hWc
      (measurable_scaleClock hVm) (continuous_scaleClock V) ω).map fun x => (√(V ω : ℝ))⁻¹ • x := by
    filter_upwards [hV0] with ω hω
    rw [Kernel.const_apply]
    exact map_smul_timeChangeKernel hW hWm hWc hVm hω
  have hr : TendstoInMeasure μ (fun n ω => (√(Vhat n ω))⁻¹) l fun ω => (√(V ω : ℝ))⁻¹ :=
    tendstoInMeasure_inv_sqrt hVhm hVh (hV0.mono fun ω hω => NNReal.coe_pos.2 hω)
  have hVr : Measurable fun ω => (√(V ω : ℝ))⁻¹ := hΦ.comp hVm.coe_nnreal_real
  have hg : Continuous fun p : C(unitInterval, ℝ) × ℝ => p.2 • p.1 := continuous_snd.smul continuous_fst
  exact hS.map_prod le_rfl hSm hVr (fun n => hΦ.comp_aemeasurable (hVhm n)) hr hg hκ

/-- **Studentized functional central limit theorem for stationary sequences**, without ergodicity. The
long-run variance `V` given the invariant σ-algebra is almost surely positive, and `Vhat n` is any
consistent estimator, for example a kernel estimator with a data-dependent bandwidth
(`IsLongRunVariance.tendstoInProb_bandwidth_estimated_sub`). -/
theorem stableTendsto_stationary_studentized {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {X : ℤ → Ω → ℝ}
    {f : Ω → ℝ} (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ) {ℱ : Filtration ℤ mΩ} {A : ℝ}
    (hSR : ShortRangeWith atTop (fun _ : ℕ => μ) (fun _ => ℱ) (fun n => Finset.Ico 0 (n : ℤ))
      (fun n _ => A * (√(n : ℝ))⁻¹) (normalizedRow X))
    {V : Ω → ℝ} (hV : IsLongRunVariance T μ (ContinuousLinearMap.mul ℝ ℝ) f V) (hV0 : ∀ᵐ ω ∂μ, 0 < V ω)
    {Vhat : ℕ → Ω → ℝ} (hVhm : ∀ n, AEMeasurable (Vhat n) μ)
    (hVh : TendstoInProb (fun _ : ℕ => μ) (fun n ω => Vhat n ω - V ω) atTop)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => (√(Vhat n ω))⁻¹ • birkhoffPath T f n ω) atTop
      (Kernel.const Ω (brownianPathLaw P hWc)) := by
  obtain ⟨V', hVm, hV', h⟩ := exists_stableTendsto_stationary hT hX hf hSR hW hWm hWc
  have e := hV'.ae_eq hV
  refine stableTendsto_studentized hW hWm hWc (fun n => aemeasurable_birkhoffPath hT hf.aestronglyMeasurable n)
    hVm h ?_ hVhm ?_
  · filter_upwards [e, hV0] with ω h1 h2
    rw [← h1] at h2; exact_mod_cast h2
  · have h1 := tendstoInProb_iff_tendstoInMeasure.1 hVh
    rw [tendstoInMeasure_iff_norm] at h1 ⊢
    intro ε hε
    refine (h1 ε hε).congr fun n => measure_congr ?_
    filter_upwards [e] with ω hω
    simp only [Pi.zero_apply, sub_zero]
    rw [← hω]

end Stable

section Weak

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- Convergence in distribution of the rows is convergence in distribution on the product space. -/
theorem tendstoInDistribution_comp_eval_iff {F : Type*} [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] {S : ∀ n, Ω n → F} (hSm : ∀ n, AEMeasurable (S n) (μ n)) {Z : Ω' → F}
    (hZ : AEMeasurable Z P) :
    TendstoInDistribution (fun n (ω : ∀ n, Ω n) => S n (ω n)) l Z (fun _ => Measure.infinitePi μ) P ↔
      TendstoInDistribution S l Z μ P := by
  have hπ : ∀ n, MeasurePreserving (Function.eval n) (Measure.infinitePi μ) (μ n) :=
    measurePreserving_eval_infinitePi μ
  have hm : ∀ n, AEMeasurable (fun ω : ∀ n, Ω n => S n (ω n)) (Measure.infinitePi μ) := fun n =>
    (hSm n).comp_quasiMeasurePreserving (hπ n).quasiMeasurePreserving
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hSm hZ,
    tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hm hZ]
  refine forall_congr' fun f => iff_of_eq (congrArg (Tendsto · l _) (funext fun n => ?_))
  exact integral_comp_measurePreserving (hπ n)
    (f.continuous.measurable.comp_aemeasurable (hSm n)).aestronglyMeasurable

/-- **Studentizing a nonrandom variance**, when the rows live on different probability spaces. -/
theorem tendstoInDistribution_studentized [l.IsCountablyGenerated] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {S : ∀ n, Ω n → F}
    {Z : Ω' → F} (hS : TendstoInDistribution S l Z μ P) {v : ℝ} (hv : 0 < v) {Vhat : ∀ n, Ω n → ℝ}
    (hVhm : ∀ n, AEMeasurable (Vhat n) (μ n)) (hVh : TendstoInProb μ (fun n ω => Vhat n ω - v) l) :
    TendstoInDistribution (fun n ω => (√(Vhat n ω))⁻¹ • S n ω) l (fun ω' => (√v)⁻¹ • Z ω') μ P := by
  have hΦ := measurable_inv_sqrt
  have hπ : ∀ n, MeasurePreserving (Function.eval n) (Measure.infinitePi μ) (μ n) :=
    measurePreserving_eval_infinitePi μ
  have hZ := hS.aemeasurable_limit
  have hm := fun n => (hVhm n).comp_quasiMeasurePreserving (hπ n).quasiMeasurePreserving
  refine (tendstoInDistribution_comp_eval_iff (fun n => (hΦ.comp_aemeasurable (hVhm n)).smul
    (hS.forall_aemeasurable n)) (hZ.const_smul _)).1 ?_
  have hm' : ∀ n, AEMeasurable (fun ω : ∀ n, Ω n => (√(Vhat n (ω n)))⁻¹) (Measure.infinitePi μ) := fun n =>
    hΦ.comp_aemeasurable (hm n)
  refine ((tendstoInDistribution_comp_eval_iff hS.forall_aemeasurable hZ).2
    hS).continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun p : F × ℝ => p.2 • p.1)
    (Y := fun n ω => (√(Vhat n (ω n)))⁻¹) (c := (√v)⁻¹) (continuous_snd.smul continuous_fst) ?_
    hm'
  have h1 : TendstoInMeasure (Measure.infinitePi μ) (fun n (ω : ∀ n, Ω n) => Vhat n (ω n)) l
      fun _ => v := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hVh ε hε) (fun _ => zero_le)
      fun n => (hπ n).measure_preimage_le {ω | ε ≤ ‖Vhat n ω - v‖}
  exact tendstoInMeasure_inv_sqrt hm h1 (ae_of_all _ fun _ => hv)

/-- **Studentized functional central limit theorem for short-range dependent arrays.** The estimator is
the quadratic form with any admissible weights, such as kernel weights with bandwidth `o(n)`. The limit is
`t ↦ W (η t) / √(η 1)`, which is a standard Brownian motion for `η t = v * t`. -/
theorem _root_.LongRunVariance.ShortRange.tendstoInDistribution_studentized [l.IsCountablyGenerated]
    {K : ι → ℕ} {c : ι → ℤ → ℝ} {X : ∀ n, ℤ → Ω n → ℝ} {u : ι → C(unitInterval, ℝ)}
    (hX : ShortRange l μ (fun n => Finset.Ico 0 (K n : ℤ)) c X)
    (hc : UniformlyNegligible l (fun n => Finset.Ico 0 (K n : ℤ)) c)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 = K n)
    {η : unitInterval → ℝ≥0} (hηc : Continuous η) (hηm : Monotone η) (hη1 : 0 < η 1)
    (hQ : ∀ t, HasLongRunLimit l μ (fun n => Finset.Ico 0 (⌊u n t⌋₊ : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ)
      fun _ _ => (η t : ℝ))
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : AdmissibleWeights l (fun n => Finset.Ico 0 (K n : ℤ)) c w C)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun n ω => (√(weightedForm (Finset.Ico 0 (K n : ℤ)) (w n)
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω)))⁻¹ •
        interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (fun ω' => (√(η 1 : ℝ))⁻¹ • (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P := by
  refine FunctionalLimit.tendstoInDistribution_studentized
    (hX.tendstoInDistribution_interpolatedProcess_timeChange hc hu hu0 (fun n => (huK n).le) hηc hηm hQ hW
      hWm hWc) (by exact_mod_cast hη1)
    (fun n => (integrable_weightedForm (w n) _ (hX.memLp n) (hX.memLp n)).aestronglyMeasurable.aemeasurable) ?_
  refine tendstoInProb_of_hasLongRunLimit hX hC hw ?_
  simpa only [huK, Nat.floor_natCast] using hQ 1

end Weak

section Diagonal

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {I : ℕ → Finset ℤ} {E G : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Some Bartlett estimator is consistent under `HasLongRunLimit` alone**: there are numbers of lags `M n → ∞` for which
it converges to the long-run variance, by a diagonal argument. The theorem does not say how fast `M n` may grow. For
every admissible choice of weights, `tendstoInProb_of_hasLongRunLimit` assumes `ShortRange`. -/
theorem HasLongRunLimit.exists_tendstoInProb_bartlett {X : ∀ n, ℤ → Ω n → E} {B : E →L[ℝ] E →L[ℝ] G} {V : ∀ n, Ω n → G}
    (h : HasLongRunLimit atTop μ I X B V) : ∃ M : ℕ → ℕ, Tendsto M atTop atTop ∧
      TendstoInProb μ (fun n ω => weightedForm (I n) (fun t s => bartlett (M n) (s - t)) B
        (fun t => X n t ω) (fun t => X n t ω) - V n ω) atTop := by
  have hr : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => Nat.one_div_pos_of_nat
  have h1 : ∀ k : ℕ, ∃ m N : ℕ, k ≤ m ∧ ∀ n ≥ N, μ n {ω | 1 / ((k : ℝ) + 1) ≤
      ‖weightedForm (I n) (fun t s => bartlett m (s - t)) B (fun t => X n t ω) (fun t => X n t ω) -
        V n ω‖} ≤ ENNReal.ofReal (1 / (k + 1)) := fun k => by
    obtain ⟨m, hm, hkm⟩ := ((h _ (hr k) _ (ENNReal.ofReal_pos.2 (hr k))).and (eventually_ge_atTop k)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 hm
    exact ⟨m, N, hkm, hN⟩
  choose m N hkm hN using h1
  set κ : ℕ → ℕ := fun n => Nat.findGreatest (fun k => N k ≤ n) n
  have hκ : Tendsto κ atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [eventually_ge_atTop (max k (N k))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hspec : ∀ᶠ n in atTop, N (κ n) ≤ n := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) hn
  refine ⟨fun n => m (κ n), tendsto_atTop_mono (fun n => hkm _) hκ, fun ε hε => ?_⟩
  have hlim : Tendsto (fun n => 1 / ((κ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hκ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hspec, hlim.eventually_lt_const hε] with n h1 h2
  refine (measure_mono fun ω hω => ?_).trans (hN (κ n) n h1)
  exact h2.le.trans hω

end Diagonal

end FunctionalLimit
