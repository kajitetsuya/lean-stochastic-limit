/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.FunctionalStable
import MartingaleLimit.RandomNorming
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Joint stable convergence in metric spaces

If `X n → κ` stably relative to `m₀` in a metric space, and `V n → V` in measure in a separable metric
space, with `V` measurable for `m₀`, then `(X n, V n)` converges stably to `κ(ω) × δ_{V(ω)}`. This is the
stable form of Slutsky's theorem, `StableTendsto.prodMk`, without the finite-dimensional inner
product spaces that its proof by characteristic functions needs. It applies to random elements of
`C([0, 1], E)`.

## Main statements

* `StableTendsto.prodMk_dirac`: joint convergence.
* `StableTendsto.map_prod`: the limit of `h (X n, V n)` for continuous `h`.
* `StableTendsto.congr_of_sub`: a perturbation that vanishes in measure does not change the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MartingaleLimit

variable {ι Ω S F G : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {l : Filter ι} [PseudoMetricSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  [PseudoMetricSpace F] [mF : MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] {X : ι → Ω → S} {κ : Kernel[m₀, mS] Ω S} [IsMarkovKernel κ]

private theorem stronglyMeasurable_integral_param {Ω S F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S] [TopologicalSpace F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {κ : Kernel Ω S}
    [IsSFiniteKernel κ] {f : S × F → ℝ} (hf : Continuous f) {U : Ω → F} (hU : Measurable U) :
    StronglyMeasurable fun ω => ∫ x, f (x, U ω) ∂(κ ω) :=
  StronglyMeasurable.integral_kernel_prod_right' (f := fun p : Ω × S => f (p.2, U p.1))
    (hf.measurable.comp (measurable_snd.prodMk (hU.comp measurable_fst))).stronglyMeasurable

/-- Approximation of a strongly measurable function by functions with finitely many values. -/
private theorem exists_finite_range_approx {Ω F : Type*} [MeasurableSpace Ω] [TopologicalSpace F]
    [MeasurableSpace F] {V : Ω → F} (hV : StronglyMeasurable V) :
    ∃ (W : ℕ → Ω → F) (s : ℕ → Finset F), (∀ k ω, W k ω ∈ s k) ∧
      (∀ k c, MeasurableSet (W k ⁻¹' {c})) ∧ (∀ k, Measurable (W k)) ∧
      ∀ ω, Tendsto (fun k => W k ω) atTop (𝓝 (V ω)) := by
  classical
  exact ⟨fun k => hV.approx k, fun k => (hV.approx k).range, fun k => (hV.approx k).mem_range_self,
    fun k => (hV.approx k).measurableSet_fiber, fun k => (hV.approx k).measurable, hV.tendsto_approx⟩

omit [PseudoMetricSpace F] [BorelSpace F] [SecondCountableTopology F]
  [IsMarkovKernel κ] mF in
/-- Stable convergence with a simple function as a parameter of the test function. -/
private theorem tendsto_integral_simpleFunc (h : StableTendsto μ X l κ)
    (hX : ∀ n, AEMeasurable (X n) μ) (hm : m₀ ≤ mΩ) [IsFiniteKernel κ] {W : Ω → F}
    {s : Finset F} (hs : ∀ ω, W ω ∈ s) (hW : ∀ c, MeasurableSet[m₀] (W ⁻¹' {c}))
    (f : F → S →ᵇ ℝ) {Y : Ω → ℝ} (hY : Integrable Y μ) (hYm : StronglyMeasurable[m₀] Y) :
    Tendsto (fun n => ∫ ω, Y ω * f (W ω) (X n ω) ∂μ) l
      (𝓝 (∫ ω, Y ω * ∫ x, f (W ω) x ∂(κ ω) ∂μ)) := by
  classical
  have key : ∀ g : F → Ω → ℝ, ∀ ω, Y ω * g (W ω) ω =
      ∑ c ∈ s, (W ⁻¹' {c}).indicator Y ω * g c ω := fun g ω => by
    rw [Finset.sum_eq_single_of_mem (W ω) (hs ω) fun c _ hc => by
      rw [indicator_of_notMem (by simpa using hc.symm), zero_mul]]
    rw [indicator_of_mem (by simp)]
  have hi : ∀ c, Integrable ((W ⁻¹' {c}).indicator Y) μ := fun c =>
    hY.indicator (hm _ (hW c))
  have e1 : ∀ n, ∫ ω, Y ω * f (W ω) (X n ω) ∂μ =
      ∑ c ∈ s, ∫ ω, (W ⁻¹' {c}).indicator Y ω * f c (X n ω) ∂μ := fun n => by
    simp_rw [key fun c ω => f c (X n ω)]
    refine integral_finsetSum _ fun c _ => (hi c).mul_bdd
      ((f c).continuous.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable
      (c := ‖f c‖) (ae_of_all _ fun ω => (f c).norm_coe_le_norm _)
  have hκ : ∀ c, StronglyMeasurable[m₀] fun ω => ∫ x, f c x ∂(κ ω) := fun c =>
    StronglyMeasurable.integral_kernel (mα := m₀) (f c).continuous.measurable.stronglyMeasurable
  have e2 : ∫ ω, Y ω * ∫ x, f (W ω) x ∂(κ ω) ∂μ =
      ∑ c ∈ s, ∫ ω, (W ⁻¹' {c}).indicator Y ω * ∫ x, f c x ∂(κ ω) ∂μ := by
    simp_rw [key fun c ω => ∫ x, f c x ∂(κ ω)]
    refine integral_finsetSum _ fun c _ => (hi c).mul_bdd ((hκ c).mono hm).aestronglyMeasurable
      (c := ‖f c‖ * κ.bound.toReal) (ae_of_all _ fun ω => ?_)
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ (f c).norm_coe_le_norm)).trans ?_
    gcongr
    exact ENNReal.toReal_mono κ.bound_ne_top (Kernel.measure_le_bound κ ω _)
  simp_rw [e1]
  rw [e2]
  exact tendsto_finsetSum _ fun c _ => h (f c) _ (hi c) (hYm.indicator (hW c))

/-- **Joint stable convergence in metric spaces**: if `X n → κ` stably relative to `m₀`, and
`V' n → V` in measure with `V` measurable for `m₀`, then `(X n, V' n)` converges stably to
`κ(ω) × δ_{V(ω)}`. Only the space of `V` has to be separable. -/
theorem StableTendsto.prodMk_dirac [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) (h : StableTendsto μ X l κ) {V : Ω → F}
    (hV : Measurable[m₀] V) {V' : ι → Ω → F} (hV' : ∀ n, AEMeasurable (V' n) μ)
    (hVV : TendstoInMeasure μ V' l V) :
    StableTendsto μ (fun n ω => (X n ω, V' n ω)) l (κ ×ₖ @Kernel.deterministic Ω F m₀ mF V hV) := by
  have hVm : Measurable V := hV.mono hm le_rfl
  refine stableTendsto_of_lipschitz hm (fun n => (hX n).prodMk (hV' n)) ?_
  rintro f ⟨C, hC⟩ ⟨L, hL⟩ Y hY hYm
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · simp [Measure.eq_zero_of_isEmpty μ, tendsto_const_nhds]
  have hSF : Nonempty (S × F) := by
    have : Nonempty S := by
      by_contra hcon
      rw [not_nonempty_iff] at hcon
      have := (inferInstance : IsProbabilityMeasure (κ ω₀)).measure_univ
      rw [univ_eq_empty_iff.2 hcon, measure_empty] at this
      exact zero_ne_one this
    exact ⟨(Classical.choice this, V ω₀)⟩
  obtain ⟨p₀⟩ := hSF
  -- a bound for the test function
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ p, |f p| ≤ B := by
    refine ⟨|C| + |f p₀|, by positivity, fun p => ?_⟩
    have h1 := hC p p₀
    rw [Real.dist_eq] at h1
    linarith [abs_sub_abs_le_abs_sub (f p) (f p₀), le_abs_self C]
  let φ : F → S →ᵇ ℝ := fun v => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f (x, v)) (hL.continuous.comp (by fun_prop)) B fun x => hB _
  have hφ : ∀ v x, φ v x = f (x, v) := fun _ _ => rfl
  -- the distance between two test functions
  let ρ : F → F → ℝ := fun v w => min (L * dist v w) (2 * B)
  have hρ0 : ∀ v w, 0 ≤ ρ v w := fun v w => le_min (by positivity) (by positivity)
  have hρ : ∀ x v w, |φ v x - φ w x| ≤ ρ v w := fun x v w => by
    refine le_min ?_ ?_
    · rw [← Real.dist_eq, hφ, hφ]
      refine (hL.dist_le_mul _ _).trans (le_of_eq ?_)
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    · rw [hφ, hφ]
      linarith [abs_sub (f (x, v)) (f (x, w)), hB (x, v), hB (x, w)]
  have hρc : Continuous fun p : F × F => ρ p.1 p.2 := by fun_prop
  have hρ3 : ∀ u v w, ρ u w ≤ ρ u v + ρ v w := fun u v w => by
    have h1 : (L : ℝ) * dist u w ≤ L * dist u v + L * dist v w := by
      rw [← mul_add]; gcongr; exact dist_triangle _ _ _
    have h2 : 0 ≤ (L : ℝ) * dist u v := by positivity
    have h3 : 0 ≤ (L : ℝ) * dist v w := by positivity
    simp only [ρ]
    rcases min_cases ((L : ℝ) * dist u v) (2 * B) with h4 | h4 <;>
      rcases min_cases ((L : ℝ) * dist v w) (2 * B) with h5 | h5 <;>
      rcases min_cases ((L : ℝ) * dist u w) (2 * B) with h6 | h6 <;> linarith
  -- the limit
  have hlim : ∀ ω, ∫ p, f p ∂((κ ×ₖ @Kernel.deterministic Ω F m₀ mF V hV) ω) =
      ∫ x, φ (V ω) x ∂(κ ω) := fun ω => by
    rw [Kernel.prod_apply, Kernel.deterministic_apply, Measure.prod_dirac,
      integral_map (by fun_prop) hL.continuous.measurable.aestronglyMeasurable]
    rfl
  simp_rw [hlim]
  -- approximation of `V` by simple functions
  have hVs : StronglyMeasurable[m₀] V := hV.stronglyMeasurable
  obtain ⟨W, s, hs, hWf, hW0, hWt⟩ :=
    @exists_finite_range_approx Ω F m₀ _ _ V hVs
  have hWm : ∀ k, Measurable (W k) := fun k => (hW0 k).mono hm le_rfl
  have hW : Tendsto (fun k => ∫ ω, |Y ω| * ρ (V ω) (W k ω) ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k ω => |Y ω| * ρ (V ω) (W k ω)) (f := fun _ => 0) (fun ω => |Y ω| * (2 * B))
      (fun k => hY.abs.aestronglyMeasurable.mul
        (hρc.measurable.comp (hVm.prodMk (hWm k))).aestronglyMeasurable)
      (hY.abs.mul_const _) (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · simpa using this
    · rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hρ0 _ _))]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    · have h1 : Tendsto (fun k => ρ (V ω) (W k ω)) atTop (𝓝 (ρ (V ω) (V ω))) :=
        (hρc.tendsto (V ω, V ω)).comp (tendsto_const_nhds.prodMk_nhds (hWt ω))
      have h2 : ρ (V ω) (V ω) = 0 := by simp [ρ, hB0]
      rw [h2] at h1
      simpa using h1.const_mul |Y ω|
  have hV'' : Tendsto (fun n => ∫ ω, |Y ω| * ρ (V' n ω) (V ω) ∂μ) l (𝓝 0) := by
    have h1 : TendstoInMeasure μ (fun n ω => ρ (V' n ω) (V ω)) l 0 := by
      intro ε hε
      rcases eq_or_ne ε ∞ with rfl | hε'
      · refine tendsto_const_nhds.congr fun n => ?_
        rw [eq_comm, ← nonpos_iff_eq_zero]
        refine (measure_mono (t := ∅) fun ω hω => ?_).trans (by simp)
        exact absurd (top_le_iff.1 hω) (edist_ne_top _ _)
      have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
      have hδ : 0 < ε.toReal / (L + 1) := by positivity
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hVV _ (ENNReal.ofReal_pos.2 hδ)) (fun _ => zero_le) fun n => measure_mono ?_
      intro ω (hω : ε ≤ edist _ _)
      change ENNReal.ofReal _ ≤ edist _ _
      rw [edist_dist] at hω ⊢
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := (ENNReal.le_ofReal_iff_toReal_le hε' dist_nonneg).1 hω
      rw [Pi.zero_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hρ0 _ _)] at h2
      have h3 := h2.trans (min_le_left _ _)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [dist_nonneg (x := V' n ω) (y := V ω)]
    have h2 := tendsto_integral_norm_mul_norm_of_tendstoInMeasure hY
      (Eventually.of_forall fun n => (hρc.measurable.comp_aemeasurable
        ((hV' n).prodMk hVm.aemeasurable)).aestronglyMeasurable) (C := 2 * B)
      (Eventually.of_forall fun n => ae_of_all _ fun ω => by
        change ‖ρ (V' n ω) (V ω)‖ ≤ _
        rw [Real.norm_of_nonneg (hρ0 _ _)]
        exact min_le_right _ _) h1
    refine h2.congr fun n => integral_congr_ae (ae_of_all _ fun ω => ?_)
    change ‖Y ω‖ * ‖ρ (V' n ω) (V ω)‖ = _
    rw [Real.norm_of_nonneg (hρ0 _ _), Real.norm_eq_abs]
  -- integrability
  have hφi : ∀ {Z : Ω → S} {U : Ω → F}, AEMeasurable Z μ → AEMeasurable U μ →
      Integrable (fun ω => Y ω * φ (U ω) (Z ω)) μ := fun hZ hU =>
    hY.mul_bdd (hL.continuous.measurable.comp_aemeasurable (hZ.prodMk hU)).aestronglyMeasurable
      (c := B) (ae_of_all _ fun ω => hB _)
  have hρi : ∀ {U U' : Ω → F}, AEMeasurable U μ → AEMeasurable U' μ →
      Integrable (fun ω => |Y ω| * ρ (U ω) (U' ω)) μ := fun hU hU' =>
    hY.abs.mul_bdd (hρc.measurable.comp_aemeasurable (hU.prodMk hU')).aestronglyMeasurable
      (c := 2 * B) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (hρ0 _ _)]; exact min_le_right _ _)
  have hJm : ∀ {U : Ω → F}, Measurable[m₀] U →
      StronglyMeasurable[m₀] fun ω => ∫ x, φ (U ω) x ∂(κ ω) := fun {U} hU => by
    exact @stronglyMeasurable_integral_param Ω S F m₀ mS _ _ _ mF _ _ κ _ f hL.continuous U hU
  have hJb : ∀ (v : F) ω, ‖∫ x, φ v x ∂(κ ω)‖ ≤ B := fun v ω => by
    simpa using norm_integral_le_of_norm_le_const (μ := κ ω) (f := φ v) (C := B)
      (ae_of_all _ fun x => hB (x, v))
  have hJi : ∀ {U : Ω → F}, Measurable[m₀] U →
      Integrable (fun ω => Y ω * ∫ x, φ (U ω) x ∂(κ ω)) μ := fun hU =>
    hY.mul_bdd ((hJm hU).mono hm).aestronglyMeasurable (c := B) (ae_of_all _ fun ω => hJb _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := (hW.eventually_lt_const (show 0 < ε / 4 by positivity)).exists
  have h1 := Metric.tendsto_nhds.1 (tendsto_integral_simpleFunc h hX hm (hs k) (hWf k) φ hY hYm) (ε / 4)
    (by positivity)
  filter_upwards [h1, hV''.eventually_lt_const (show 0 < ε / 4 by positivity)] with n h2 h3
  rw [Real.dist_eq] at h2 ⊢
  have h4 : |∫ ω, Y ω * f (X n ω, V' n ω) ∂μ - ∫ ω, Y ω * φ (W k ω) (X n ω) ∂μ| ≤
      ∫ ω, |Y ω| * ρ (V' n ω) (V ω) ∂μ + ∫ ω, |Y ω| * ρ (V ω) (W k ω) ∂μ := by
    change |∫ ω, Y ω * φ (V' n ω) (X n ω) ∂μ - _| ≤ _
    rw [← integral_sub (hφi (hX n) (hV' n)) (hφi (hX n) (hWm k).aemeasurable),
      ← integral_add (hρi (hV' n) hVm.aemeasurable) (hρi hVm.aemeasurable (hWm k).aemeasurable)]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      ((hφi (hX n) (hV' n)).sub (hφi (hX n) (hWm k).aemeasurable)).abs
      ((hρi (hV' n) hVm.aemeasurable).add (hρi hVm.aemeasurable (hWm k).aemeasurable))
      (ae_of_all _ fun ω => ?_))
    change |Y ω * φ (V' n ω) (X n ω) - Y ω * φ (W k ω) (X n ω)| ≤ |Y ω| * _ + |Y ω| * _
    rw [← mul_sub, abs_mul, ← mul_add]
    exact mul_le_mul_of_nonneg_left ((hρ _ _ _).trans (hρ3 _ _ _)) (abs_nonneg _)
  have h5 : |∫ ω, Y ω * ∫ x, φ (W k ω) x ∂(κ ω) ∂μ - ∫ ω, Y ω * ∫ x, φ (V ω) x ∂(κ ω) ∂μ| ≤
      ∫ ω, |Y ω| * ρ (V ω) (W k ω) ∂μ := by
    rw [abs_sub_comm, ← integral_sub (hJi hV) (hJi (hW0 k))]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      ((hJi hV).sub (hJi (hW0 k))).abs (hρi hVm.aemeasurable (hWm k).aemeasurable)
      (ae_of_all _ fun ω => ?_))
    change |Y ω * ∫ x, φ (V ω) x ∂(κ ω) - Y ω * ∫ x, φ (W k ω) x ∂(κ ω)| ≤ |Y ω| * _
    rw [← mul_sub, abs_mul, ← integral_sub ((φ _).integrable _) ((φ _).integrable _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simpa using norm_integral_le_of_norm_le_const (μ := κ ω)
      (f := fun x => φ (V ω) x - φ (W k ω) x) (C := ρ (V ω) (W k ω))
      (ae_of_all _ fun x => hρ x (V ω) (W k ω))
  have h6 := abs_le.1 h4
  have h7 := abs_le.1 h5
  have h8 := abs_lt.1 h2
  exact abs_lt.2 ⟨by linarith [h6.1, h7.1, h8.1], by linarith [h6.2, h7.2, h8.2]⟩

/-- **Continuous functions of a stably convergent sequence and of a random parameter** that converges
in measure. The limit is the law of `h (x, V ω)` for `x` with law `κ ω`. -/
theorem StableTendsto.map_prod [TopologicalSpace G] [mG : MeasurableSpace G] [BorelSpace G]
    [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) (h : StableTendsto μ X l κ) {V : Ω → F}
    (hV : Measurable[m₀] V) {V' : ι → Ω → F} (hV' : ∀ n, AEMeasurable (V' n) μ)
    (hVV : TendstoInMeasure μ V' l V) {g : S × F → G} (hg : Continuous g) {κ' : Kernel[m₀, mG] Ω G}
    (hκ' : ∀ᵐ ω ∂μ, κ' ω = (κ ω).map fun x => g (x, V ω)) :
    StableTendsto μ (fun n ω => g (X n ω, V' n ω)) l κ' := by
  refine ((h.prodMk_dirac hm hX hV hV' hVV).continuous_comp hg).congr_kernel (hκ'.mono fun ω hω => ?_)
  rw [Kernel.map_apply _ hg.measurable, Kernel.prod_apply, Kernel.deterministic_apply,
    Measure.prod_dirac, Measure.map_map hg.measurable (by fun_prop), hω]
  rfl

/-- Two sequences in a separable normed space whose difference tends to zero in measure have the same
stable limits. This is `StableTendsto.congr_of_tendstoInMeasure_sub` without the inner product. -/
theorem StableTendsto.congr_of_sub {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [mE : MeasurableSpace E] [BorelSpace E] [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    {Z Z' : ι → Ω → E} {κ : Kernel[m₀, mE] Ω E} [IsMarkovKernel κ]
    (hZ : ∀ n, AEMeasurable (Z n) μ) (hZ' : ∀ n, AEMeasurable (Z' n) μ) (h : StableTendsto μ Z l κ)
    (hsub : TendstoInMeasure μ (fun n ω => Z' n ω - Z n ω) l 0) : StableTendsto μ Z' l κ := by
  have h1 := h.map_prod (G := E) hm hZ (V := fun _ => (0 : E)) measurable_const
    (fun n => (hZ' n).sub (hZ n)) hsub (g := fun p => p.1 + p.2) (continuous_fst.add continuous_snd)
    (κ' := κ) (ae_of_all _ fun ω => by simp)
  simpa using h1

end MartingaleLimit
