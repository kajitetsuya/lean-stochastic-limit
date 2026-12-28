/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import MartingaleLimit.StableLimit

/-!
# Stable convergence in metric spaces and in spaces of continuous functions

* `stableTendsto_of_lipschitz`: bounded Lipschitz test functions suffice for stable convergence in a
  metric space.
* `stableTendsto_of_approx`: the approximation theorem. If `P k ∘ X n` converges stably to the image
  of `κ` under `P k` for each `k`, if `P k x → x`, and if `P k (X n)` is close to `X n` in
  probability uniformly in the tail of `n`, then `X n → κ` stably.
* `AsympEquicontinuousInMeasure`: asymptotic equicontinuity in probability of random functions.
* `stableTendsto_continuousMap`: for a compact metric space `T` and a separable normed space `E`,
  random elements of `C(T, E)` converge stably to `κ` as soon as their finite-dimensional marginals
  do and they are asymptotically equicontinuous. No tightness and no Prokhorov theorem is needed,
  since the limit kernel is given. `stableTendsto_continuousMap_iff` adds the converse.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MartingaleLimit

variable {ι Ω S : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}

section Metric

variable [PseudoMetricSpace S] [mS : MeasurableSpace S] [BorelSpace S]
  {X : ι → Ω → S} {κ : Kernel[m₀, mS] Ω S} [IsMarkovKernel κ]

private theorem integral_withDensity_div {Y : Ω → ℝ} (hYm : Measurable Y) (hY0 : ∀ ω, 0 ≤ Y ω)
    {a : ℝ} (ha : 0 < a) (g : Ω → ℝ) :
    ∫ ω, g ω ∂(μ.withDensity fun ω => ENNReal.ofReal (Y ω / a)) = a⁻¹ * ∫ ω, Y ω * g ω ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul (hYm.div_const a).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (div_nonneg (hY0 ω) ha.le), smul_eq_mul]
  ring

private theorem integrable_mul_integral_kernel (hm : m₀ ≤ mΩ) {f : S → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    Integrable (fun ω => Y ω * ∫ x, f x ∂(κ ω)) μ := by
  have h1 : StronglyMeasurable fun ω => ∫ x, f x ∂(liftKernel hm κ ω) :=
    StronglyMeasurable.integral_kernel hf.measurable.stronglyMeasurable
  refine hY.mul_bdd (c := C) h1.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have := norm_integral_le_of_norm_le_const (μ := κ ω) (f := f) (C := C) (ae_of_all _ hC)
  simpa using this

private theorem tendsto_of_lipschitz_nonneg [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) {Y : Ω → ℝ} (hY : Integrable Y μ) (hYm : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω)
    (h : ∀ f : S → ℝ, (∃ C, ∀ x y, dist (f x) (f y) ≤ C) → (∃ L, LipschitzWith L f) →
      Tendsto (fun n => ∫ ω, Y ω * f (X n ω) ∂μ) l (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂μ)))
    (f : S →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, Y ω * f (X n ω) ∂μ) l (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂μ)) := by
  set a := ∫ ω, Y ω ∂μ with ha
  rcases eq_or_ne a 0 with h0 | h0
  · have hY1 : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hY0 hY).1 h0
    have e : ∀ Z : Ω → ℝ, ∫ ω, Y ω * Z ω ∂μ = 0 := fun Z =>
      integral_eq_zero_of_ae (by filter_upwards [hY1] with ω hω; simp [hω])
    simp_rw [e]
    exact tendsto_const_nhds
  have ha0 : 0 < a := lt_of_le_of_ne (integral_nonneg hY0) (Ne.symm h0)
  set ν : Measure Ω := μ.withDensity fun ω => ENNReal.ofReal (Y ω / a) with hν
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hY.div_const a)
        (ae_of_all _ fun ω => div_nonneg (hY0 ω) ha0.le), integral_div, ← ha, div_self h0,
      ENNReal.ofReal_one]⟩
  have hXν : ∀ n, AEMeasurable (X n) ν := fun n =>
    (hX n).mono_ac (withDensity_absolutelyContinuous _ _)
  let P : ι → ProbabilityMeasure S := fun n => ⟨ν.map (X n), inferInstance⟩
  let Q : ProbabilityMeasure S := ⟨(ν ⊗ₘ liftKernel hm κ).map Prod.snd,
    inferInstance⟩
  have eP : ∀ (g : S → ℝ) (_ : Continuous g) n,
      ∫ x, g x ∂(P n : Measure S) = a⁻¹ * ∫ ω, Y ω * g (X n ω) ∂μ := fun g hg n => by
    change ∫ x, g x ∂(ν.map (X n)) = _
    rw [integral_map (hXν n) hg.measurable.aestronglyMeasurable, integral_withDensity_div hYm hY0 ha0]
  have eQ : ∀ (g : S → ℝ) (_ : Continuous g) (C : ℝ) (_ : ∀ x, ‖g x‖ ≤ C),
      ∫ x, g x ∂(Q : Measure S) = a⁻¹ * ∫ ω, Y ω * ∫ x, g x ∂(κ ω) ∂μ := fun g hg C hC => by
    change ∫ x, g x ∂((ν ⊗ₘ liftKernel hm κ).map Prod.snd) = _
    rw [integral_map measurable_snd.aemeasurable hg.measurable.aestronglyMeasurable,
      Measure.integral_compProd (show Integrable (fun p : Ω × S => g p.2) (ν ⊗ₘ liftKernel hm κ) from
        Integrable.of_bound (hg.measurable.comp measurable_snd).aestronglyMeasurable C
          (ae_of_all _ fun p => hC _)),
      integral_withDensity_div hYm hY0 ha0]
    rfl
  have hPQ : Tendsto P l (𝓝 Q) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    rintro g ⟨C, hC⟩ ⟨L, hL⟩
    have hb : ∃ C', ∀ x, ‖g x‖ ≤ C' := by
      rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
      · exact ⟨0, fun x => hS.elim x⟩
      · refine ⟨C + ‖g x₀‖, fun x => ?_⟩
        have h1 := hC x x₀
        rw [dist_eq_norm] at h1
        linarith [norm_sub_norm_le (g x) (g x₀)]
    obtain ⟨C', hC'⟩ := hb
    rw [eQ g hL.continuous C' hC']
    simp_rw [eP g hL.continuous]
    exact (h g ⟨C, hC⟩ ⟨L, hL⟩).const_mul _
  have h2 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hPQ f).const_mul a
  rw [eQ f f.continuous ‖f‖ f.norm_coe_le_norm] at h2
  simp_rw [eP f f.continuous, mul_inv_cancel_left₀ h0] at h2
  exact h2

/-- **Bounded Lipschitz test functions suffice** for stable convergence in a (pseudo)metric
space. -/
theorem stableTendsto_of_lipschitz [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ)
    (h : ∀ f : S → ℝ, (∃ C, ∀ x y, dist (f x) (f y) ≤ C) → (∃ L, LipschitzWith L f) →
      ∀ Y : Ω → ℝ, Integrable Y μ → StronglyMeasurable[m₀] Y →
      Tendsto (fun n => ∫ ω, Y ω * f (X n ω) ∂μ) l (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂μ))) :
    StableTendsto μ X l κ := by
  intro f Y hY hYm
  have hpos : ∀ Z : Ω → ℝ, Integrable Z μ → StronglyMeasurable[m₀] Z → (∀ ω, 0 ≤ Z ω) →
      Tendsto (fun n => ∫ ω, Z ω * f (X n ω) ∂μ) l
        (𝓝 (∫ ω, Z ω * ∫ x, f x ∂(κ ω) ∂μ)) := fun Z hZ hZm hZ0 =>
    tendsto_of_lipschitz_nonneg hm hX hZ (hZm.measurable.mono hm le_rfl) hZ0
      (fun g hg hg' => h g hg hg' Z hZ hZm) f
  have hp := hpos (fun ω => max (Y ω) 0) hY.pos_part
    (hYm.measurable.max measurable_const).stronglyMeasurable fun _ => le_max_right _ _
  have hn := hpos (fun ω => max (-Y ω) 0) hY.neg_part
    (hYm.measurable.neg.max measurable_const).stronglyMeasurable fun _ => le_max_right _ _
  have hfX : ∀ n, AEStronglyMeasurable (fun ω => f (X n ω)) μ := fun n =>
    (f.continuous.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable
  have hfb : ∀ n, ∀ᵐ ω ∂μ, ‖f (X n ω)‖ ≤ ‖f‖ := fun n =>
    ae_of_all _ fun ω => f.norm_coe_le_norm _
  have e : ∀ x y : ℝ, max x 0 * y - max (-x) 0 * y = x * y := fun x y => by
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have h3 := hp.sub hn
  rw [← integral_sub
    (integrable_mul_integral_kernel hm f.continuous f.norm_coe_le_norm hY.pos_part)
    (integrable_mul_integral_kernel hm f.continuous f.norm_coe_le_norm hY.neg_part)] at h3
  simp_rw [← integral_sub (hY.pos_part.mul_bdd (hfX _) (hfb _))
    (hY.neg_part.mul_bdd (hfX _) (hfb _)), e] at h3
  exact h3

/-- **Approximation theorem for stable convergence.** Let `P k` be continuous maps with
`P k x → x` for every `x`. If `P k ∘ X n` converges stably to the image of `κ` under `P k` for every
`k`, and `P k (X n)` is close to `X n` in probability, uniformly over the tail of `n`, for large
`k`, then `X n` converges stably to `κ`. -/
theorem stableTendsto_of_approx [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) {P : ℕ → S → S} (hP : ∀ k, Continuous (P k))
    (hPx : ∀ x, Tendsto (fun k => P k x) atTop (𝓝 x))
    (h : ∀ k, StableTendsto μ (fun n ω => P k (X n ω)) l (κ.map (P k)))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η →
      ∀ᶠ k in atTop, ∀ᶠ n in l, μ {ω | ε ≤ dist (P k (X n ω)) (X n ω)} ≤ η) :
    StableTendsto μ X l κ := by
  refine stableTendsto_of_lipschitz hm hX ?_
  rintro f ⟨C, hC⟩ ⟨L, hL⟩ Y hY hYm
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · have : IsEmpty Ω := by
      refine ⟨fun ω => ?_⟩
      have := (inferInstance : IsProbabilityMeasure (κ ω)).measure_univ
      simp [Set.eq_empty_of_isEmpty] at this
    simp only [integral_of_isEmpty]
    exact tendsto_const_nhds
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC x₀ x₀)
  have hfb : ∀ x, ‖f x‖ ≤ C + ‖f x₀‖ := fun x => by
    have h1 := hC x x₀
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (f x) (f x₀)]
  set B := C + ‖f x₀‖
  have hfc := hL.continuous
  let F : S →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hfc B hfb
  -- the limits converge
  have hlim : Tendsto (fun k => ∫ ω, Y ω * ∫ x, f (P k x) ∂(κ ω) ∂μ) atTop
      (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖Y ω‖ * B)
      (fun k => (integrable_mul_integral_kernel hm (hfc.comp (hP k)) (fun x => hfb _)
        hY).aestronglyMeasurable) (hY.norm.mul_const _)
      (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa using norm_integral_le_of_norm_le_const (μ := κ ω) (f := fun x => f (P k x)) (C := B)
        (ae_of_all _ fun x => hfb _)
    · refine Tendsto.const_mul _ (tendsto_integral_of_dominated_convergence (fun _ => B)
        (fun k => (hfc.comp (hP k)).measurable.aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun x => hfb _) (ae_of_all _ fun x => ?_))
      exact (hfc.tendsto x).comp (hPx x)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set D := ∫ ω, |Y ω| ∂μ with hD
  have hD0 : 0 ≤ D := integral_nonneg fun ω => abs_nonneg _
  -- choice of the closeness level
  set ε₁ : ℝ := ε / (4 * (L * D + 1)) with hε₁
  have hLD : 0 < (L : ℝ) * D + 1 := by positivity
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁' : L * ε₁ * D ≤ ε / 4 := by
    have : ε₁ * (L * D + 1) = ε / 4 := by rw [hε₁]; field_simp
    nlinarith
  obtain ⟨η, hη0, hη⟩ := exists_pos_setLIntegral_lt_of_measure_lt (μ := μ)
    (f := fun ω => ‖Y ω‖ₑ) hY.2.ne (ε := ENNReal.ofReal (ε / (4 * (C + 1))))
    (by simpa using (by positivity : 0 < ε / (4 * (C + 1))))
  obtain ⟨η', hη'0, hη'⟩ := exists_between hη0
  obtain ⟨k, hk1, hk2⟩ := ((hclose ε₁ hε₁0 η' hη'0).and
    ((Metric.tendsto_nhds.1 hlim) (ε / 4) (by positivity))).exists
  have h2 := h k F Y hY hYm
  have e2 : ∀ ω, ∫ x, F x ∂((κ.map (P k)) ω) = ∫ x, f (P k x) ∂(κ ω) := fun ω => by
    rw [Kernel.map_apply _ (hP k).measurable,
      integral_map (hP k).measurable.aemeasurable F.continuous.measurable.aestronglyMeasurable]
    rfl
  simp_rw [e2] at h2
  filter_upwards [hk1, (Metric.tendsto_nhds.1 h2) (ε / 4) (by positivity)] with n hn1 hn2
  have hme : ∀ g : S → ℝ, Continuous g → AEStronglyMeasurable (fun ω => g (X n ω)) μ := fun g hg =>
    (hg.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable
  have hi1 : Integrable (fun ω => Y ω * f (X n ω)) μ :=
    hY.mul_bdd (hme f hfc) (ae_of_all _ fun ω => hfb _)
  have hi2 : Integrable (fun ω => Y ω * f (P k (X n ω))) μ :=
    hY.mul_bdd (hme _ (hfc.comp (hP k))) (ae_of_all _ fun ω => hfb _)
  set A : Set Ω := {ω | ε₁ ≤ dist (P k (X n ω)) (X n ω)} with hA
  have hAm : NullMeasurableSet A μ :=
    nullMeasurableSet_le aemeasurable_const
      ((show Continuous fun x => dist (P k x) x by
        have := hP k; fun_prop).measurable.comp_aemeasurable (hX n))
  have hIA : ∫ ω in A, |Y ω| ∂μ ≤ ε / (4 * (C + 1)) := by
    have h5 := hη A (hn1.trans_lt hη')
    have h6 : ENNReal.ofReal (∫ ω in A, |Y ω| ∂μ) = ∫⁻ ω in A, ‖Y ω‖ₑ ∂μ :=
      ofReal_integral_norm_eq_lintegral_eNorm hY.integrableOn
    rw [← h6] at h5
    exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 h5).le
  have h7 : |∫ ω, Y ω * f (X n ω) ∂μ - ∫ ω, Y ω * f (P k (X n ω)) ∂μ| ≤ ε / 2 := by
    rw [← integral_sub hi1 hi2]
    refine abs_integral_le_integral_abs.trans ?_
    have hgi : Integrable (fun ω => L * ε₁ * |Y ω| + C * A.indicator (fun ω => |Y ω|) ω) μ :=
      (hY.abs.const_mul _).add ((hY.abs.indicator₀ hAm).const_mul _)
    refine (integral_mono (hi1.sub hi2).abs hgi fun ω => ?_).trans ?_
    · simp only [Pi.sub_apply]
      rw [← mul_sub, abs_mul, ← Real.dist_eq]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω]
        have := hC (X n ω) (P k (X n ω))
        have h8 : 0 ≤ (L : ℝ) * ε₁ * |Y ω| := by positivity
        nlinarith [abs_nonneg (Y ω)]
      · rw [indicator_of_notMem hω]
        have h9 : dist (P k (X n ω)) (X n ω) < ε₁ := not_le.1 hω
        have h8 := hL.dist_le_mul (X n ω) (P k (X n ω))
        rw [dist_comm (X n ω)] at h8
        have h10 := h8.trans (mul_le_mul_of_nonneg_left h9.le L.2)
        have := mul_le_mul_of_nonneg_left h10 (abs_nonneg (Y ω))
        simp only [mul_zero, add_zero]
        exact this.trans (le_of_eq (by ring))
    · rw [integral_add (hY.abs.const_mul _) ((hY.abs.indicator₀ hAm).const_mul _),
        integral_const_mul, integral_const_mul, integral_indicator₀ hAm]
      have h11 : C * ∫ ω in A, |Y ω| ∂μ ≤ ε / 4 := by
        refine (mul_le_mul_of_nonneg_left hIA hC0).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  rw [Real.dist_eq] at hk2 hn2 ⊢
  have e3 : ∀ ω, F (P k (X n ω)) = f (P k (X n ω)) := fun _ => rfl
  simp_rw [e3] at hn2
  rw [abs_lt] at hk2 hn2 ⊢
  rw [abs_le] at h7
  constructor <;> linarith [h7.1, h7.2, hk2.1, hk2.2, hn2.1, hn2.2]

end Metric

/-! ### Spaces of continuous functions -/

section ContinuousMap

variable {T E : Type*} [PseudoMetricSpace T]

/-- **Asymptotic equicontinuity in probability** of random functions `X n ω : T → E`: for all
`ε, η > 0` there is `δ > 0` such that, along `l`, the probability that some two points within `δ` of
each other have values at least `ε` apart is at most `η`. -/
def AsympEquicontinuousInMeasure [PseudoMetricSpace E] (μ : Measure Ω) (X : ι → Ω → T → E)
    (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ η : ℝ≥0∞, 0 < η → ∃ δ > 0, ∀ᶠ n in l,
    μ {ω | ∃ s t, dist s t < δ ∧ ε ≤ dist (X n ω s) (X n ω t)} ≤ η

variable [CompactSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [CompactSpace T] in
private theorem exists_weighted {I : Type*} [Fintype I] {φ : I → T → ℝ}
    (hφc : ∀ i, Continuous (φ i)) (hΦ : ∀ t, 0 < ∑ i, φ i t) :
    ∃ R : (I → E) → C(T, E), Continuous R ∧
      ∀ y t, R y t = (∑ i, φ i t)⁻¹ • ∑ i, φ i t • y i := by
  suffices hjc : Continuous (Function.uncurry fun (y : I → E) (t : T) =>
      (∑ i, φ i t)⁻¹ • ∑ i, φ i t • y i) by
    exact ⟨fun y => ⟨_, hjc.comp (Continuous.prodMk_right y)⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ hjc, fun _ _ => rfl⟩
  refine Continuous.smul (Continuous.inv₀ ?_ fun p => (hΦ p.2).ne') ?_
  · exact continuous_finsetSum _ fun i _ => (hφc i).comp continuous_snd
  · exact continuous_finsetSum _ fun i _ =>
      ((hφc i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)

omit [PseudoMetricSpace T] [CompactSpace T] in
private theorem norm_weighted_sub_le {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < ∑ i, w i) (y : I → E) (z : E) {ε : ℝ} (h : ∀ i, w i ≠ 0 → ‖y i - z‖ ≤ ε) :
    ‖(∑ i, w i)⁻¹ • ∑ i, w i • y i - z‖ ≤ ε := by
  have e : (∑ i, w i)⁻¹ • ∑ i, w i • y i - z = (∑ i, w i)⁻¹ • ∑ i, w i • (y i - z) := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [smul_sub, smul_smul _ _ z, inv_mul_cancel₀ hW.ne', one_smul]
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hW.le, inv_mul_le_iff₀ hW, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_of_nonneg (hw i)]
  by_cases h0 : w i = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h i h0) (hw i)

/-- Continuous functions on a compact metric space are recovered from their values on a finite
net, through a continuous map, up to their modulus of continuity. -/
theorem exists_continuous_interpolation (T E : Type*) [PseudoMetricSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {δ : ℝ} (hδ : 0 < δ) :
    ∃ (N : Finset T) (R : (N → E) → C(T, E)), Continuous R ∧ ∀ (x : C(T, E)) (ε : ℝ), 0 ≤ ε →
      (∀ s t, dist s t < δ → dist (x s) (x t) ≤ ε) → dist (R fun i => x i) x ≤ ε := by
  obtain ⟨N₀, -, hN₀, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := T)) hδ
  obtain ⟨N, hN⟩ : ∃ N : Finset T, ∀ t, ∃ i ∈ N, dist t i < δ := ⟨hN₀.toFinset, fun t => by
    have ht := hcov (mem_univ t)
    simp only [mem_iUnion, exists_prop] at ht
    obtain ⟨i, hi, hti⟩ := ht
    exact ⟨i, hN₀.mem_toFinset.2 hi, hti⟩⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : N → T → ℝ, ∀ i t, φ i t = max 0 (δ - dist t i) := ⟨_, fun _ _ => rfl⟩
  have hφc : ∀ i, Continuous (φ i) := fun i => by
    rw [funext (hφ i)]; fun_prop
  have hφ0 : ∀ i t, 0 ≤ φ i t := fun i t => by rw [hφ]; exact le_max_left _ _
  have hΦ : ∀ t, 0 < ∑ i, φ i t := fun t => by
    obtain ⟨i, hi, hti⟩ := hN t
    refine Finset.sum_pos' (fun i _ => hφ0 i t) ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
    rw [hφ]
    exact lt_max_of_lt_right (sub_pos.2 hti)
  obtain ⟨R, hRc, hR⟩ := exists_weighted (E := E) hφc hΦ
  refine ⟨N, R, hRc, fun x ε hε hx => ?_⟩
  rw [ContinuousMap.dist_le hε]
  intro t
  rw [dist_eq_norm, hR]
  refine norm_weighted_sub_le (fun i => hφ0 i t) (hΦ t) _ _ fun i hi => ?_
  rw [← dist_eq_norm]
  refine hx _ _ (not_le.1 fun h => hi ?_)
  rw [hφ]
  refine max_eq_left ?_
  rw [dist_comm] at h
  linarith

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {X : ι → Ω → C(T, E)} {κ : Kernel[m₀, ContinuousMap.measurableSpace] Ω C(T, E)}
  [IsMarkovKernel κ]

/-- **Stable functional limit theorem in `C(T, E)`**, for a compact metric space `T`. If the
finite-dimensional marginals of `X n` converge stably to those of the Markov kernel `κ`, and the
`X n` are asymptotically equicontinuous in probability, then `X n → κ` stably in `C(T, E)`. -/
theorem stableTendsto_continuousMap [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ)
    (hfidi : ∀ N : Finset T, StableTendsto μ (fun n ω (i : N) => X n ω i) l
      (κ.map fun (x : C(T, E)) (i : N) => x i))
    (hequi : AsympEquicontinuousInMeasure μ (fun n ω => X n ω) l) :
    StableTendsto μ X l κ := by
  have hδ : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k => Nat.one_div_pos_of_nat
  choose N R hRc hR using fun k => exists_continuous_interpolation T E (hδ k)
  have hev : ∀ k, Continuous fun (x : C(T, E)) (i : N k) => x i := fun k =>
    continuous_pi fun i => continuous_eval_const (i : T)
  refine stableTendsto_of_approx hm hX (P := fun k x => R k fun i => x i)
    (fun k => (hRc k).comp (hev k)) (fun x => ?_) (fun k => ?_) fun ε hε η hη => ?_
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ0, hx⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous x.continuous) (ε / 2) (by positivity)
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ0]
      with k hk
    exact (hR k x (ε / 2) (by positivity) fun s t hst => (hx (hst.trans hk)).le).trans_lt
      (by linarith)
  · have h := (hfidi (N k)).continuous_comp (hRc k)
    rwa [← Kernel.map_comp_right _ (hev k).measurable (hRc k).measurable] at h
  · obtain ⟨δ, hδ0, hx⟩ := hequi (ε / 2) (by positivity) η hη
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ0]
      with k hk
    filter_upwards [hx] with n hn
    refine le_trans (measure_mono fun ω hω => ?_) hn
    by_contra hcon
    simp only [mem_ofPred_eq, not_exists, not_and, not_le] at hcon
    have := hR k (X n ω) (ε / 2) (by positivity) fun s t hst => (hcon s t (hst.trans hk)).le
    have hω' : ε ≤ dist (R k fun i => X n ω i) (X n ω) := hω
    linarith

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Asymptotic equicontinuity is necessary: it follows from stable convergence in `C(T, E)`. -/
theorem StableTendsto.asympEquicontinuousInMeasure [IsProbabilityMeasure μ] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) (h : StableTendsto μ X l κ) :
    AsympEquicontinuousInMeasure μ (fun n ω => X n ω) l := by
  intro ε hε η hη
  set F : ℕ → Set C(T, E) := fun k =>
    {x | ∃ s t, dist s t ≤ 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (x s) (x t)} with hF
  have hFc : ∀ k, IsClosed (F k) := fun k => by
    have h1 : IsClosed {p : C(T, E) × (T × T) | dist p.2.1 p.2.2 ≤ 1 / ((k : ℝ) + 1) ∧
        ε ≤ dist (p.1 p.2.1) (p.1 p.2.2)} := by
      have h2 : Continuous fun p : C(T, E) × (T × T) => dist p.2.1 p.2.2 := by fun_prop
      have h3 : Continuous fun p : C(T, E) × (T × T) => dist (p.1 p.2.1) (p.1 p.2.2) := by fun_prop
      exact (isClosed_le h2 continuous_const).inter (isClosed_le continuous_const h3)
    convert isClosedMap_fst_of_compactSpace _ h1 using 1
    ext x
    simp [hF]
  have hFa : Antitone F := fun a b hab x ⟨s, t, h1, h2⟩ =>
    ⟨s, t, h1.trans (Nat.one_div_le_one_div hab), h2⟩
  have hF0 : ⋂ k, F k = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨δ, hδ0, hu⟩ := Metric.uniformContinuous_iff.1
      (CompactSpace.uniformContinuous_of_continuous x.continuous) ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ0
    obtain ⟨s, t, h1, h2⟩ := mem_iInter.1 hx k
    exact absurd (hu (h1.trans_lt hk)) (not_lt.2 h2)
  have hd := h.tendstoInDistribution hm hX
  set Q : Measure C(T, E) := (μ ⊗ₘ liftKernel hm κ).map Prod.snd with hQ
  have hQF : Tendsto (fun k => Q (F k)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := Q)
      (fun k => (hFc k).measurableSet.nullMeasurableSet) hFa ⟨0, measure_ne_top _ _⟩
    rwa [hF0, measure_empty] at this
  obtain ⟨k, hk⟩ := (hQF.eventually_lt_const hη).exists
  refine ⟨1 / ((k : ℝ) + 1), Nat.one_div_pos_of_nat, ?_⟩
  have h3 : limsup (fun n => (μ.map (X n)) (F k)) l ≤ Q (F k) :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hd.tendsto (hFc k)
  filter_upwards [eventually_lt_of_limsup_lt (h3.trans_lt hk)] with n hn
  rw [Measure.map_apply_of_aemeasurable (hX n) (hFc k).measurableSet] at hn
  refine le_trans (measure_mono ?_) hn.le
  rintro ω ⟨s, t, h1, h2⟩
  exact ⟨s, t, h1.le, h2⟩

/-- Stable convergence in `C(T, E)` is equivalent to stable convergence of the finite-dimensional
marginals together with asymptotic equicontinuity in probability. -/
theorem stableTendsto_continuousMap_iff [IsProbabilityMeasure μ] [l.IsCountablyGenerated]
    (hm : m₀ ≤ mΩ) (hX : ∀ n, AEMeasurable (X n) μ) :
    StableTendsto μ X l κ ↔
      (∀ N : Finset T, StableTendsto μ (fun n ω (i : N) => X n ω i) l
        (κ.map fun (x : C(T, E)) (i : N) => x i)) ∧
      AsympEquicontinuousInMeasure μ (fun n ω => X n ω) l :=
  ⟨fun h => ⟨fun _ => h.continuous_comp (continuous_pi fun i => continuous_eval_const (i : T)),
    h.asympEquicontinuousInMeasure hm hX⟩, fun h => stableTendsto_continuousMap hm hX h.1 h.2⟩

end ContinuousMap

end MartingaleLimit
