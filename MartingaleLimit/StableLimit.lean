/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.InMeasure
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Stable convergence and characteristic functions

Random elements `X n : Ω → E` converge **stably**, relative to a sub-σ-field `m₀`, to a Markov
kernel `κ` from `(Ω, m₀)` to `E` if `∫ Y f(X n) → ∫ Y(ω) ∫ f dκ(ω)` for every bounded continuous
`f` and every integrable `m₀`-measurable `Y`. The kernel is the conditional law of the limit given
`m₀`. For a constant kernel this is mixing (Rényi) convergence, and for the trivial σ-field it is
convergence in distribution.

## Main declarations

* `StableTendsto μ X l κ`: stable convergence.
* `stableTendsto_iff_charFun`: **Lévy's continuity theorem for stable convergence** in a
  finite-dimensional inner product space.
* `StableTendsto.tendstoInDistribution`: stable convergence implies convergence in distribution to
  the mixture of the kernel.
* `StableTendsto.continuous_comp`: the continuous mapping theorem.
* `StableTendsto.congr_of_tendstoInMeasure_sub`: a perturbation that vanishes in measure does not
  change the stable limit.
* `StableTendsto.prodMk`: joint convergence with `V n` that tends in measure to an `m₀`-measurable
  `V`, which is the stable form of Slutsky's theorem and the reason stable convergence is useful
  for random norming.
* `gaussianKernel`, `multivariateGaussianKernel`: Gaussian kernels with random mean and variance.

## References

* Rényi (1963), *Sankhyā A* 25, 293–302; Aldous and Eagleson (1978), *Ann. Probab.* 6, 325–331.
* Häusler and Luschgy (2015), *Stable Convergence and Stable Limit Theorems*, Chapters 2 and 3.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Complex
open scoped ENNReal NNReal BoundedContinuousFunction RealInnerProductSpace

namespace MartingaleLimit

variable {ι Ω E F : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}

/-- A kernel from the coarser measurable space `(Ω, m₀)`, seen as a kernel from `(Ω, mΩ)`. -/
def liftKernel [mE : MeasurableSpace E] (hm : m₀ ≤ mΩ) (κ : Kernel[m₀, mE] Ω E) :
    Kernel[mΩ, mE] Ω E where
  toFun := κ
  measurable' := κ.measurable.mono hm le_rfl

@[simp]
theorem liftKernel_apply [mE : MeasurableSpace E] (hm : m₀ ≤ mΩ) (κ : Kernel[m₀, mE] Ω E) (ω : Ω) :
    liftKernel hm κ ω = κ ω := rfl

instance [mE : MeasurableSpace E] (hm : m₀ ≤ mΩ) (κ : Kernel[m₀, mE] Ω E) [IsMarkovKernel κ] :
    IsMarkovKernel (liftKernel hm κ) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (κ ω))⟩

/-- **Stable convergence** of `X n : Ω → E` along `l`, relative to the sub-σ-field `m₀`, to the
kernel `κ` from `(Ω, m₀)` to `E`: `∫ Y f(X n) dμ → ∫ Y(ω) (∫ f dκ(ω)) dμ(ω)` for every bounded
continuous real `f` and every integrable `m₀`-measurable real `Y`. -/
def StableTendsto [TopologicalSpace E] [mE : MeasurableSpace E] (μ : Measure[mΩ] Ω)
    (X : ι → Ω → E) (l : Filter ι) (κ : Kernel[m₀, mE] Ω E) : Prop :=
  ∀ (f : E →ᵇ ℝ) (Y : Ω → ℝ), Integrable Y μ → StronglyMeasurable[m₀] Y →
    Tendsto (fun n => ∫ ω, Y ω * f (X n ω) ∂μ) l (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂μ))

section Basic

variable [TopologicalSpace E] [mE : MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace F] [mF : MeasurableSpace F] [BorelSpace F]
  {X : ι → Ω → E} {κ : Kernel[m₀, mE] Ω E}

/-- **Continuous mapping theorem** for stable convergence. -/
theorem StableTendsto.continuous_comp (h : StableTendsto μ X l κ) {g : E → F}
    (hg : Continuous g) :
    StableTendsto μ (fun n ω => g (X n ω)) l (κ.map g) := by
  intro f Y hY hYm
  have h1 := h (f.compContinuous ⟨g, hg⟩) Y hY hYm
  have e : ∀ ω, ∫ y, f y ∂((κ.map g) ω) = ∫ x, f (g x) ∂(κ ω) := fun ω => by
    rw [Kernel.map_apply _ hg.measurable,
      integral_map hg.measurable.aemeasurable (by fun_prop)]
  simp_rw [e]
  exact h1

/-- Stable convergence implies convergence in distribution, and the limit is the second coordinate
under `μ ⊗ₘ κ`, whose law is the mixture `∫ κ(ω) dμ(ω)`. -/
theorem StableTendsto.tendstoInDistribution [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (hm : m₀ ≤ mΩ) (hX : ∀ n, AEMeasurable (X n) μ) (h : StableTendsto μ X l κ) :
    TendstoInDistribution X l Prod.snd (fun _ => μ) (μ ⊗ₘ liftKernel hm κ) := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX measurable_snd.aemeasurable]
  intro f
  have h1 := h f (fun _ => 1) (integrable_const _) stronglyMeasurable_const
  simp only [one_mul] at h1
  have hi : Integrable (fun p : Ω × E => f p.2) (μ ⊗ₘ liftKernel hm κ) :=
    Integrable.of_bound (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  rw [Measure.integral_compProd hi]
  exact h1

end Basic

/-! ### Lévy's continuity theorem -/

section Levy

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mE : MeasurableSpace E] [BorelSpace E] [IsFiniteMeasure μ]
  {X : ι → Ω → E} {κ : Kernel[m₀, mE] Ω E} [IsMarkovKernel κ]

omit [IsFiniteMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem integrable_mul_bcf (hm : m₀ ≤ mΩ) (f : E →ᵇ ℝ) {Y : Ω → ℝ} (hY : Integrable Y μ) :
    Integrable (fun ω => Y ω * ∫ x, f x ∂(κ ω)) μ := by
  have h1 : StronglyMeasurable fun ω => ∫ x, f x ∂(liftKernel hm κ ω) :=
    StronglyMeasurable.integral_kernel f.continuous.measurable.stronglyMeasurable
  refine hY.mul_bdd (c := ‖f‖) h1.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
  have := norm_integral_le_of_norm_le_const (μ := κ ω) (f := f) (C := ‖f‖)
    (ae_of_all _ fun x => f.norm_coe_le_norm x)
  simpa using this

/-- The heart of the continuity theorem: nonnegative test variables, along a sequence. A
nonnegative `Y` is a density, and Lévy's theorem applies under the new measure. -/
private theorem tendsto_of_charFun_nonneg (hm : m₀ ≤ mΩ) {X : ℕ → Ω → E}
    (hX : ∀ n, AEMeasurable (X n) μ) {Y : Ω → ℝ} (hY : Integrable Y μ) (hYm : Measurable Y)
    (hY0 : ∀ ω, 0 ≤ Y ω)
    (h : ∀ u : E, Tendsto (fun n => ∫ ω, (Y ω : ℂ) * cexp (⟪X n ω, u⟫ * I) ∂μ) atTop
      (𝓝 (∫ ω, (Y ω : ℂ) * charFun (κ ω) u ∂μ))) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, Y ω * f (X n ω) ∂μ) atTop
      (𝓝 (∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂μ)) := by
  set a := ∫ ω, Y ω ∂μ with ha
  rcases eq_or_ne a 0 with h0 | h0
  · have hY1 : Y =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hY0 hY).1 h0
    have e : ∀ Z : Ω → ℝ, ∫ ω, Y ω * Z ω ∂μ = 0 := fun Z =>
      integral_eq_zero_of_ae (by filter_upwards [hY1] with ω hω; simp [hω])
    simp_rw [e]
    exact tendsto_const_nhds
  have ha0 : 0 < a := lt_of_le_of_ne (integral_nonneg hY0) (Ne.symm h0)
  set ν : Measure Ω := μ.withDensity fun ω => ENNReal.ofReal (Y ω / a) with hν
  have hdm : Measurable fun ω => ENNReal.ofReal (Y ω / a) := (hYm.div_const a).ennreal_ofReal
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hY.div_const a)
        (ae_of_all _ fun ω => div_nonneg (hY0 ω) ha0.le), integral_div, ← ha, div_self h0,
      ENNReal.ofReal_one]⟩
  have hνμ : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hint : ∀ {G : Type _} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Ω → G),
      ∫ ω, g ω ∂ν = ∫ ω, (Y ω / a) • g ω ∂μ := fun g => by
    rw [hν, integral_withDensity_eq_integral_toReal_smul hdm (ae_of_all _ fun _ =>
      ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (div_nonneg (hY0 _) ha0.le)]
  have hXν : ∀ n, AEMeasurable (X n) ν := fun n => (hX n).mono_ac hνμ
  -- convergence in distribution under `ν`
  have hdist : TendstoInDistribution X atTop Prod.snd (fun _ => ν) (ν ⊗ₘ liftKernel hm κ) := by
    refine TendstoInDistribution.of_tendsto_charFun hXν measurable_snd.aemeasurable fun u => ?_
    have e1 : ∀ n, charFun (ν.map (X n)) u =
        (a : ℂ)⁻¹ * ∫ ω, (Y ω : ℂ) * cexp (⟪X n ω, u⟫ * I) ∂μ := fun n => by
      rw [charFun_apply, integral_map (hXν n) (by fun_prop), hint, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [real_smul, ofReal_div]
      ring
    have hi : Integrable (fun p : Ω × E => cexp (⟪p.2, u⟫ * I)) (ν ⊗ₘ liftKernel hm κ) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => by simp [norm_exp_ofReal_mul_I])
    have e2 : charFun ((ν ⊗ₘ liftKernel hm κ).map Prod.snd) u =
        (a : ℂ)⁻¹ * ∫ ω, (Y ω : ℂ) * charFun (κ ω) u ∂μ := by
      rw [charFun_apply, integral_map measurable_snd.aemeasurable (by fun_prop),
        Measure.integral_compProd hi, hint, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [real_smul, ofReal_div, liftKernel_apply, charFun_apply]
      ring
    simp_rw [e1]
    rw [e2]
    exact (h u).const_mul _
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hXν measurable_snd.aemeasurable]
    at hdist
  have h2 := (hdist f).const_mul a
  have hi : Integrable (fun p : Ω × E => f p.2) (ν ⊗ₘ liftKernel hm κ) :=
    Integrable.of_bound (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun p => f.norm_coe_le_norm _)
  rw [Measure.integral_compProd hi] at h2
  simp_rw [hint, ← integral_const_mul] at h2
  have e3 : ∀ x y : ℝ, a * (x / a) • y = x * y := fun x y => by
    rw [smul_eq_mul]; field_simp
  simpa only [e3, liftKernel_apply] using h2

/-- **Lévy's continuity theorem for stable convergence**, sufficiency: in a finite-dimensional inner
product space, `X n → κ` stably relative to `m₀` as soon as
`∫ Y exp(i⟨X n, u⟩) → ∫ Y(ω) φ_{κ(ω)}(u)` for every `u` and every integrable `m₀`-measurable `Y`. -/
theorem stableTendsto_of_charFun [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ)
    (h : ∀ (u : E) (Y : Ω → ℝ), Integrable Y μ → StronglyMeasurable[m₀] Y →
      Tendsto (fun n => ∫ ω, (Y ω : ℂ) * cexp (⟪X n ω, u⟫ * I) ∂μ) l
        (𝓝 (∫ ω, (Y ω : ℂ) * charFun (κ ω) u ∂μ))) :
    StableTendsto μ X l κ := by
  intro f Y hY hYm
  refine tendsto_of_seq_tendsto fun s hs => ?_
  have hpos : ∀ Z : Ω → ℝ, Integrable Z μ → StronglyMeasurable[m₀] Z → (∀ ω, 0 ≤ Z ω) →
      Tendsto (fun n => ∫ ω, Z ω * f (X (s n) ω) ∂μ) atTop
        (𝓝 (∫ ω, Z ω * ∫ x, f x ∂(κ ω) ∂μ)) := fun Z hZ hZm hZ0 =>
    tendsto_of_charFun_nonneg hm (fun n => hX (s n)) hZ (hZm.measurable.mono hm le_rfl) hZ0
      (fun u => (h u Z hZ hZm).comp hs) f
  have hp := hpos (fun ω => max (Y ω) 0) hY.pos_part
    (hYm.measurable.max measurable_const).stronglyMeasurable fun _ => le_max_right _ _
  have hn := hpos (fun ω => max (-Y ω) 0) hY.neg_part
    (hYm.measurable.neg.max measurable_const).stronglyMeasurable fun _ => le_max_right _ _
  have hfX : ∀ n, AEStronglyMeasurable (fun ω => f (X (s n) ω)) μ := fun n =>
    (f.continuous.measurable.comp_aemeasurable (hX (s n))).aestronglyMeasurable
  have hfb : ∀ n, ∀ᵐ ω ∂μ, ‖f (X (s n) ω)‖ ≤ ‖f‖ := fun n =>
    ae_of_all _ fun ω => f.norm_coe_le_norm _
  have e : ∀ x y : ℝ, max x 0 * y - max (-x) 0 * y = x * y := fun x y => by
    rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self]
  have h3 := hp.sub hn
  rw [← integral_sub (integrable_mul_bcf hm f hY.pos_part)
    (integrable_mul_bcf hm f hY.neg_part)] at h3
  simp_rw [← integral_sub (hY.pos_part.mul_bdd (hfX _) (hfb _))
    (hY.neg_part.mul_bdd (hfX _) (hfb _)), e] at h3
  exact h3

omit [FiniteDimensional ℝ E] [IsFiniteMeasure μ] in
/-- Stable convergence implies convergence of the tested characteristic functions. -/
theorem StableTendsto.tendsto_charFun (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) (h : StableTendsto μ X l κ) (u : E) {Y : Ω → ℝ}
    (hY : Integrable Y μ) (hYm : StronglyMeasurable[m₀] Y) :
    Tendsto (fun n => ∫ ω, (Y ω : ℂ) * cexp (⟪X n ω, u⟫ * I) ∂μ) l
      (𝓝 (∫ ω, (Y ω : ℂ) * charFun (κ ω) u ∂μ)) := by
  let c : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.cos ⟪x, u⟫) (by fun_prop) 1 fun x => Real.abs_cos_le_one _
  let s : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => Real.sin ⟪x, u⟫) (by fun_prop) 1 fun x => Real.abs_sin_le_one _
  have hexp : ∀ x : E, cexp (⟪x, u⟫ * I) = (c x : ℂ) + (s x : ℂ) * I := fun x => by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]; rfl
  have hbm : ∀ (f : E →ᵇ ℝ) n, Integrable (fun ω => Y ω * f (X n ω)) μ := fun f n =>
    hY.mul_bdd (c := ‖f‖) (f.continuous.measurable.comp_aemeasurable (hX n)).aestronglyMeasurable
      (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have hfi : ∀ (f : E →ᵇ ℝ) ω, Integrable (fun x => f x) (κ ω) := fun f ω =>
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x => f.norm_coe_le_norm x)
  have e1 : ∀ n, ∫ ω, (Y ω : ℂ) * cexp (⟪X n ω, u⟫ * I) ∂μ =
      ((∫ ω, Y ω * c (X n ω) ∂μ : ℝ) : ℂ) + ((∫ ω, Y ω * s (X n ω) ∂μ : ℝ) : ℂ) * I := fun n => by
    have h1 : Integrable (fun ω => ((Y ω * c (X n ω) : ℝ) : ℂ)) μ := (hbm c n).ofReal
    have h2 : Integrable (fun ω => ((Y ω * s (X n ω) : ℝ) : ℂ) * I) μ :=
      (hbm s n).ofReal.mul_const I
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hexp, ofReal_mul]
    ring
  have e2 : ∫ ω, (Y ω : ℂ) * charFun (κ ω) u ∂μ =
      ((∫ ω, Y ω * ∫ x, c x ∂(κ ω) ∂μ : ℝ) : ℂ) +
        ((∫ ω, Y ω * ∫ x, s x ∂(κ ω) ∂μ : ℝ) : ℂ) * I := by
    have h1 : Integrable (fun ω => ((Y ω * ∫ x, c x ∂(κ ω) : ℝ) : ℂ)) μ :=
      (integrable_mul_bcf hm c hY).ofReal
    have h2 : Integrable (fun ω => ((Y ω * ∫ x, s x ∂(κ ω) : ℝ) : ℂ) * I) μ :=
      (integrable_mul_bcf hm s hY).ofReal.mul_const I
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
      ← integral_add h1 h2]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have : charFun (κ ω) u = ((∫ x, c x ∂(κ ω) : ℝ) : ℂ) + ((∫ x, s x ∂(κ ω) : ℝ) : ℂ) * I := by
      have h3 : Integrable (fun x => ((c x : ℝ) : ℂ)) (κ ω) := (hfi c ω).ofReal
      have h4 : Integrable (fun x => ((s x : ℝ) : ℂ) * I) (κ ω) := (hfi s ω).ofReal.mul_const I
      rw [charFun_apply, ← integral_complex_ofReal, ← integral_complex_ofReal,
        ← integral_mul_const, ← integral_add h3 h4]
      exact integral_congr_ae (ae_of_all _ fun x => hexp x)
    simp only [this, ofReal_mul]
    ring
  simp_rw [e1]
  rw [e2]
  exact ((continuous_ofReal.tendsto _).comp (h c Y hY hYm)).add
    (((continuous_ofReal.tendsto _).comp (h s Y hY hYm)).mul_const I)

/-- **Lévy's continuity theorem for stable convergence** in a finite-dimensional inner product
space. -/
theorem stableTendsto_iff_charFun [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) :
    StableTendsto μ X l κ ↔
      ∀ (u : E) (Y : Ω → ℝ), Integrable Y μ → StronglyMeasurable[m₀] Y →
        Tendsto (fun n => ∫ ω, (Y ω : ℂ) * cexp (⟪X n ω, u⟫ * I) ∂μ) l
          (𝓝 (∫ ω, (Y ω : ℂ) * charFun (κ ω) u ∂μ)) :=
  ⟨fun h u _ hY hYm => h.tendsto_charFun hm hX u hY hYm, stableTendsto_of_charFun hm hX⟩

/-- `x ↦ exp (i x)` is Lipschitz on the real line. -/
theorem norm_cexp_sub_cexp_le (x y : ℝ) : ‖cexp (x * I) - cexp (y * I)‖ ≤ |x - y| := by
  have h : cexp (x * I) - cexp (y * I) = cexp (y * I) * (cexp (I * (x - y : ℝ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Two sequences whose difference tends to zero in measure have the same stable limits. -/
theorem StableTendsto.congr_of_tendstoInMeasure_sub [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    {X' : ι → Ω → E} (hX : ∀ n, AEMeasurable (X n) μ) (hX' : ∀ n, AEMeasurable (X' n) μ)
    (h : StableTendsto μ X l κ) (hsub : TendstoInMeasure μ (fun n ω => X' n ω - X n ω) l 0) :
    StableTendsto μ X' l κ := by
  refine stableTendsto_of_charFun hm hX' fun u Y hY hYm => ?_
  have h1 := h.tendsto_charFun hm hX u hY hYm
  have hme : ∀ {Z : ι → Ω → E}, (∀ n, AEMeasurable (Z n) μ) → ∀ n,
      AEStronglyMeasurable (fun ω => cexp (⟪Z n ω, u⟫ * I)) μ := fun hZ n =>
    (show Measurable fun x : E => cexp (⟪x, u⟫ * I) by fun_prop).comp_aemeasurable (hZ n)
      |>.aestronglyMeasurable
  set D : ι → Ω → ℂ := fun n ω => cexp (⟪X' n ω, u⟫ * I) - cexp (⟪X n ω, u⟫ * I) with hD
  have hD0 : TendstoInMeasure μ D l 0 := by
    refine tendstoInMeasure_zero_of_le (g := fun n ω => ‖u‖ * ‖X' n ω - X n ω‖) ?_
      (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    · have := hsub.norm_sub.const_mul ‖u‖
      simp only [Pi.zero_apply, sub_zero, mul_zero] at this
      exact this
    · refine (norm_cexp_sub_cexp_le _ _).trans ?_
      rw [← inner_sub_left, mul_comm]
      exact abs_real_inner_le_norm _ _
  have h2 := tendsto_integral_norm_mul_norm_of_tendstoInMeasure (Y := fun ω => (Y ω : ℂ)) hY.ofReal
    (Eventually.of_forall fun n => (hme hX' n).sub (hme hX n)) (C := 2)
    (Eventually.of_forall fun n => ae_of_all _ fun ω => (norm_sub_le _ _).trans (by
      rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; norm_num)) hD0
  have h3 : Tendsto (fun n => ∫ ω, (Y ω : ℂ) * D n ω ∂μ) l (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h2
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp_rw [norm_mul]
    rfl
  have h4 := h1.add h3
  rw [add_zero] at h4
  refine h4.congr fun n => ?_
  have hb : ∀ {Z : ι → Ω → E}, (∀ n, AEMeasurable (Z n) μ) → ∀ n,
      Integrable (fun ω => (Y ω : ℂ) * cexp (⟪Z n ω, u⟫ * I)) μ := fun hZ n =>
    hY.ofReal.mul_bdd (hme hZ n) (c := 1) (ae_of_all _ fun ω => by rw [norm_exp_ofReal_mul_I])
  have e : (fun ω => (Y ω : ℂ) * D n ω) = fun ω =>
      (Y ω : ℂ) * cexp (⟪X' n ω, u⟫ * I) - (Y ω : ℂ) * cexp (⟪X n ω, u⟫ * I) := by
    funext ω; rw [hD]; ring
  rw [e, integral_sub (hb hX' n) (hb hX n)]
  ring

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [mF : MeasurableSpace F] [BorelSpace F]

/-- The kernel `ω ↦ κ(ω) × δ_{V(ω)}`, for an `m₀`-measurable `V`. -/
noncomputable def prodDiracKernel {E F : Type*} {mE : MeasurableSpace E} {mF : MeasurableSpace F}
    (κ : Kernel[m₀, mE] Ω E) {V : Ω → F} (hV : Measurable[m₀] V) : Kernel[m₀] Ω (E × F) :=
  κ ×ₖ @Kernel.deterministic Ω F m₀ mF V hV

/-- **Joint stable convergence** (the stable form of Slutsky's theorem): if `X n → κ` stably
relative to `m₀`, and `V n → V` in measure with `V` measurable for `m₀`, then `(X n, V n)` converges
stably to `κ(ω) × δ_{V(ω)}`. Convergence in distribution allows only a constant `V`. -/
theorem StableTendsto.prodMk [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    (hX : ∀ n, AEMeasurable (X n) μ) (h : StableTendsto μ X l κ) {V : Ω → F}
    (hV : Measurable[m₀] V) {V' : ι → Ω → F} (hV' : ∀ n, AEMeasurable (V' n) μ)
    (hVV : TendstoInMeasure μ V' l V) :
    StableTendsto μ (fun n ω => (X n ω, V' n ω)) l (prodDiracKernel κ hV) := by
  have hVm : Measurable V := hV.mono hm le_rfl
  let T : E × F → WithLp 2 (E × F) := WithLp.toLp 2
  have hT : Continuous T := WithLp.prod_continuous_toLp 2 E F
  have hMk : IsMarkovKernel (prodDiracKernel κ hV) := by unfold prodDiracKernel; infer_instance
  have hMk' : IsMarkovKernel ((prodDiracKernel κ hV).map T) :=
    Kernel.IsMarkovKernel.map _ hT.measurable
  have h1 : StableTendsto μ (fun n ω => T (X n ω, V ω)) l ((prodDiracKernel κ hV).map T) := by
    refine stableTendsto_of_charFun hm
      (fun n => hT.measurable.comp_aemeasurable ((hX n).prodMk hVm.aemeasurable))
      fun w Y hY hYm => ?_
    set u := w.fst
    set v := w.snd
    -- split the complex test variable into its real and imaginary parts
    have hc : StronglyMeasurable[m₀] fun ω => Y ω * Real.cos ⟪V ω, v⟫ :=
      hYm.mul (Real.measurable_cos.comp
        ((show Measurable fun x : F => ⟪x, v⟫ by fun_prop).comp hV)).stronglyMeasurable
    have hs : StronglyMeasurable[m₀] fun ω => Y ω * Real.sin ⟪V ω, v⟫ :=
      hYm.mul (Real.measurable_sin.comp
        ((show Measurable fun x : F => ⟪x, v⟫ by fun_prop).comp hV)).stronglyMeasurable
    have hci : Integrable (fun ω => Y ω * Real.cos ⟪V ω, v⟫) μ :=
      hY.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun ω => Real.abs_cos_le_one _)
    have hsi : Integrable (fun ω => Y ω * Real.sin ⟪V ω, v⟫) μ :=
      hY.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun ω => Real.abs_sin_le_one _)
    have h2 := (h.tendsto_charFun hm hX u hci hc).add
      ((h.tendsto_charFun hm hX u hsi hs).mul_const I)
    have hsplit : ∀ ω, (Y ω : ℂ) * cexp (⟪V ω, v⟫ * I) =
        ((Y ω * Real.cos ⟪V ω, v⟫ : ℝ) : ℂ) + ((Y ω * Real.sin ⟪V ω, v⟫ : ℝ) : ℂ) * I :=
      fun ω => by rw [exp_mul_I]; push_cast; ring
    have hcf : ∀ ω, charFun (((prodDiracKernel κ hV).map T) ω) w =
        charFun (κ ω) u * cexp (⟪V ω, v⟫ * I) := fun ω => by
      rw [Kernel.map_apply _ hT.measurable, prodDiracKernel, Kernel.prod_apply,
        Kernel.deterministic_apply]
      have := charFun_prod (μ := κ ω) (ν := Measure.dirac (V ω)) (t := w)
      rw [charFun_dirac] at this
      exact this
    have hin : ∀ n ω, ⟪T (X n ω, V ω), w⟫ = ⟪X n ω, u⟫ + ⟪V ω, v⟫ := fun n ω =>
      WithLp.prod_inner_apply _ _
    have hcfm : StronglyMeasurable fun ω => charFun (κ ω) u := by
      have : StronglyMeasurable fun ω => ∫ x, cexp (⟪x, u⟫ * I) ∂(liftKernel hm κ ω) :=
        StronglyMeasurable.integral_kernel (by fun_prop)
      simp_rw [charFun_apply]
      exact this
    have hcfb : ∀ᵐ ω ∂μ, ‖charFun (κ ω) u‖ ≤ 1 := ae_of_all _ fun ω => norm_charFun_le_one u
    have hem : ∀ n, AEStronglyMeasurable (fun ω => cexp (⟪X n ω, u⟫ * I)) μ := fun n =>
      (show Measurable fun x : E => cexp (⟪x, u⟫ * I) by fun_prop).comp_aemeasurable (hX n)
        |>.aestronglyMeasurable
    have heb : ∀ n, ∀ᵐ ω ∂μ, ‖cexp (⟪X n ω, u⟫ * I)‖ ≤ 1 := fun n =>
      ae_of_all _ fun ω => by rw [norm_exp_ofReal_mul_I]
    have key : ∀ g : Ω → ℂ, AEStronglyMeasurable g μ → (∀ᵐ ω ∂μ, ‖g ω‖ ≤ 1) →
        ∫ ω, ((Y ω * Real.cos ⟪V ω, v⟫ : ℝ) : ℂ) * g ω ∂μ +
          (∫ ω, ((Y ω * Real.sin ⟪V ω, v⟫ : ℝ) : ℂ) * g ω ∂μ) * I =
        ∫ ω, (Y ω : ℂ) * (g ω * cexp (⟪V ω, v⟫ * I)) ∂μ := fun g hg hg1 => by
      have h1 : Integrable (fun ω => ((Y ω * Real.cos ⟪V ω, v⟫ : ℝ) : ℂ) * g ω) μ :=
        hci.ofReal.mul_bdd hg hg1
      have h2 : Integrable (fun ω => ((Y ω * Real.sin ⟪V ω, v⟫ : ℝ) : ℂ) * g ω * I) μ :=
        (hsi.ofReal.mul_bdd hg hg1).mul_const I
      rw [← integral_mul_const, ← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have := hsplit ω
      simp only
      rw [mul_comm (g ω), ← mul_assoc, this]
      ring
    rw [key _ hcfm.aestronglyMeasurable hcfb] at h2
    simp_rw [hcf]
    refine h2.congr fun n => ?_
    rw [key _ (hem n) (heb n)]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [hin]
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have h3 : StableTendsto μ (fun n ω => T (X n ω, V' n ω)) l ((prodDiracKernel κ hV).map T) := by
    refine h1.congr_of_tendstoInMeasure_sub hm
      (fun n => hT.measurable.comp_aemeasurable ((hX n).prodMk hVm.aemeasurable))
      (fun n => hT.measurable.comp_aemeasurable ((hX n).prodMk (hV' n))) ?_
    refine tendstoInMeasure_zero_of_le hVV.norm_sub
      (Eventually.of_forall fun n => ae_of_all _ fun ω => le_of_eq ?_)
    have : T (X n ω, V' n ω) - T (X n ω, V ω) = WithLp.toLp 2 ((0 : E), V' n ω - V ω) := by
      simp only [T, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    change ‖T (X n ω, V' n ω) - T (X n ω, V ω)‖ = _
    rw [this, WithLp.prod_norm_eq_of_L2]
    simp
  have h4 := h3.continuous_comp (WithLp.prod_continuous_ofLp 2 E F)
  have e : ((prodDiracKernel κ hV).map T).map WithLp.ofLp = prodDiracKernel κ hV := by
    rw [← Kernel.map_comp_right _ hT.measurable (WithLp.prod_continuous_ofLp 2 E F).measurable]
    exact Kernel.map_id _
  rw [e] at h4
  exact h4

end Levy

/-! ### Gaussian kernels -/

section Gaussian

/-- The kernel `ω ↦ N(b(ω), q(ω))` on `ℝ`, with random mean and variance. -/
noncomputable def gaussianKernel {b q : Ω → ℝ} (hb : Measurable[m₀] b) (hq : Measurable[m₀] q) :
    Kernel[m₀] Ω ℝ :=
  @Kernel.mk Ω ℝ m₀ _ (fun ω => gaussianReal (b ω) (q ω).toNNReal)
    (measurable_gaussianReal.comp (hb.prodMk hq.real_toNNReal))

instance {b q : Ω → ℝ} (hb : Measurable[m₀] b) (hq : Measurable[m₀] q) :
    IsMarkovKernel (gaussianKernel hb hq) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (gaussianReal (b ω) (q ω).toNNReal))⟩

theorem gaussianKernel_apply {b q : Ω → ℝ} (hb : Measurable[m₀] b) (hq : Measurable[m₀] q)
    (ω : Ω) : gaussianKernel hb hq ω = gaussianReal (b ω) (q ω).toNNReal := rfl

variable {d : Type*} [Fintype d] [DecidableEq d]

private theorem measurable_multivariateGaussian_comp {α : Type*} [MeasurableSpace α]
    {b : α → EuclideanSpace ℝ d} {S : α → Matrix d d ℝ} (hb : Measurable b) (hS : Measurable S) :
    Measurable fun a => multivariateGaussian (b a) (S a) := by
  fun_prop

/-- The kernel `ω ↦ N(b(ω), S(ω))` on `EuclideanSpace ℝ d`, with random mean and covariance. -/
noncomputable def multivariateGaussianKernel {b : Ω → EuclideanSpace ℝ d} {S : Ω → Matrix d d ℝ}
    (hb : Measurable[m₀] b) (hS : Measurable[m₀] S) : Kernel[m₀] Ω (EuclideanSpace ℝ d) :=
  @Kernel.mk Ω (EuclideanSpace ℝ d) m₀ _ (fun ω => multivariateGaussian (b ω) (S ω))
    (@measurable_multivariateGaussian_comp d _ _ Ω m₀ b S hb hS)

instance {b : Ω → EuclideanSpace ℝ d} {S : Ω → Matrix d d ℝ}
    (hb : Measurable[m₀] b) (hS : Measurable[m₀] S) :
    IsMarkovKernel (multivariateGaussianKernel hb hS) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (multivariateGaussian (b ω) (S ω)))⟩

theorem multivariateGaussianKernel_apply {b : Ω → EuclideanSpace ℝ d} {S : Ω → Matrix d d ℝ}
    (hb : Measurable[m₀] b) (hS : Measurable[m₀] S) (ω : Ω) :
    multivariateGaussianKernel hb hS ω = multivariateGaussian (b ω) (S ω) := rfl

end Gaussian

end MartingaleLimit
