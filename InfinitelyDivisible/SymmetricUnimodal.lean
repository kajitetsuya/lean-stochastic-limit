/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.NormalizedSums
import InfinitelyDivisible.SelfDecomposableTriplet
import InfinitelyDivisible.UnimodalReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Symmetric unimodal laws on the line

Sums of independent unimodal variables need not be unimodal, contrary to what the first edition of
Gnedenko and Kolmogorov states (§32, Theorem 3; see the appendix by Chung in the translation). For
symmetric laws they are:

* `IsUnimodal.conv_of_symm`: sums of independent symmetric unimodal variables are unimodal (Wintner);
* `HasLevyTriplet.isUnimodal_of_symm`: a symmetric infinitely divisible law whose Lévy measure is
  unimodal, `c ν (c⁻¹ B) ≤ ν B` for `0 < c < 1`, is unimodal;
* `IsSelfDecomposable.isUnimodal_of_symm`, `IsStable.isUnimodal_of_symm`: symmetric self-decomposable
  laws, and so symmetric stable laws, are unimodal.

Unimodality of all self-decomposable laws (Yamazato, 1978) is not proved here.

The proofs represent the characteristic functions of symmetric unimodal laws as mixtures of the
functions `sin (z t) / (z t)`, and products of two such functions are again such mixtures
(`integral_sinc_sqrt`).
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

/-! ### Mixtures of `sinc` -/

/-- Mixtures of the characteristic functions of uniform laws on symmetric intervals. -/
def IsSincMixture (f : ℝ → ℝ) : Prop :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ∀ t, f t = ∫ z, Real.sinc (z * t) ∂ρ

theorem integrable_sinc (ρ : Measure ℝ) [IsFiniteMeasure ρ] (t : ℝ) :
    Integrable (fun z => Real.sinc (z * t)) ρ :=
  Integrable.of_bound (Real.continuous_sinc.comp (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun z => Real.abs_sinc_le_one _)

theorem integral_cos_mul (a : ℝ) : ∫ u in (0 : ℝ)..1, Real.cos (u * a) = Real.sinc a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [intervalIntegral.integral_comp_mul_right _ ha, Real.sinc_of_ne_zero ha]
    simp [div_eq_inv_mul]

/-- The symmetrized characteristic function of a unimodal law is a mixture of `sinc`. -/
theorem integral_cos_scaleMixture (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (t : ℝ) :
    ∫ x, Real.cos (x * t) ∂(scaleMixture 1 ρ) = ∫ z, Real.sinc (z * t) ∂ρ := by
  have hi : Integrable (fun p : ℝ × ℝ => Real.cos (p.1 ^ (1 / (1 : ℝ)) • p.2 * t))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod ρ) :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun p => Real.abs_cos_le_one _)
  rw [scaleMixture, integral_map (measurable_scale 1).aemeasurable (by fun_prop),
    integral_prod_symm _ hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← integral_cos_mul, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [div_one, Real.rpow_one, smul_eq_mul, mul_assoc]

theorem IsAlphaUnimodal.isSincMixture {μ : Measure ℝ} (h : IsAlphaUnimodal 1 μ) :
    IsSincMixture fun t => ∫ x, Real.cos (x * t) ∂μ := by
  obtain ⟨ρ, hρ, rfl⟩ := h.exists_scaleMixture one_pos
  exact ⟨ρ, hρ, integral_cos_scaleMixture ρ⟩

theorem charFun_add_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    charFun μ t + charFun μ (-t) = 2 * ((∫ x, Real.cos (x * t) ∂μ : ℝ) : ℂ) := by
  have hi : ∀ s : ℝ, Integrable (fun x : ℝ => exp (s * x * I)) μ := fun s =>
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, charFun_apply_real, ← integral_add (hi _) (by simpa using hi (-t)),
    ← integral_complex_ofReal, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Complex.ofReal_cos, Complex.ofReal_mul]
  rw [Complex.two_cos]
  congr 2 <;> push_cast <;> ring

/-- Every mixture of `sinc` is the characteristic function of a unimodal law. -/
theorem IsSincMixture.exists_law {f : ℝ → ℝ} (h : IsSincMixture f) :
    ∃ μ : Measure ℝ, IsAlphaUnimodal 1 μ ∧ ∀ t, charFun μ t = f t := by
  obtain ⟨ρ, hρ, hf⟩ := h
  have hneg : IsProbabilityMeasure (affineLaw ρ (-1) 0) := inferInstance
  set σ : Measure ℝ := ENNReal.ofReal (1 / 2) • ρ + ENNReal.ofReal (1 / 2) • affineLaw ρ (-1) 0
  have hσ : IsProbabilityMeasure σ := ⟨by
    simp only [σ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩
  have hcf : ∀ t, charFun σ t = (∫ x, Real.cos (x * t) ∂ρ : ℝ) := fun t => by
    rw [charFun_add_smul (by norm_num) (by norm_num), charFun_affineLaw]
    have h1 := charFun_add_neg ρ t
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, neg_smul,
      one_smul]
    rw [← mul_add, h1]; push_cast; ring
  refine ⟨scaleMixture 1 σ, isAlphaUnimodal_scaleMixture one_pos σ, fun t => ?_⟩
  rw [charFun_scaleMixture, hf]
  simp only [hcf]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  have hi : Integrable (fun p : ℝ × ℝ => Real.cos (p.2 * (p.1 * t)))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod ρ) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun p => Real.abs_cos_le_one _)
  simp only [div_one, Real.rpow_one, smul_eq_mul]
  rw [intervalIntegral.integral_of_le zero_le_one, integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← integral_cos_mul, intervalIntegral.integral_of_le zero_le_one]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only; congr 1; ring

theorem isSincMixture_one : IsSincMixture fun _ => 1 :=
  ⟨Measure.dirac 0, inferInstance, fun t => by simp⟩

/-- The product of two `sinc` functions is a mixture of `sinc` functions: the length of
`z e₁ + w V`, with `V` uniform on the sphere in dimension three, has the mixing law. -/
theorem integral_sinc_sqrt (z w t : ℝ) :
    ∫ v in (-1 : ℝ)..1, Real.sinc (√(z ^ 2 + w ^ 2 + 2 * z * w * v) * t) =
      2 * (Real.sinc (z * t) * Real.sinc (w * t)) := by
  have hsq : ∀ s : ℝ, Real.sinc (√(s ^ 2) * t) = Real.sinc (s * t) := fun s => by
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice s with h | h <;> rw [h]
    rw [neg_mul, Real.sinc_neg]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hsq]; norm_num
  rcases eq_or_ne w 0 with rfl | hw
  · simp [hsq]; norm_num
  rcases eq_or_ne t 0 with rfl | ht
  · simp; norm_num
  set D : ℝ → ℝ := fun v => z ^ 2 + w ^ 2 + 2 * z * w * v
  have hD : ∀ v ∈ Ioo (-1 : ℝ) 1, 0 < D v := fun v hv => by
    have h1 : 0 < (1 - v) * (1 + v) := mul_pos (by linarith [hv.2]) (by linarith [hv.1])
    have h2 : D v = (z + w * v) ^ 2 + w ^ 2 * ((1 - v) * (1 + v)) := by simp only [D]; ring
    have h3 : 0 < w ^ 2 := by positivity
    rw [h2]; positivity
  have hk : -(z * w * t ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hcont : Continuous fun v => Real.sinc (√(D v) * t) :=
    Real.continuous_sinc.comp (by fun_prop)
  have hderiv : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun v => Real.cos (√(D v) * t))
      (-(z * w * t ^ 2) * Real.sinc (√(D v) * t)) v := fun v hv => by
    have hs : 0 < √(D v) := Real.sqrt_pos.2 (hD v hv)
    have h1 : HasDerivAt D (2 * z * w) v := by
      have h0 := ((hasDerivAt_id v).const_mul (2 * z * w)).const_add (z ^ 2 + w ^ 2)
      rw [mul_one] at h0
      exact h0
    have h2 := ((h1.sqrt (hD v hv).ne').mul_const t).cos
    convert! h2 using 1
    rw [Real.sinc_of_ne_zero (mul_ne_zero hs.ne' ht)]
    field_simp
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (-1 : ℝ) ≤ 1)
    (Continuous.continuousOn (by fun_prop)) hderiv ((hcont.const_mul _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hint
  have h1 : D 1 = (z + w) ^ 2 := by simp only [D]; ring
  have h2 : D (-1) = (z - w) ^ 2 := by simp only [D]; ring
  have hcos : ∀ s : ℝ, Real.cos (√(s ^ 2) * t) = Real.cos (s * t) := fun s => by
    rw [Real.sqrt_sq_eq_abs]
    rcases abs_choice s with h | h <;> rw [h]
    rw [neg_mul, Real.cos_neg]
  rw [h1, h2, hcos, hcos, add_mul, sub_mul, Real.cos_add, Real.cos_sub] at hint
  refine mul_left_cancel₀ hk (hint.trans ?_)
  rw [Real.sinc_of_ne_zero (mul_ne_zero hz ht), Real.sinc_of_ne_zero (mul_ne_zero hw ht)]
  field_simp
  ring

theorem IsSincMixture.mul {f g : ℝ → ℝ} (hf : IsSincMixture f) (hg : IsSincMixture g) :
    IsSincMixture fun t => f t * g t := by
  obtain ⟨ρ, hρ, hf⟩ := hf
  obtain ⟨σ, hσ, hg⟩ := hg
  let η : Measure ℝ := ENNReal.ofReal (1 / 2) • volume.restrict (Ioc (-1 : ℝ) 1)
  have hη : IsProbabilityMeasure η := ⟨by
    simp only [η, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, smul_eq_mul]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num⟩
  let S : (ℝ × ℝ) × ℝ → ℝ := fun p => √(p.1.1 ^ 2 + p.1.2 ^ 2 + 2 * p.1.1 * p.1.2 * p.2)
  have hS : Continuous S := by fun_prop
  refine ⟨((ρ.prod σ).prod η).map S,
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance, fun t => ?_⟩
  have hc : Continuous fun s => Real.sinc (s * t) := Real.continuous_sinc.comp (by fun_prop)
  have hi : Integrable (fun p => Real.sinc (S p * t)) ((ρ.prod σ).prod η) :=
    Integrable.of_bound (hc.comp hS).aestronglyMeasurable 1
      (ae_of_all _ fun p => Real.abs_sinc_le_one _)
  change f t * g t = _
  rw [integral_map hS.aemeasurable hc.aestronglyMeasurable, integral_prod _ hi, hf, hg, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [S, η]
  rw [integral_smul_measure, ← intervalIntegral.integral_of_le (by norm_num), integral_sinc_sqrt,
    ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
  ring

theorem IsSincMixture.pow {f : ℝ → ℝ} (hf : IsSincMixture f) (n : ℕ) :
    IsSincMixture fun t => f t ^ n := by
  induction n with
  | zero => simpa using isSincMixture_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- Mixing with the unit mass at the origin. -/
theorem IsSincMixture.one_add_mul {f : ℝ → ℝ} (hf : IsSincMixture f) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : IsSincMixture fun t => 1 + p * (f t - 1) := by
  obtain ⟨ρ, hρ, hf⟩ := hf
  refine ⟨ENNReal.ofReal (1 - p) • Measure.dirac 0 + ENNReal.ofReal p • ρ, ⟨?_⟩, fun t => ?_⟩
  · simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hp0]; simp
  · rw [integral_add_measure ((integrable_sinc _ t).smul_measure ENNReal.ofReal_ne_top)
      ((integrable_sinc _ t).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hp0, ← hf]
    simp; ring

/-- Limits of mixtures of `sinc` that are characteristic functions belong to unimodal laws. -/
theorem isAlphaUnimodal_of_tendsto_sincMixture {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℕ → ℝ → ℝ} (hf : ∀ n, IsSincMixture (f n))
    (h : ∀ t, Tendsto (fun n => (f n t : ℂ)) atTop (𝓝 (charFun μ t))) : IsAlphaUnimodal 1 μ := by
  choose P hP hPf using fun n => (hf n).exists_law
  exact IsAlphaUnimodal.of_tendsto_charFun one_pos hP fun t =>
    (h t).congr fun n => (hPf n t).symm

/-- Compound Poisson laws with symmetric unimodal jumps are unimodal. -/
theorem IsSincMixture.exp {f : ℝ → ℝ} (hf : IsSincMixture f) {a : ℝ} (ha : 0 ≤ a) :
    IsSincMixture fun t => Real.exp (a * (f t - 1)) := by
  obtain ⟨ρ, hρ, hρf⟩ := hf.exists_law
  have := hρ.isProbabilityMeasure
  obtain ⟨μ, hμ⟩ := exists_charFun_compoundPoisson (a.toNNReal • ρ)
  have hμ' : ∀ t, charFun (μ : Measure ℝ) t = Real.exp (a * (f t - 1)) := fun t => by
    rw [hμ, integral_smul_nnreal_measure, integral_sub (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])) (integrable_const _),
      ← charFun_apply, NNReal.smul_def, Complex.real_smul, hρf, Real.coe_toNNReal _ ha]
    push_cast; simp
  obtain ⟨N, hN⟩ := exists_nat_gt a
  have hlim : ∀ t, Tendsto (fun n : ℕ => (1 + a / n * (f t - 1)) ^ n) atTop
      (𝓝 (Real.exp (a * (f t - 1)))) := fun t => by
    refine Real.tendsto_one_add_pow_exp_of_tendsto (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
  have h1 : IsAlphaUnimodal 1 (μ : Measure ℝ) := by
    refine isAlphaUnimodal_of_tendsto_sincMixture
      (f := fun n t => (1 + a / ((n + N + 1 : ℕ) : ℝ) * (f t - 1)) ^ (n + N + 1)) (fun n => ?_)
      fun t => ?_
    · refine (hf.one_add_mul (by positivity) ?_).pow _
      rw [div_le_one (by positivity)]
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [hμ']
      exact (Complex.continuous_ofReal.tendsto _).comp
        ((hlim t).comp (tendsto_add_atTop_nat (N + 1)))
  convert! h1.isSincMixture using 2 with t
  have h2 := charFun_add_neg (μ : Measure ℝ) t
  have hsymm : f (-t) = f t := by
    obtain ⟨σ, hσ, hσf⟩ := hf
    simp only [hσf, mul_neg, Real.sinc_neg]
  rw [hμ', hμ', hsymm, ← two_mul] at h2
  exact_mod_cast mul_left_cancel₀ two_ne_zero h2

/-! ### Sums of symmetric unimodal variables -/

theorem IsUnimodal.exists_sincMixture {μ : Measure ℝ} (h : IsUnimodal μ 0)
    (hs : ∀ t, charFun μ (-t) = charFun μ t) :
    ∃ f, IsSincMixture f ∧ ∀ t, charFun μ t = (f t : ℂ) := by
  have := h.isProbabilityMeasure
  refine ⟨_, (isUnimodal_zero_iff.1 h).isSincMixture, fun t => ?_⟩
  have h2 := charFun_add_neg μ t
  rw [hs, ← two_mul] at h2
  exact mul_left_cancel₀ two_ne_zero h2

theorem charFun_neg_of_map_neg {μ : Measure ℝ} (h : μ.map (fun x => -x) = μ) (t : ℝ) :
    charFun μ (-t) = charFun μ t := by
  conv_rhs => rw [← h]
  have := charFun_map_smul (μ := μ) (-1 : ℝ) t
  simpa using this.symm

/-- **Wintner's theorem**: sums of independent symmetric unimodal variables are unimodal. -/
theorem IsUnimodal.conv_of_symm {μ μ' : Measure ℝ} (h : IsUnimodal μ 0) (h' : IsUnimodal μ' 0)
    (hs : μ.map (fun x => -x) = μ) (hs' : μ'.map (fun x => -x) = μ') :
    IsUnimodal (μ.conv μ') 0 := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  obtain ⟨f, hf, h1⟩ := h.exists_sincMixture (charFun_neg_of_map_neg hs)
  obtain ⟨g, hg, h2⟩ := h'.exists_sincMixture (charFun_neg_of_map_neg hs')
  obtain ⟨P, hP, h3⟩ := (hf.mul hg).exists_law
  have := hP.isProbabilityMeasure
  have : μ.conv μ' = P := Measure.ext_of_charFun (funext fun t => by
    rw [charFun_conv, h1, h2, h3]; push_cast; rfl)
  rw [this]
  exact isUnimodal_zero_iff.2 hP

/-! ### Symmetric infinitely divisible laws -/

/-- Contractions of a measure with a density. -/
theorem smul_map_withDensity {g : ℝ → ℝ≥0∞} (hg : Measurable g) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c • (volume.withDensity g).map (c • ·) =
      volume.withDensity fun x => g (x / c) := by
  ext B hB
  have hm : Measurable fun x : ℝ => c * x := by fun_prop
  have h1 := Real.smul_map_volume_mul_left hc.ne'
  rw [abs_of_pos hc] at h1
  rw [smul_apply, Measure.map_apply (measurable_const_smul c) hB,
    withDensity_apply _ (measurable_const_smul c hB), withDensity_apply _ hB]
  conv_rhs => rw [← h1]
  rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map hB (by fun_prop) hm]
  simp only [mul_div_cancel_left₀ _ hc.ne']
  rfl

/-- Measures that decrease under contractions in the sense of unimodality have densities, apart from
an atom at the origin. -/
theorem absolutelyContinuous_of_smul_map_le {ν : Measure ℝ} [SFinite ν] (h0 : ν {0} = 0)
    (h : ∀ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal c • ν.map (c • ·) ≤ ν) : ν ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 * p.2 ∈ N} :=
    (show Measurable fun p : ℝ × ℝ => p.1 * p.2 by fun_prop) hN
  have h1 : ((volume.restrict (Ioo (1 : ℝ) 2)).prod ν) {p : ℝ × ℝ | p.1 * p.2 ∈ N} = 0 := by
    rw [Measure.prod_apply_symm hm, lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)]
    have h2 : ∀ᵐ y ∂ν, y ≠ 0 := by rw [ae_iff]; simpa using h0
    filter_upwards [h2] with y hy
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
    change volume ((fun x => x * y) ⁻¹' N) ≤ 0
    rw [Real.volume_preimage_mul_right hy, hN0, mul_zero]
  rw [Measure.prod_apply hm, lintegral_eq_zero_iff (measurable_measure_prodMk_left hm),
    EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h1
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ioo (1 : ℝ) 2, ν (Prod.mk s ⁻¹' {p : ℝ × ℝ | p.1 * p.2 ∈ N}) = 0 := by
    by_contra! hcon
    have h2 : volume (Ioo (1 : ℝ) 2) = 0 := measure_mono_null (fun s hs => by
      simp only [mem_ofPred_eq, Classical.not_imp]
      exact ⟨hs, hcon s hs⟩) (ae_iff.1 h1)
    norm_num [Real.volume_Ioo] at h2
  have hs0 : 0 < s := by linarith [hs.1]
  have hc : s⁻¹ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, inv_lt_one_of_one_lt₀ hs.1⟩
  have hM : MeasurableSet ((fun y : ℝ => s * y) ⁻¹' N) :=
    (show Measurable fun y : ℝ => s * y by fun_prop) hN
  have h3 := h _ hc ((fun y : ℝ => s * y) ⁻¹' N)
  rw [smul_apply, Measure.map_apply (measurable_const_smul _) hM] at h3
  have h4 : (fun x : ℝ => s⁻¹ • x) ⁻¹' ((fun y : ℝ => s * y) ⁻¹' N) = N := by
    ext x
    simp only [mem_preimage, smul_eq_mul, mul_inv_cancel_left₀ hs0.ne']
  have h5 : ν ((fun y : ℝ => s * y) ⁻¹' N) = 0 := hs'
  rw [h4, h5, smul_eq_mul, nonpos_iff_eq_zero, mul_eq_zero] at h3
  refine h3.resolve_left ?_
  simpa using hs0

/-- Laws whose densities decrease away from the origin are unimodal. -/
theorem isAlphaUnimodal_withDensity {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    [IsProbabilityMeasure (volume.withDensity g)]
    (h : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ᵐ x, g (x / c) ≤ g x) : IsAlphaUnimodal 1 (volume.withDensity g) :=
  ⟨inferInstance, fun c hc => by
    rw [Real.rpow_one, smul_map_withDensity hg hc.1]
    exact withDensity_mono (h c hc)⟩

theorem isSincMixture_gaussian {v : ℝ} (hv : 0 ≤ v) :
    IsSincMixture fun t => Real.exp (-(v * t ^ 2 / 2)) := by
  rcases hv.eq_or_lt with rfl | hv
  · simpa using isSincMixture_one
  have hv' : v.toNNReal ≠ 0 := by simpa using hv
  have h1 : IsAlphaUnimodal 1 (gaussianReal 0 v.toNNReal) := by
    have h2 := gaussianReal_of_var_ne_zero 0 hv'
    have h3 : IsProbabilityMeasure (volume.withDensity (gaussianPDF 0 v.toNNReal)) :=
      h2 ▸ inferInstance
    rw [h2]
    refine isAlphaUnimodal_withDensity (measurable_gaussianPDF _ _) fun c hc => ae_of_all _ fun x => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [gaussianPDFReal, sub_zero]
    have h4 : x ^ 2 ≤ (x / c) ^ 2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hc.1 2)]
      exact mul_le_of_le_one_right (sq_nonneg x) (pow_le_one₀ hc.1.le hc.2.le)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    exact div_le_div_of_nonneg_right (neg_le_neg h4) (by positivity)
  convert! h1.isSincMixture using 2 with t
  have h2 := charFun_add_neg (gaussianReal 0 v.toNNReal) t
  rw [charFun_gaussianReal, charFun_gaussianReal] at h2
  have h3 : ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) =
      exp (t * (0 : ℝ) * I - ((v.toNNReal : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
    rw [Real.coe_toNNReal _ hv.le]; push_cast; congr 1; ring
  have h4 : ((Real.exp (-(v * t ^ 2 / 2)) : ℝ) : ℂ) =
      exp (((-t : ℝ) : ℂ) * (0 : ℝ) * I - ((v.toNNReal : ℝ≥0) : ℝ) * ((-t : ℝ) : ℂ) ^ 2 / 2) := by
    rw [Real.coe_toNNReal _ hv.le]; push_cast; congr 1; ring
  rw [← h3, ← h4, ← two_mul] at h2
  exact_mod_cast mul_left_cancel₀ two_ne_zero h2

theorem inner_real_eq_mul (x t : ℝ) : ⟪x, t⟫ = x * t := by simp [mul_comm]

theorem smul_measure_mono {Ω : Type*} [MeasurableSpace Ω] {κ κ' : Measure Ω} (a : ℝ≥0∞)
    (h : κ ≤ κ') : a • κ ≤ a • κ' := fun s => by
  simp only [smul_apply, smul_eq_mul]
  gcongr

/-- Finite measures with a density that decreases away from the origin give compound Poisson laws
whose symmetrized characteristic functions are mixtures of `sinc`. -/
theorem isSincMixture_jumps {g : ℝ → ℝ≥0∞} (hg : Measurable g) [IsFiniteMeasure (volume.withDensity g)]
    (hgc : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ᵐ x, g (x / c) ≤ g x) :
    IsSincMixture fun t => Real.exp (-∫ x, (1 - Real.cos (x * t)) ∂(volume.withDensity g)) := by
  have hle : ∀ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal c • (volume.withDensity g).map (c • ·) ≤
      volume.withDensity g := fun c hc => by
    rw [smul_map_withDensity hg hc.1]
    exact withDensity_mono (hgc c hc)
  generalize volume.withDensity g = κ at *
  rcases eq_or_ne κ 0 with h0 | h0
  · simpa [h0] using isSincMixture_one
  have : NeZero κ := ⟨h0⟩
  have h1 : IsAlphaUnimodal 1 ((κ univ)⁻¹ • κ) := by
    refine ⟨inferInstance, fun c hc => ?_⟩
    rw [Real.rpow_one, Measure.map_smul _ (measurable_const_smul c).aemeasurable, smul_comm]
    exact smul_measure_mono _ (hle c hc)
  have h2 := h1.isSincMixture.exp (a := κ.real univ) measureReal_nonneg
  convert! h2 using 3 with t
  have hi : Integrable (fun x => Real.cos (x * t)) κ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => Real.abs_cos_le_one _)
  have hne : κ.real univ ≠ 0 := by simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using h0
  rw [integral_sub (integrable_const _) hi, integral_smul_measure, ENNReal.toReal_inv,
    integral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_sub]
  change -(κ.real univ - _) = κ.real univ * ((κ.real univ)⁻¹ * _) - _
  rw [mul_inv_cancel_left₀ hne]; ring

/-- Truncating the density gives a monotone approximation of integrals. -/
theorem tendsto_integral_min_density {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hgtop : ∀ᵐ x, g x < ∞)
    {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f (volume.withDensity g)) :
    Tendsto (fun n : ℕ => ∫ x, f x ∂(volume.withDensity fun x => min (g x) n)) atTop
      (𝓝 (∫ x, f x ∂(volume.withDensity g))) := by
  have hG : ∀ n : ℕ, Measurable fun x => min (g x) n := fun n => hg.min measurable_const
  have hGtop : ∀ n : ℕ, ∀ᵐ x, min (g x) n < ∞ := fun n =>
    hgtop.mono fun x hx => (min_le_left _ _).trans_lt hx
  have hi' : Integrable (fun x => (g x).toReal • f x) :=
    (integrable_withDensity_iff_integrable_smul' hg hgtop).1 hi
  rw [integral_withDensity_eq_integral_toReal_smul hg hgtop]
  simp only [integral_withDensity_eq_integral_toReal_smul (hG _) (hGtop _)]
  refine tendsto_integral_of_dominated_convergence _ (fun n => ?_) hi'.norm (fun n => ?_) ?_
  · exact ((hG n).ennreal_toReal.smul hf.measurable).aestronglyMeasurable
  · filter_upwards [hgtop] with x hx
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hx.ne (min_le_left _ _)) (norm_nonneg _)
  · filter_upwards [hgtop] with x hx
    refine Tendsto.smul_const (tendsto_const_nhds.congr' ?_) _
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hx.ne
    filter_upwards [eventually_ge_atTop N] with n hn
    have : g x ≤ n := hN.le.trans (by exact_mod_cast hn)
    rw [min_eq_left this]

theorem isFiniteMeasure_min_density {g : ℝ → ℝ≥0∞} (hν : LevyIntegrable (volume.withDensity g))
    (n : ℕ) : IsFiniteMeasure (volume.withDensity fun x => min (g x) n) := ⟨by
  have h1 : (univ : Set ℝ) ⊆ Icc (-1) 1 ∪ {x | 1 < ‖x‖} := fun x _ => by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · exact Or.inl (abs_le.1 hx)
    · exact Or.inr hx
  refine (measure_mono h1).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩))
  · rw [withDensity_apply _ measurableSet_Icc]
    refine (lintegral_mono (g := fun _ => (n : ℝ≥0∞)) fun x => min_le_right _ _).trans_lt ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  · exact lt_of_le_of_lt (withDensity_mono (ae_of_all _ fun x => min_le_left _ _) _)
      (hν.measure_norm_gt_lt_top one_pos)⟩

/-- The characteristic function of a symmetric infinitely divisible law. -/
theorem HasLevyTriplet.charFun_of_symm {μ : Measure ℝ} {b : ℝ} {C : ℝ →L[ℝ] ℝ →L[ℝ] ℝ}
    {ν : Measure ℝ} (h : HasLevyTriplet μ b C ν) (hs : μ.map (fun x => -x) = μ) (t : ℝ) :
    charFun μ t =
      ((Real.exp (-(C 1 1 * t ^ 2 / 2)) * Real.exp (-∫ x, (1 - Real.cos (x * t)) ∂ν) : ℝ) : ℂ) := by
  have hreal : levyExponent b C ν t = ((levyExponent b C ν t).re : ℂ) := by
    have h1 : ∀ t, exp (levyExponent b C ν t) =
        exp ((starRingEnd ℂ) (levyExponent b C ν t)) := fun t => by
      rw [Complex.exp_conj, ← h.charFun_eq, ← charFun_neg, charFun_neg_of_map_neg hs]
    have h2 := eqOn_of_exp_eq (x₀ := (0 : ℝ)) isPreconnected_univ
      (continuous_levyExponent h.levyIntegrable).continuousOn
      (Complex.continuous_conj.comp (continuous_levyExponent h.levyIntegrable)).continuousOn
      (mem_univ 0) (by simp) (fun x _ => h1 x) (mem_univ t)
    exact (Complex.conj_eq_iff_real.1 h2.symm).elim fun r hr => by rw [hr, Complex.ofReal_re]
  have hC : C t t = C 1 1 * t ^ 2 := by
    have h1 : C t t = C (t • (1 : ℝ)) (t • (1 : ℝ)) := by simp
    rw [h1, map_smul, map_smul, smul_apply]; simp; ring
  rw [h.charFun_eq, hreal, levyExponent_re h.levyIntegrable, hC, ← Real.exp_add, Complex.ofReal_exp,
    neg_add]
  simp only [inner_real_eq_mul]

/-- **Symmetric infinitely divisible laws with a unimodal Lévy measure are unimodal.** -/
theorem HasLevyTriplet.isUnimodal_of_symm {μ : Measure ℝ} {b : ℝ} {C : ℝ →L[ℝ] ℝ →L[ℝ] ℝ}
    {ν : Measure ℝ} (h : HasLevyTriplet μ b C ν) (hs : μ.map (fun x => -x) = μ)
    (hν : ∀ c ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal c • ν.map (c • ·) ≤ ν) : IsUnimodal μ 0 := by
  have := h.isProbabilityMeasure
  have := h.toIsLevyPair.sigmaFinite
  rw [isUnimodal_zero_iff]
  have hcf := h.charFun_of_symm hs
  have hi : ∀ t, Integrable (fun x => 1 - Real.cos (x * t)) ν := fun t => by
    have := h.levyIntegrable.one_sub_cos t
    simpa only [inner_real_eq_mul] using this
  have hνi := h.levyIntegrable
  -- the density of the Lévy measure
  have hac := absolutelyContinuous_of_smul_map_le h.singleton_zero hν
  have hgtop : ∀ᵐ x, ν.rnDeriv volume x < ∞ := Measure.rnDeriv_lt_top _ _
  have hg : Measurable (ν.rnDeriv volume) := Measure.measurable_rnDeriv _ _
  have hgν : volume.withDensity (ν.rnDeriv volume) = ν := Measure.withDensity_rnDeriv_eq _ _ hac
  generalize ν.rnDeriv volume = g at hgtop hg hgν
  subst hgν
  have hgc : ∀ c ∈ Ioo (0 : ℝ) 1, ∀ᵐ x, g (x / c) ≤ g x := fun c hc => by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun B hB _ => ?_
    have h1 := hν c hc B
    rw [smul_map_withDensity hg hc.1, withDensity_apply _ hB, withDensity_apply _ hB] at h1
    exact h1
  have hmix : ∀ n : ℕ, IsSincMixture fun t =>
      Real.exp (-∫ x, (1 - Real.cos (x * t)) ∂(volume.withDensity fun x => min (g x) n)) := fun n => by
    have := isFiniteMeasure_min_density hνi n
    exact isSincMixture_jumps (hg.min measurable_const) fun c hc =>
      (hgc c hc).mono fun x hx => min_le_min_right _ hx
  refine isAlphaUnimodal_of_tendsto_sincMixture
    (fun n => (isSincMixture_gaussian (h.nonneg 1)).mul (hmix n)) fun t => ?_
  rw [hcf]
  refine (Complex.continuous_ofReal.tendsto _).comp ?_
  exact tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
    (tendsto_integral_min_density hg hgtop (by fun_prop) (hi t)).neg)

/-- **Symmetric self-decomposable laws are unimodal.** -/
theorem IsSelfDecomposable.isUnimodal_of_symm {μ : Measure ℝ} (h : IsSelfDecomposable μ)
    (hs : μ.map (fun x => -x) = μ) : IsUnimodal μ 0 := by
  obtain ⟨b, C, ν, hν⟩ := isInfinitelyDivisible_iff.1 h.isInfinitelyDivisible
  refine hν.isUnimodal_of_symm hs fun c hc => le_trans ?_ (hν.isSelfDecomposable_iff.1 h c hc)
  intro s
  rw [smul_apply, smul_eq_mul]
  exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hc.2.le)

/-- **Symmetric stable laws are unimodal.** -/
theorem IsStable.isUnimodal_of_symm {μ : Measure ℝ} (h : IsStable μ)
    (hs : μ.map (fun x => -x) = μ) : IsUnimodal μ 0 :=
  h.isSelfDecomposable.isUnimodal_of_symm hs

end InfinitelyDivisible
