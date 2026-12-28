/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Spectral

/-!
# The stable central limit theorem with explicit centering

Let `n P(r n • X ∈ ·) → stableLevyMeasure α σ` away from the origin.

* `attractedTo_of_lt_one`: for `0 < α < 1` no centering is needed.
* `attractedTo_of_one_lt`: for `1 < α < 2` the sums can be centered at their means.
* `attractedTo_of_clippedMean`: for every `α ∈ (0, 2)`, including `α = 1`, the sums can be centered at
  the truncated means.

In the first two cases the limit has the characteristic function
`exp(∫ stableSymbol α ⟪u, t⟫ σ(du))`, so it is strictly stable.

* `tendstoInDistribution_iff_attractedTo`: the translation to independent and identically distributed
  random vectors.
* `stable_clt_of_lt_one`, `stable_clt_of_one_lt`, `stable_clt_of_clippedMean`: the resulting limit
  theorems for random vectors with
  regularly varying law, with norming constants `a n` such that `n P(‖X‖ > a n) → 1`.
-/

open Complex (I)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {α : ℝ} {σ : Measure E} [IsFiniteMeasure σ]

/-! ### Integrability under the limit measure -/

omit [FiniteDimensional ℝ E] in
theorem integrable_stableLevyMeasure_of_radial (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) {F : ℝ → ℝ} (hF : Continuous F)
    (hi : Integrable F (stableRadialMeasure α)) :
    Integrable (fun x : E => F ‖x‖) (stableLevyMeasure α σ) := by
  rw [stableLevyMeasure, integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
    measurable_polar.aemeasurable]
  have h1 : Integrable (fun p : E × ℝ => (1 : ℝ) * F p.2) (σ.prod (stableRadialMeasure α)) :=
    (integrable_const (1 : ℝ)).mul_prod hi
  refine h1.congr ?_
  filter_upwards [ae_prod_stableRadialMeasure (α := α) hσ] with p ⟨h1, h2⟩
  simp [norm_smul, h1, abs_of_pos h2]

theorem integrable_min_one_radial (hα : 0 < α) (h1 : α < 1) :
    Integrable (fun r : ℝ => min 1 |r|) (stableRadialMeasure α) := by
  refine integrable_stableRadialMeasure (K := 1) (p := 1) (q := 0) hα (by fun_prop) h1 hα
    (fun r hr hr1 => ?_) fun r hr => ?_
  · rw [abs_of_pos hr, min_eq_right hr1, Real.norm_of_nonneg hr.le, Real.rpow_one, one_mul]
  · rw [abs_of_nonneg (zero_le_one.trans hr), min_eq_left hr, norm_one, Real.rpow_zero, one_mul]

theorem integrable_sub_min_radial (hα : 1 < α) (h1 : α < 2) :
    Integrable (fun r : ℝ => |r| - min 1 |r|) (stableRadialMeasure α) := by
  refine integrable_stableRadialMeasure (K := 1) (p := 2) (q := 1) (by linarith) (by fun_prop) h1 hα
    (fun r hr hr1 => ?_) fun r hr => ?_
  · rw [abs_of_pos hr, min_eq_right hr1, sub_self, norm_zero]; positivity
  · rw [abs_of_nonneg (zero_le_one.trans hr), min_eq_left hr, Real.rpow_one, one_mul,
      Real.norm_of_nonneg (by linarith)]
    linarith

theorem integrable_radialClip_stableLevyMeasure (hα : 0 < α) (h1 : α < 1) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    Integrable (radialClip : E → E) (stableLevyMeasure α σ) := by
  refine (integrable_stableLevyMeasure_of_radial hσ (by fun_prop)
    (integrable_min_one_radial hα h1)).mono' continuous_radialClip.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [abs_norm]
  exact le_min (norm_radialClip_le_one x) (norm_radialClip_le x)

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem norm_sub_radialClip (x : E) : ‖x - radialClip x‖ = ‖x‖ - min 1 ‖x‖ := by
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [radialClip_of_norm_le hx, min_eq_right hx]; simp
  · have h0 : 0 < ‖x‖ := one_pos.trans_le hx
    have e : x - radialClip x = (1 - ‖x‖⁻¹) • x := by rw [radialClip_eq_dir hx, sub_smul, one_smul]
    have h2 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx
    rw [e, norm_smul, Real.norm_of_nonneg (by linarith), min_eq_left hx]
    field_simp

theorem integrable_sub_radialClip_stableLevyMeasure (hα : 1 < α) (h1 : α < 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) :
    Integrable (fun x : E => x - radialClip x) (stableLevyMeasure α σ) := by
  refine (integrable_stableLevyMeasure_of_radial hσ (by fun_prop)
    (integrable_sub_min_radial hα h1)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  simp only [abs_norm]
  exact (norm_sub_radialClip x).le

/-! ### The exponents without truncation -/

omit [BorelSpace E] in
theorem inner_integral_right {F : E → E} {ν : Measure E} (hF : Integrable F ν) (t : E) :
    ⟪∫ x, F x ∂ν, t⟫ = ∫ x, ⟪F x, t⟫ ∂ν := by
  rw [real_inner_comm, ← integral_inner hF]; simp only [real_inner_comm]

theorem levyExponent_add_radialClip (hα : 0 < α) (h1 : α < 1) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (t : E) :
    levyExponent (∫ x, radialClip x ∂(stableLevyMeasure α σ)) 0 (stableLevyMeasure α σ) t =
      stableExponent α σ 0 t := by
  have hα2 : α ∈ Ioo (0 : ℝ) 2 := ⟨hα, by linarith⟩
  have hi := integrable_radialClip_stableLevyMeasure hα h1 hσ
  have hk := (levyIntegrable_stableLevyMeasure hα2 hσ).levyKernel t
  have hi' : Integrable (fun x : E => (⟪radialClip x, t⟫ : ℂ) * I) (stableLevyMeasure α σ) :=
    (integrable_complexOfReal (hi.inner_const t)).mul_const I
  have e1 : (⟪∫ x, radialClip x ∂(stableLevyMeasure α σ), t⟫ : ℂ) * I + ∫ x, levyKernel t x ∂(stableLevyMeasure α σ) =
      ∫ x : E, (Complex.exp (⟪x, t⟫ * I) - 1) ∂(stableLevyMeasure α σ) := by
    rw [inner_integral_right hi, ← integral_complex_ofReal, ← integral_mul_const, ← integral_add hi' hk]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [levyKernel]; ring
  have hint : Integrable (fun x : E => Complex.exp (⟪x, t⟫ * I) - 1) (stableLevyMeasure α σ) :=
    (hi'.add hk).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply, levyKernel]; ring)
  simp only [levyExponent, stableExponent, zero_apply, Complex.ofReal_zero, zero_div, sub_zero,
    inner_zero_left, zero_mul, zero_add]
  rw [e1, integral_stableLevyMeasure hint]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h2 := integral_compensated_zero hα h1 (z := -((⟪u, t⟫ : ℂ) * I)) (by simp)
  simp only
  rw [stableSymbol, ite_eq_right h1.ne, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [real_inner_smul_left]
  push_cast; ring_nf

theorem levyExponent_sub_radialClip (hα : 1 < α) (h1 : α < 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (t : E) :
    levyExponent (-∫ x, (x - radialClip x) ∂(stableLevyMeasure α σ)) 0 (stableLevyMeasure α σ) t =
      stableExponent α σ 0 t := by
  have hα2 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, h1⟩
  have hi := integrable_sub_radialClip_stableLevyMeasure hα h1 hσ
  have hk := (levyIntegrable_stableLevyMeasure hα2 hσ).levyKernel t
  have hi' : Integrable (fun x : E => (⟪x - radialClip x, t⟫ : ℂ) * I) (stableLevyMeasure α σ) :=
    (integrable_complexOfReal (hi.inner_const t)).mul_const I
  have e1 : (⟪-∫ x, (x - radialClip x) ∂(stableLevyMeasure α σ), t⟫ : ℂ) * I +
      ∫ x, levyKernel t x ∂(stableLevyMeasure α σ) =
      ∫ x : E, (Complex.exp (⟪x, t⟫ * I) - 1 - ⟪x, t⟫ * I) ∂(stableLevyMeasure α σ) := by
    rw [inner_neg_left, inner_integral_right hi, Complex.ofReal_neg, neg_mul,
      ← integral_complex_ofReal, ← integral_mul_const, neg_add_eq_sub, ← integral_sub hk hi']
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [levyKernel, inner_sub_left]; push_cast; ring
  have hint : Integrable (fun x : E => Complex.exp (⟪x, t⟫ * I) - 1 - ⟪x, t⟫ * I)
      (stableLevyMeasure α σ) :=
    (hk.sub hi').congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, levyKernel, inner_sub_left]; push_cast; ring)
  simp only [levyExponent, stableExponent, zero_apply, Complex.ofReal_zero, zero_div, sub_zero,
    inner_zero_left, zero_mul, zero_add]
  rw [e1, integral_stableLevyMeasure hint]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have h2 := integral_compensated_id hα h1 (z := -((⟪u, t⟫ : ℂ) * I)) (by simp)
  simp only
  rw [stableSymbol, ite_eq_right hα.ne', ← h2]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp only [real_inner_smul_left]
  push_cast; ring_nf

/-! ### Convergence of the centering -/

variable {P : Measure E} [IsProbabilityMeasure P] {r : ℕ → ℝ}

omit [IsFiniteMeasure σ] in
theorem stableLevyMeasure_ne_zero (hα : 0 < α) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hσ0 : σ ≠ 0) :
    stableLevyMeasure α σ ≠ 0 := fun h => hσ0 (by
  rw [← spectralMeasure_stableLevyMeasure hα hσ, h]; simp [spectralMeasure])

omit [FiniteDimensional ℝ E] in
theorem integral_iid (P : Measure E) (r : ℝ) (n : ℕ) {f : E → ℝ}
    (hf : Continuous f) : ∫ x, f x ∂((n : ℝ≥0) • P.map (r • ·)) = n * ∫ x, f (r • x) ∂P := by
  rw [integral_smul_nnreal_measure, integral_map (measurable_smul_const r).aemeasurable
    hf.aestronglyMeasurable, NNReal.smul_def, smul_eq_mul]; rfl

/-- For `α < 1` the sum of the truncated means converges. -/
theorem tendsto_radialClip_of_lt_one (hα : 0 < α) (h1 : α < 1) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hσ0 : σ ≠ 0)
    (hr : ∀ n, 0 < r n)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop (stableLevyMeasure α σ)) (t : E) :
    Tendsto (fun n : ℕ => ∫ x, ⟪radialClip x, t⟫ ∂((n : ℝ≥0) • P.map (r n • ·))) atTop
      (𝓝 (∫ x, ⟪radialClip x, t⟫ ∂(stableLevyMeasure α σ))) := by
  have hα2 : α ∈ Ioo (0 : ℝ) 2 := ⟨hα, by linarith⟩
  set ν := stableLevyMeasure α σ
  have hν := levyIntegrable_stableLevyMeasure hα2 hσ
  have hmin : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Integrable (fun x : E => min ‖x‖ δ) ν := fun δ hδ hδ1 => by
    refine (integrable_stableLevyMeasure_of_radial hσ (by fun_prop)
      (integrable_min_one_radial hα h1)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg x) hδ.le), abs_norm, min_comm]
    exact min_le_min_right _ hδ1
  -- small jumps of the limit
  have hνs : Tendsto (fun n : ℕ => ∫ x, min ‖x‖ (1 / ((n : ℝ) + 1)) ∂ν) atTop (𝓝 0) := by
    have h01 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun (n : ℕ) (x : E) => min ‖x‖ (1 / ((n : ℝ) + 1))) (f := fun _ => 0)
      (fun x => min ‖x‖ 1) (fun n => (hmin _ (by positivity) (h01 n)).aestronglyMeasurable)
      (hmin 1 one_pos le_rfl) (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (le_min (norm_nonneg x) (by positivity))]
        exact min_le_min_left _ (h01 n))
      (Eventually.of_forall fun x => by
        have h2 : Tendsto (fun n : ℕ => min ‖x‖ (1 / ((n : ℝ) + 1))) atTop (𝓝 (min ‖x‖ 0)) :=
          tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [min_eq_right (norm_nonneg x)] at h2)
    simpa using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  set q := ε / (4 * (‖t‖ + 1)) with hq
  have hq0 : 0 < q := by positivity
  obtain ⟨δ₀, hδ₀, hb⟩ := exists_clippedMoment_iid_le hα hr hν (stableLevyMeasure_singleton_zero hσ)
    (stableLevyMeasure_ne_zero hα hσ hσ0) (isHomogeneous_stableLevyMeasure hα σ) h (p := 1)
    (by exact_mod_cast h1) q hq0
  obtain ⟨N, hN1, hN2⟩ := ((hνs.eventually (ge_mem_nhds hq0)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds hδ₀))).exists
  set δ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    simp only [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) N]
  let g : E → ℝ := fun x => ⟪radialClip x, t⟫ * ramp (δ / 2) δ x
  have hcont : Continuous fun x : E => ⟪radialClip x, t⟫ := by fun_prop
  have hgc : Continuous g := hcont.mul (continuous_ramp _ _)
  have hbd : ∀ x : E, |⟪radialClip x, t⟫| ≤ ‖radialClip x‖ * ‖t‖ := fun x => by
    simpa using norm_inner_le_norm (𝕜 := ℝ) (radialClip x) t
  have hbd1 : ∀ x : E, |⟪radialClip x, t⟫| ≤ ‖t‖ := fun x =>
    (hbd x).trans (mul_le_of_le_one_left (norm_nonneg t) (norm_radialClip_le_one x))
  have hgb : ∀ x, |g x| ≤ ‖t‖ := fun x => by
    rw [abs_mul, abs_of_nonneg (ramp_nonneg _ _ x)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ramp_le_one _ _ x)).trans (hbd1 x)
  have hg0 : ∀ x, ‖x‖ ≤ δ / 2 → g x = 0 := fun x hx => by
    simp only [g]; rw [ramp_eq_zero (by linarith) hx, mul_zero]
  have hdiff : ∀ x, ‖⟪radialClip x, t⟫ - g x‖ ≤ ‖t‖ * min ‖x‖ δ := by
    intro x
    rcases le_total δ ‖x‖ with hx | hx
    · simp only [g]
      rw [ramp_eq_one (by linarith) hx, mul_one, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg t) (le_min (norm_nonneg x) hδ.le)
    · have e : ⟪radialClip x, t⟫ - g x = ⟪radialClip x, t⟫ * (1 - ramp (δ / 2) δ x) := by
        simp only [g]; ring
      have hr1 := ramp_le_one (δ / 2) δ x
      have hr0 := ramp_nonneg (δ / 2) δ x
      rw [e, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 hr1), Real.norm_eq_abs, min_eq_left hx]
      calc _ ≤ |⟪radialClip x, t⟫| * 1 := by gcongr; linarith
        _ ≤ ‖x‖ * ‖t‖ := by
          rw [mul_one]
          exact (hbd x).trans (by gcongr; exact norm_radialClip_le x)
        _ = _ := mul_comm _ _
  have hd1 : ∀ κ : Measure E, Integrable (fun x : E => ⟪radialClip x, t⟫) κ → Integrable g κ →
      Integrable (fun x : E => min ‖x‖ δ) κ → ∫ x, min ‖x‖ δ ∂κ ≤ q →
      |∫ x, ⟪radialClip x, t⟫ ∂κ - ∫ x, g x ∂κ| ≤ ε / 4 := by
    intro κ i1 i2 i3 hle
    rw [← integral_sub i1 i2]
    calc _ ≤ ∫ x, ‖t‖ * min ‖x‖ δ ∂κ :=
          norm_integral_le_of_norm_le (i3.const_mul _) (Eventually.of_forall hdiff)
      _ = ‖t‖ * ∫ x, min ‖x‖ δ ∂κ := integral_const_mul _ _
      _ ≤ ‖t‖ * q := by gcongr
      _ ≤ ε / 4 := by
          rw [hq, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg t]
  have hbig := hd1 ν ((integrable_radialClip_stableLevyMeasure hα h1 hσ).inner_const t)
    (integrable_of_vanishing hν.finiteTails hgc.aestronglyMeasurable (by positivity) hgb hg0)
    (hmin δ hδ hδ1) hN1
  have hg := h g hgc ⟨_, hgb⟩ ⟨δ / 2, by positivity, fun x hx => hg0 x hx.le⟩
  filter_upwards [hb δ hδ hN2, Metric.tendsto_nhds.1 hg (ε / 4) (by positivity)] with n hn1 hn2
  have i3 : Integrable (fun x : E => min ‖x‖ δ) ((n : ℝ≥0) • P.map (r n • ·)) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) δ
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (le_min (norm_nonneg x) hδ.le)]; exact min_le_right _ _
  have hsmn := hd1 ((n : ℝ≥0) • P.map (r n • ·))
    (Integrable.of_bound hcont.aestronglyMeasurable _ (Eventually.of_forall hbd1))
    (Integrable.of_bound hgc.aestronglyMeasurable _ (Eventually.of_forall hgb)) i3 (by
      rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
      simpa [clippedMoment] using hn1)
  rw [Real.dist_eq] at hn2 ⊢
  rw [abs_le] at hbig hsmn
  rw [abs_lt] at hn2 ⊢
  constructor <;> linarith [hbig.1, hbig.2, hsmn.1, hsmn.2, hn2.1, hn2.2]

/-- For `α > 1` the difference of the means and the truncated means converges. -/
theorem tendsto_sub_radialClip_of_one_lt (hα : 1 < α) (h1 : α < 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1)
    (hσ0 : σ ≠ 0) (hr : ∀ n, 0 < r n)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop (stableLevyMeasure α σ)) (t : E) :
    Integrable (fun x : E => x) P ∧
    Tendsto (fun n : ℕ => ∫ x, ⟪x - radialClip x, t⟫ ∂((n : ℝ≥0) • P.map (r n • ·))) atTop
      (𝓝 (∫ x, ⟪x - radialClip x, t⟫ ∂(stableLevyMeasure α σ))) := by
  have hα0 : 0 < α := by linarith
  have hα2 : α ∈ Ioo (0 : ℝ) 2 := ⟨hα0, h1⟩
  set ν := stableLevyMeasure α σ
  have hν := levyIntegrable_stableLevyMeasure hα2 hσ
  have hz := stableLevyMeasure_singleton_zero (α := α) hσ
  have hne := stableLevyMeasure_ne_zero hα0 hσ hσ0
  have hhom := isHomogeneous_stableLevyMeasure hα0 σ
  have hrv := isRegularlyVarying_of_tendstoAwayFromZero hα0 hr hν hz hne hhom h
  have hr0 := tendsto_scale_of_tendstoAwayFromZero hα0 hr hν hz hne hhom h
  have hPi := integrable_of_isRegularlyVarying hrv hα
  refine ⟨hPi, ?_⟩
  obtain ⟨K, x₀, hx₀, hK, hb⟩ := exists_bound_tail_moment hrv hα
  set N := normTailMass ν 1
  have hN : 0 < N := hhom.normTailMass_one_pos hν.finiteTails hz hne
  have hcont : Continuous fun x : E => ⟪x - radialClip x, t⟫ := by fun_prop
  have hiν : Integrable (fun x : E => ⟪x - radialClip x, t⟫) ν :=
    (integrable_sub_radialClip_stableLevyMeasure hα h1 hσ).inner_const t
  have hin : ∀ n : ℕ, Integrable (fun x : E => ⟪x - radialClip x, t⟫) ((n : ℝ≥0) • P.map (r n • ·)) := by
    intro n
    refine Integrable.smul_measure_nnreal ?_
    rw [integrable_map_measure hcont.aestronglyMeasurable (measurable_smul_const _).aemeasurable]
    refine (((hPi.smul (r n)).sub (integrable_of_continuous_bounded P (c := 1)
      (f := fun x : E => radialClip (r n • x)) (by fun_prop) fun x => norm_radialClip_le_one _)).inner_const t).congr
      (Eventually.of_forall fun x => rfl)
  have hbd : ∀ x : E, |⟪x - radialClip x, t⟫| ≤ (‖x‖ - min 1 ‖x‖) * ‖t‖ := fun x => by
    rw [← norm_sub_radialClip]; simpa using norm_inner_le_norm (𝕜 := ℝ) (x - radialClip x) t
  -- large jumps
  have hνR : Tendsto (fun R : ℕ => ∫ x, ⟪x - radialClip x, t⟫ * ramp R (R + 1) x ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun (R : ℕ) (x : E) => ⟪x - radialClip x, t⟫ * ramp R (R + 1) x) (f := fun _ => 0)
      (fun x => |⟪x - radialClip x, t⟫|)
      (fun R => (hcont.mul (continuous_ramp _ _)).aestronglyMeasurable) hiν.abs
      (fun R => Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (ramp_nonneg _ _ x)]
        exact mul_le_of_le_one_right (norm_nonneg _) (ramp_le_one _ _ x))
      (Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with R hR
        rw [ramp_eq_zero (by linarith) hR, mul_zero])
    simpa using this
  have hpw : Tendsto (fun R : ℕ => ‖t‖ * K * N * (R : ℝ) ^ (-(α - 1))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (show 0 < α - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop).const_mul (‖t‖ * K * N)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, ⟨hR1, hR2⟩, hR0⟩ := (((Metric.tendsto_nhds.1 hνR (ε / 4) (by positivity)).and
    (hpw.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).and (eventually_ge_atTop 1)).exists
  have hR0' : (1 : ℝ) ≤ R := by exact_mod_cast hR0
  have hRpos : (0 : ℝ) < R := by linarith
  let g : E → ℝ := fun x => ⟪x - radialClip x, t⟫ * (1 - ramp R (R + 1) x)
  have hgc : Continuous g := hcont.mul (continuous_const.sub (continuous_ramp _ _))
  have hgb : ∀ x, |g x| ≤ (R + 1) * ‖t‖ := fun x => by
    simp only [g]
    have hr1 := ramp_le_one (R : ℝ) (R + 1) x
    have hr0 := ramp_nonneg (R : ℝ) (R + 1) x
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hr1)]
    rcases le_total ‖x‖ (R + 1) with hx | hx
    · calc _ ≤ |⟪x - radialClip x, t⟫| * 1 := by gcongr; linarith
        _ ≤ (‖x‖ - min 1 ‖x‖) * ‖t‖ := by rw [mul_one]; exact hbd x
        _ ≤ _ := by
          gcongr
          linarith [le_min zero_le_one (norm_nonneg x)]
    · rw [ramp_eq_one (by linarith) hx, sub_self, mul_zero]; positivity
  have hg0 : ∀ x, ‖x‖ < 1 → g x = 0 := fun x hx => by
    simp only [g]; rw [radialClip_of_norm_le hx.le, sub_self, inner_zero_left, zero_mul]
  have hg := h g hgc ⟨_, hgb⟩ ⟨1, one_pos, hg0⟩
  have hsplit : ∀ κ : Measure E, Integrable (fun x : E => ⟪x - radialClip x, t⟫) κ →
      ∫ x, ⟪x - radialClip x, t⟫ ∂κ = ∫ x, g x ∂κ + ∫ x, ⟪x - radialClip x, t⟫ * ramp R (R + 1) x ∂κ := by
    intro κ hκ
    have i2 : Integrable (fun x : E => ⟪x - radialClip x, t⟫ * ramp R (R + 1) x) κ :=
      hκ.mono (hcont.mul (continuous_ramp _ _)).aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (ramp_nonneg _ _ x)]
        exact mul_le_of_le_one_right (norm_nonneg _) (ramp_le_one _ _ x))
    have i1 : Integrable g κ := (hκ.sub i2).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, g]; ring)
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [g]; ring
  have hlim := (tendsto_mul_normTailMass hr hν hhom h hRpos).const_mul (‖t‖ * K * R)
  have e1 : ‖t‖ * K * R * ((R : ℝ) ^ (-α) * N) = ‖t‖ * K * N * (R : ℝ) ^ (-(α - 1)) := by
    rw [show -(α - 1) = 1 + -α by ring, Real.rpow_add hRpos, Real.rpow_one]; ring
  have h3 : Tendsto (fun n => (r n)⁻¹ * R) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hr0, Eventually.of_forall hr⟩)).atTop_mul_const hRpos
  filter_upwards [Metric.tendsto_nhds.1 hg (ε / 4) (by positivity),
    hlim.eventually_lt_const (show _ < ε / 4 by rw [e1]; exact hR2), h3.eventually_ge_atTop x₀]
    with n hn1 hn2 hn3
  have hrn := hr n
  have hlarge : |∫ x, ⟪x - radialClip x, t⟫ * ramp R (R + 1) x ∂((n : ℝ≥0) • P.map (r n • ·))| ≤ ε / 4 := by
    rw [integral_iid P (r n) n (f := fun x => ⟪x - radialClip x, t⟫ * ramp R (R + 1) x)
      (hcont.mul (continuous_ramp _ _)), abs_mul,
      abs_of_nonneg (Nat.cast_nonneg n)]
    obtain ⟨hI, hle⟩ := hb _ hn3
    have hpt : ∀ x : E, ‖⟪r n • x - radialClip (r n • x), t⟫ * ramp R (R + 1) (r n • x)‖ ≤
        indicator {x : E | (r n)⁻¹ * R < ‖x‖} (fun x => ‖t‖ * r n * ‖x‖) x := by
      intro x
      by_cases hx : (r n)⁻¹ * R < ‖x‖
      · rw [indicator_of_mem (by exact hx), norm_mul, Real.norm_of_nonneg (ramp_nonneg _ _ _)]
        refine (mul_le_of_le_one_right (norm_nonneg _) (ramp_le_one _ _ _)).trans ?_
        refine (hbd _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg hrn.le]
        have : 0 ≤ min 1 (r n * ‖x‖) := le_min zero_le_one (by positivity)
        calc _ ≤ (r n * ‖x‖) * ‖t‖ := by gcongr; linarith
          _ = _ := by ring
      · rw [indicator_of_notMem (by exact hx), ramp_eq_zero (by linarith) (by
          rw [norm_smul, Real.norm_of_nonneg hrn.le]
          have := not_lt.1 hx
          rwa [← div_eq_inv_mul, le_div_iff₀ hrn, mul_comm] at this), mul_zero, norm_zero]
    have hint : ‖∫ x, ⟪r n • x - radialClip (r n • x), t⟫ * ramp R (R + 1) (r n • x) ∂P‖ ≤
        ‖t‖ * r n * (K * ((r n)⁻¹ * R * normTailMass P ((r n)⁻¹ * R))) := by
      refine (norm_integral_le_of_norm_le ((integrable_indicator_iff (measurableSet_norm_gt _)).2
        (hI.const_mul (‖t‖ * r n))) (Eventually.of_forall hpt)).trans ?_
      rw [integral_indicator (measurableSet_norm_gt _), integral_const_mul]
      gcongr
    rw [Real.norm_eq_abs] at hint
    calc _ ≤ n * (‖t‖ * r n * (K * ((r n)⁻¹ * R * normTailMass P ((r n)⁻¹ * R)))) := by gcongr
      _ = ‖t‖ * K * R * (n * normTailMass P ((r n)⁻¹ * R)) := by field_simp
      _ ≤ ε / 4 := hn2.le
  rw [hsplit _ (hin n), hsplit ν hiν]
  rw [Real.dist_eq, abs_lt] at hn1 hR1 ⊢
  rw [abs_le] at hlarge
  constructor <;> linarith [hn1.1, hn1.2, hR1.1, hR1.2, hlarge.1, hlarge.2]

/-! ### Limit theorems with explicit centering -/

variable {Q : Measure E}

/-- Changing the centering. -/
theorem AttractedTo.change_centering {c c' : ℕ → E} {Q Q' : Measure E} (h : AttractedTo P Q r c)
    {d : E} (hc : ∀ t, Tendsto (fun n => ⟪c' n - c n, t⟫) atTop (𝓝 ⟪d, t⟫))
    (hQ' : ∀ t, charFun Q' t = Complex.exp (⟪d, t⟫ * I) * charFun Q t) :
    AttractedTo P Q' r c' := by
  intro t
  have h1 : Tendsto (fun n => Complex.exp ((⟪c' n - c n, t⟫ : ℂ) * I)) atTop
      (𝓝 (Complex.exp ((⟪d, t⟫ : ℂ) * I))) :=
    (Continuous.tendsto (f := fun s : ℝ => Complex.exp ((s : ℂ) * I)) (by fun_prop) _).comp (hc t)
  rw [hQ']
  refine (h1.mul (h t)).congr fun n => ?_
  rw [charFun_affineLaw_convPow, charFun_affineLaw_convPow, ← mul_assoc, ← Complex.exp_add,
    inner_sub_left]
  push_cast; ring_nf

omit [IsFiniteMeasure σ] in
/-- **Stable limit theorem with truncated means**, for every `α ∈ (0, 2)`. -/
theorem attractedTo_of_clippedMean (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hσ0 : σ ≠ 0)
    (hr : ∀ n, 0 < r n)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop (stableLevyMeasure α σ))
    (hQ : HasLevyTriplet Q 0 0 (stableLevyMeasure α σ)) :
    AttractedTo P Q r fun n => -((n : ℝ) • clippedMean (P.map (r n • ·))) := by
  have hν := hQ.levyIntegrable
  have hne := stableLevyMeasure_ne_zero hα.1 hσ hσ0
  have hhom := isHomogeneous_stableLevyMeasure hα.1 σ
  refine (attractedTo_iff_arrayLimitConditions hr (tendsto_scale_of_tendstoAwayFromZero hα.1 hr hν
    hQ.singleton_zero hne hhom h) hQ).2 ?_
  simpa only [neg_neg] using arrayLimitConditions_of_tendstoAwayFromZero hα hr hν hQ.singleton_zero hne hhom h

theorem natCast_smul_clippedMean_inner (n : ℕ) (r : ℝ) (t : E) :
    ⟪(n : ℝ) • clippedMean (P.map (r • ·)), t⟫ = ∫ x, ⟪radialClip x, t⟫ ∂((n : ℝ≥0) • P.map (r • ·)) := by
  rw [real_inner_smul_left, clippedMean, inner_integral_right (integrable_radialClip _),
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rfl

/-- **Stable limit theorem for `0 < α < 1`**: no centering is needed. -/
theorem attractedTo_of_lt_one (hα : 0 < α) (h1 : α < 1) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hσ0 : σ ≠ 0)
    (hr : ∀ n, 0 < r n)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop (stableLevyMeasure α σ))
    (hQ : ∀ t, charFun Q t = Complex.exp (stableExponent α σ 0 t)) :
    AttractedTo P Q r fun _ => 0 := by
  have hα2 : α ∈ Ioo (0 : ℝ) 2 := ⟨hα, by linarith⟩
  obtain ⟨Q₀, hQ₀⟩ := (isLevyPair_stableLevyMeasure hα2 hσ).exists_hasLevyTriplet 0
  refine (attractedTo_of_clippedMean hα2 hσ hσ0 hr h hQ₀).change_centering
    (d := ∫ x, radialClip x ∂(stableLevyMeasure α σ)) (fun t => ?_) fun t => ?_
  · simp only [sub_neg_eq_add, zero_add, natCast_smul_clippedMean_inner]
    rw [inner_integral_right (integrable_radialClip_stableLevyMeasure hα h1 hσ)]
    exact tendsto_radialClip_of_lt_one hα h1 hσ hσ0 hr h t
  · rw [hQ, hQ₀.charFun_eq, ← Complex.exp_add, ← levyExponent_add_radialClip hα h1 hσ]
    simp only [levyExponent, inner_zero_left, Complex.ofReal_zero, zero_mul]
    ring_nf

/-- **Stable limit theorem for `1 < α < 2`**: centering at the means. -/
theorem attractedTo_of_one_lt (hα : 1 < α) (h1 : α < 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hσ0 : σ ≠ 0)
    (hr : ∀ n, 0 < r n)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop (stableLevyMeasure α σ))
    (hQ : ∀ t, charFun Q t = Complex.exp (stableExponent α σ 0 t)) :
    AttractedTo P Q r fun n => -((n * r n) • ∫ x, x ∂P) := by
  have hα2 : α ∈ Ioo (0 : ℝ) 2 := ⟨by linarith, h1⟩
  obtain ⟨Q₀, hQ₀⟩ := (isLevyPair_stableLevyMeasure hα2 hσ).exists_hasLevyTriplet 0
  refine (attractedTo_of_clippedMean hα2 hσ hσ0 hr h hQ₀).change_centering
    (d := -∫ x, (x - radialClip x) ∂(stableLevyMeasure α σ)) (fun t => ?_) fun t => ?_
  · obtain ⟨hPi, hlim⟩ := tendsto_sub_radialClip_of_one_lt hα h1 hσ hσ0 hr h t
    rw [inner_neg_left, inner_integral_right (integrable_sub_radialClip_stableLevyMeasure hα h1 hσ)]
    refine hlim.neg.congr fun n => ?_
    have e1 : ∫ x : E, ⟪x - radialClip x, t⟫ ∂((n : ℝ≥0) • P.map (r n • ·)) =
        n * r n * ⟪∫ x, x ∂P, t⟫ - ⟪(n : ℝ) • clippedMean (P.map (r n • ·)), t⟫ := by
      have i1 : Integrable (fun x : E => ⟪r n • x, t⟫) P := (hPi.smul (r n)).inner_const t
      have i2 : Integrable (fun x : E => ⟪radialClip (r n • x), t⟫) P :=
        (integrable_of_continuous_bounded P (c := 1) (f := fun x : E => radialClip (r n • x))
          (by fun_prop) fun x => norm_radialClip_le_one _).inner_const t
      rw [natCast_smul_clippedMean_inner, integral_iid P (r n) n (by fun_prop),
        integral_iid P (r n) n (by fun_prop), inner_integral_right hPi]
      simp only [inner_sub_left]
      rw [integral_sub i1 i2]
      simp only [real_inner_smul_left]
      rw [integral_const_mul]; ring
    rw [e1, sub_neg_eq_add, inner_add_left, inner_neg_left, real_inner_smul_left (∫ x, x ∂P)]
    ring
  · rw [hQ, hQ₀.charFun_eq, ← Complex.exp_add, ← levyExponent_sub_radialClip hα h1 hσ]
    simp only [levyExponent, inner_zero_left, Complex.ofReal_zero, zero_mul]
    ring_nf

/-! ### Norming constants -/

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- `a n → ∞` follows from `n P(‖X‖ > a n) → 1`, when the tail is regularly varying. -/
theorem IsRegularlyVarying.tendsto_atTop_of_norming {P : Measure E} [IsProbabilityMeasure P] {ρ : ℝ}
    (hrv : IsRegularlyVarying (normTailMass P) ρ) {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (han : Tendsto (fun n : ℕ => n * normTailMass P (a n)) atTop (𝓝 1)) : Tendsto a atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨y, hyp, hyM⟩ := (hrv.pos.and (eventually_ge_atTop (max M 1))).exists
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * normTailMass P y) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hyp
  filter_upwards [h1.eventually_gt_atTop 2, han.eventually (gt_mem_nhds one_lt_two), ha]
    with n h2 h3 h4
  by_contra hlt
  have h5 := normTailMass_anti (finiteTails_of_isFiniteMeasure P) h4
    ((not_le.1 hlt).le.trans ((le_max_left _ _).trans hyM))
  have := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) n)
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Finitely many norming constants do not matter. -/
theorem AttractedTo.congr' {P Q : Measure E} {r r' : ℕ → ℝ} {c c' : ℕ → E}
    (hr : r =ᶠ[atTop] r') (hc : c =ᶠ[atTop] c') (h : AttractedTo P Q r c) : AttractedTo P Q r' c' :=
  fun t => (h t).congr' (by filter_upwards [hr, hc] with n h1 h2; rw [h1, h2])

omit [IsFiniteMeasure σ] in
/-- The convergence that the limit theorems use, from `n P(‖X‖ > a n) → 1` alone. -/
theorem exists_norming_tendstoAwayFromZero [IsProbabilityMeasure σ] {P : Measure E}
    [IsProbabilityMeasure P] (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hrv : IsRegularlyVaryingLaw P (stableLevyMeasure α σ))
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (han : Tendsto (fun n : ℕ => n * normTailMass P (a n)) atTop (𝓝 1)) :
    ∃ a' : ℕ → ℝ, a' =ᶠ[atTop] a ∧ (∀ n, 0 < a' n) ∧
      TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map ((a' n)⁻¹ • ·)) atTop (stableLevyMeasure α σ) := by
  have h1 := (hrv.isRegularlyVarying (levyIntegrable_stableLevyMeasure hα hσ).finiteTails (stableLevyMeasure_singleton_zero hσ)
    (stableLevyMeasure_ne_zero hα.1 hσ (IsProbabilityMeasure.ne_zero σ)) (isHomogeneous_stableLevyMeasure hα.1 σ)).1
  have hat := h1.tendsto_atTop_of_norming ha han
  let a' : ℕ → ℝ := fun n => if 0 < a n then a n else 1
  have he : a' =ᶠ[atTop] a := by filter_upwards [ha] with n hn; simp [a', hn]
  refine ⟨a', he, fun n => ?_, hrv.tendstoAwayFromZero_of_norming (hat.congr' he.symm)
    (han.congr' (by filter_upwards [he] with n hn; rw [hn]))⟩
  by_cases h : 0 < a n <;> simp [a', h]

/-! ### Independent and identically distributed random vectors -/

section RandomVectors

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → E}

/-- The law of a normalized sum of independent copies. -/
theorem map_normalized_sum (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (r : ℝ) (c : E) (n : ℕ) :
    μ.map (fun ω => r • ∑ i ∈ Finset.range n, X i ω + c) =
      affineLaw (convPow (μ.map (X 0)) n) r c := by
  have hsum : AEMeasurable (fun ω => ∑ i ∈ Finset.range n, X i ω) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ => hX i
  have h1 : μ.map (fun ω => ∑ i ∈ Finset.range n, X i ω) = convPow (μ.map (X 0)) n := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h2 := charFun_map_sum_sub (s := Finset.range n) (fun i _ => hX i)
      (hind.precomp (g := fun i : Finset.range n => (i : ℕ)) Subtype.val_injective) 0 t
    simp only [sub_zero, inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      mul_one, (hid _).map_eq, Finset.prod_const, Finset.card_range] at h2
    rw [h2, charFun_convPow]
  rw [affineLaw, ← h1, AEMeasurable.map_map_of_aemeasurable (measurable_affine r c).aemeasurable hsum]
  rfl

/-- **Translation to random vectors**: convergence in distribution of normalized sums. -/
theorem tendstoInDistribution_iff_attractedTo (hX : ∀ i, AEMeasurable (X i) μ)
    (hind : iIndepFun X μ) (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) {r : ℕ → ℝ} {c : ℕ → E}
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → E}
    (hZ : AEMeasurable Z μ') :
    TendstoInDistribution (fun n ω => r n • ∑ i ∈ Finset.range n, X i ω + c n) atTop Z
      (fun _ => μ) μ' ↔ AttractedTo (μ.map (X 0)) (μ'.map Z) r c := by
  have hm : ∀ n, AEMeasurable (fun ω => r n • ∑ i ∈ Finset.range n, X i ω + c n) μ := fun n =>
    ((Finset.aemeasurable_fun_sum _ fun i _ => hX i).const_smul (r n)).add_const _
  rw [tendstoInDistribution_iff_charFun hm hZ]
  simp only [map_normalized_sum hX hind hid]
  rfl

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
  {Z : Ω' → E} {a : ℕ → ℝ}

omit [IsFiniteMeasure σ] in
/-- **Stable central limit theorem, `0 < α < 1`.** If the law of `X 0` is regularly varying with
limit measure `stableLevyMeasure α σ` and `n P(‖X 0‖ > a n) → 1`, then `(X 0 + ⋯ + X (n-1)) / a n`
converges in distribution to the strictly stable law with spectral measure `σ`. The normalization of
`a n` makes `σ` a probability measure. -/
theorem stable_clt_of_lt_one [IsProbabilityMeasure σ] (hα : 0 < α) (h1 : α < 1) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1)
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hrv : IsRegularlyVaryingLaw (μ.map (X 0)) (stableLevyMeasure α σ))
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (han : Tendsto (fun n : ℕ => n * normTailMass (μ.map (X 0)) (a n)) atTop (𝓝 1))
    (hZ : AEMeasurable Z μ')
    (hZs : ∀ t, charFun (μ'.map Z) t = Complex.exp (stableExponent α σ 0 t)) :
    TendstoInDistribution (fun n ω => (a n)⁻¹ • ∑ i ∈ Finset.range n, X i ω) atTop Z
      (fun _ => μ) μ' := by
  obtain ⟨a', he, hpos, h⟩ := exists_norming_tendstoAwayFromZero ⟨hα, by linarith⟩ hσ hrv ha han
  have h2 := AttractedTo.congr' (r' := fun n => (a n)⁻¹) (c' := fun _ => 0)
    (by filter_upwards [he] with n hn; rw [hn]) (EventuallyEq.refl _ _)
    (attractedTo_of_lt_one hα h1 hσ (IsProbabilityMeasure.ne_zero σ) (fun n => inv_pos.2 (hpos n)) h hZs)
  simpa only [add_zero] using (tendstoInDistribution_iff_attractedTo hX hind hid hZ).2 h2

omit [IsFiniteMeasure σ] in
/-- **Stable central limit theorem, `1 < α < 2`.** The sums are centered at their means. -/
theorem stable_clt_of_one_lt [IsProbabilityMeasure σ] (hα : 1 < α) (h1 : α < 2)
    (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hrv : IsRegularlyVaryingLaw (μ.map (X 0)) (stableLevyMeasure α σ))
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (han : Tendsto (fun n : ℕ => n * normTailMass (μ.map (X 0)) (a n)) atTop (𝓝 1))
    (hZ : AEMeasurable Z μ')
    (hZs : ∀ t, charFun (μ'.map Z) t = Complex.exp (stableExponent α σ 0 t)) :
    TendstoInDistribution (fun n ω => (a n)⁻¹ • ∑ i ∈ Finset.range n, (X i ω - ∫ ω', X 0 ω' ∂μ))
      atTop Z (fun _ => μ) μ' := by
  obtain ⟨a', he, hpos, h⟩ := exists_norming_tendstoAwayFromZero ⟨by linarith, h1⟩ hσ hrv ha han
  have h2 := AttractedTo.congr' (r' := fun n => (a n)⁻¹)
    (c' := fun n => -((n * (a n)⁻¹) • ∫ x, x ∂(μ.map (X 0))))
    (by filter_upwards [he] with n hn; rw [hn]) (by filter_upwards [he] with n hn; rw [hn])
    (attractedTo_of_one_lt hα h1 hσ (IsProbabilityMeasure.ne_zero σ) (fun n => inv_pos.2 (hpos n))
      h hZs)
  have := (tendstoInDistribution_iff_attractedTo hX hind hid hZ).2 h2
  convert this using 3 with n ω
  rw [integral_map (hX 0) (f := fun x : E => x) continuous_id.aestronglyMeasurable,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_comm, sub_eq_add_neg]

omit [IsFiniteMeasure σ] in
/-- **Stable central limit theorem for every `α ∈ (0, 2)`**, including `α = 1`. The sums are centered at
the truncated means, and the limit has the triplet `(0, 0, stableLevyMeasure α σ)`. -/
theorem stable_clt_of_clippedMean [IsProbabilityMeasure σ] (hα : α ∈ Ioo (0 : ℝ) 2) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1)
    (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hrv : IsRegularlyVaryingLaw (μ.map (X 0)) (stableLevyMeasure α σ))
    (ha : ∀ᶠ n in atTop, 0 < a n)
    (han : Tendsto (fun n : ℕ => n * normTailMass (μ.map (X 0)) (a n)) atTop (𝓝 1))
    (hZ : AEMeasurable Z μ') (hZs : HasLevyTriplet (μ'.map Z) 0 0 (stableLevyMeasure α σ)) :
    TendstoInDistribution (fun n ω => (a n)⁻¹ • ∑ i ∈ Finset.range n, X i ω -
      (n : ℝ) • ∫ ω', radialClip ((a n)⁻¹ • X 0 ω') ∂μ) atTop Z (fun _ => μ) μ' := by
  obtain ⟨a', he, hpos, h⟩ := exists_norming_tendstoAwayFromZero hα hσ hrv ha han
  have e : ∀ s : ℝ, clippedMean ((μ.map (X 0)).map (s • ·)) = ∫ ω', radialClip (s • X 0 ω') ∂μ := by
    intro s
    rw [clippedMean, integral_map (by fun_prop) (continuous_radialClip.aestronglyMeasurable),
      integral_map (hX 0) (Continuous.aestronglyMeasurable (by fun_prop))]
  have h2 := AttractedTo.congr' (r' := fun n => (a n)⁻¹)
    (c' := fun n => -((n : ℝ) • ∫ ω', radialClip ((a n)⁻¹ • X 0 ω') ∂μ))
    (by filter_upwards [he] with n hn; rw [hn])
    (by filter_upwards [he] with n hn; rw [hn, e])
    (attractedTo_of_clippedMean hα hσ (IsProbabilityMeasure.ne_zero σ) (fun n => inv_pos.2 (hpos n)) h hZs)
  simpa only [← sub_eq_add_neg] using (tendstoInDistribution_iff_attractedTo hX hind hid hZ).2 h2

end RandomVectors

end InfinitelyDivisible
