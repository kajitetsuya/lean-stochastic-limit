/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Existence
import InfinitelyDivisible.Lift

/-!
# Uniqueness of Lévy triplets, and a sufficient condition for convergence

* `TendstoAwayFromZero`: convergence of measures on the complement of the origin, tested by bounded
  continuous functions that vanish near the origin.
* `TendstoLevyTriplet`: convergence of drifts, of modified covariances, and of measures away from the
  origin.
* `TendstoLevyTriplet.tendsto_levyExponent`: convergence of triplets implies convergence of exponents.
* `levyTriplet_unique`: the exponential of the exponent determines the triplet.

The converse of the second statement is in `InfinitelyDivisible.Closure`.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

/-- Convergence of measures on the complement of the origin: integrals of bounded continuous
functions that vanish in a neighbourhood of the origin converge. -/
def TendstoAwayFromZero (ν : ι → Measure E) (l : Filter ι) (ν₀ : Measure E) : Prop :=
  ∀ f : E → ℝ, Continuous f → (∃ c, ∀ x, |f x| ≤ c) → (∃ ε > 0, ∀ x, ‖x‖ < ε → f x = 0) →
    Tendsto (fun n => ∫ x, f x ∂(ν n)) l (𝓝 (∫ x, f x ∂ν₀))

/-- Convergence of Lévy triplets. The Gaussian covariances need not converge by themselves, since
small jumps can become Gaussian in the limit, but the modified covariances do. -/
structure TendstoLevyTriplet (b : ι → E) (C : ι → E →L[ℝ] E →L[ℝ] ℝ) (ν : ι → Measure E) (l : Filter ι)
    (b₀ : E) (C₀ : E →L[ℝ] E →L[ℝ] ℝ) (ν₀ : Measure E) : Prop where
  drift : Tendsto b l (𝓝 b₀)
  cov : ∀ t, Tendsto (fun n => modifiedCovariance (C n) (ν n) t t) l (𝓝 (modifiedCovariance C₀ ν₀ t t))
  away : TendstoAwayFromZero ν l ν₀

/-! ### Cutoff functions -/

/-- A continuous cutoff: zero for `‖x‖ ≤ δ`, one for `‖x‖ ≥ 2δ`. -/
noncomputable def cutoff (δ : ℝ) (x : E) : ℝ := min 1 (max 0 (‖x‖ / δ - 1))

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem cutoff_nonneg (δ : ℝ) (x : E) : 0 ≤ cutoff δ x := le_min zero_le_one (le_max_left _ _)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem cutoff_le_one (δ : ℝ) (x : E) : cutoff δ x ≤ 1 := min_le_left _ _

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
@[fun_prop]
theorem continuous_cutoff (δ : ℝ) : Continuous (cutoff δ : E → ℝ) := by unfold cutoff; fun_prop

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem cutoff_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : E} (hx : ‖x‖ ≤ δ) : cutoff δ x = 0 := by
  have : ‖x‖ / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hδ]; exact hx
  rw [cutoff, max_eq_left this]; simp

omit [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem cutoff_eq_one {δ : ℝ} (hδ : 0 < δ) {x : E} (hx : 2 * δ ≤ ‖x‖) : cutoff δ x = 1 := by
  have : 1 ≤ ‖x‖ / δ - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith
  rw [cutoff, max_eq_right (zero_le_one.trans this), min_eq_left this]

omit [InnerProductSpace ℝ E] in
theorem TendstoAwayFromZero.complex {ν : ι → Measure E} {ν₀ : Measure E} (h : TendstoAwayFromZero ν l ν₀)
    {f : E → ℂ} (hf : Continuous f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c)
    (h0 : ∃ ε > 0, ∀ x, ‖x‖ < ε → f x = 0) (hi : ∀ n, Integrable f (ν n)) (hi₀ : Integrable f ν₀) :
    Tendsto (fun n => ∫ x, f x ∂(ν n)) l (𝓝 (∫ x, f x ∂ν₀)) := by
  obtain ⟨ε, hε, h0⟩ := h0
  have hre := h (fun x => (f x).re) (by fun_prop)
    ⟨c, fun x => (Complex.abs_re_le_norm _).trans (hc x)⟩ ⟨ε, hε, fun x hx => by simp [h0 x hx]⟩
  have him := h (fun x => (f x).im) (by fun_prop)
    ⟨c, fun x => (Complex.abs_im_le_norm _).trans (hc x)⟩ ⟨ε, hε, fun x hx => by simp [h0 x hx]⟩
  have key : ∀ ρ : Measure E, Integrable f ρ → ∫ x, f x ∂ρ =
      ((∫ x, (f x).re ∂ρ : ℝ) : ℂ) + ((∫ x, (f x).im ∂ρ : ℝ) : ℂ) * I := fun ρ hρ =>
    (integral_re_add_im hρ).symm
  rw [key ν₀ hi₀]
  simp_rw [fun n => key (ν n) (hi n)]
  exact ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const I)

variable [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] [SecondCountableTopology E] in
/-- A continuous function that is of smaller order than the Lévy weight at the origin can be
integrated in the limit. -/
theorem TendstoAwayFromZero.tendsto_integral {ν : ι → Measure E} {ν₀ : Measure E} (h : TendstoAwayFromZero ν l ν₀)
    (hν : ∀ n, LevyIntegrable (ν n)) (hν₀ : LevyIntegrable ν₀) {B : ℝ}
    (hB : ∀ᶠ n in l, ∫ x, levyWeight x ∂(ν n) ≤ B) {f : E → ℂ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, ‖f x‖ ≤ c * levyWeight x) {K r : ℝ} (hr : 0 < r)
    (hK : ∀ x, ‖x‖ ≤ r → ‖f x‖ ≤ K * ‖x‖ * levyWeight x) :
    Tendsto (fun n => ∫ x, f x ∂(ν n)) l (𝓝 (∫ x, f x ∂ν₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B' := max (max B (∫ x, levyWeight x ∂ν₀)) 0 + 1
  set K' := max K 0 + 1
  have hB'0 : 0 < B' := by positivity
  have hK'0 : 0 < K' := by positivity
  set δ := min (r / 2) (ε / (6 * K' * B')) with hδdef
  have hδ : 0 < δ := by positivity
  have hcut : ∀ ρ : Measure E, LevyIntegrable ρ → ∫ x, levyWeight x ∂ρ ≤ B' →
      ‖∫ x, f x ∂ρ - ∫ x, f x * cutoff δ x ∂ρ‖ ≤ ε / 3 := by
    intro ρ hρ hρB
    have h1 : Integrable f ρ := hρ.of_norm_le hf hc
    have hle : ∀ x, ‖f x * cutoff δ x‖ ≤ c * levyWeight x := fun x => by
      rw [norm_mul, Complex.norm_of_nonneg (cutoff_nonneg δ x)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one δ x)).trans (hc x)
    have h2 : Integrable (fun x => f x * cutoff δ x) ρ := hρ.of_norm_le (by fun_prop) hle
    rw [← integral_sub h1 h2]
    have h3 : ∀ x, ‖f x - f x * cutoff δ x‖ ≤ K' * (2 * δ) * levyWeight x := by
      intro x
      have hw := levyWeight_nonneg x
      rcases le_total (2 * δ) ‖x‖ with hx | hx
      · rw [cutoff_eq_one hδ hx]; simp; positivity
      · have hxr : ‖x‖ ≤ r := hx.trans (by linarith [min_le_left (r / 2) (ε / (6 * K' * B'))])
        have h4 : f x - f x * cutoff δ x = f x * ((1 - cutoff δ x : ℝ) : ℂ) := by push_cast; ring
        rw [h4, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 (cutoff_le_one δ x))]
        have h5 := cutoff_nonneg δ x
        calc ‖f x‖ * (1 - cutoff δ x) ≤ ‖f x‖ * 1 := by gcongr; linarith
          _ ≤ K * ‖x‖ * levyWeight x := by rw [mul_one]; exact hK x hxr
          _ ≤ K' * (2 * δ) * levyWeight x := by
              have : K ≤ K' := (le_max_left K 0).trans (by simp [K'])
              gcongr
    refine (norm_integral_le_of_norm_le (Integrable.const_mul hρ _) (ae_of_all _ h3)).trans ?_
    rw [integral_const_mul]
    have h6 : δ ≤ ε / (6 * K' * B') := min_le_right _ _
    have h7 : 0 ≤ ∫ x, levyWeight x ∂ρ := integral_nonneg levyWeight_nonneg
    calc K' * (2 * δ) * ∫ x, levyWeight x ∂ρ ≤ K' * (2 * (ε / (6 * K' * B'))) * B' := by gcongr
      _ = ε / 3 := by field_simp; ring
  have hlim : Tendsto (fun n => ∫ x, f x * cutoff δ x ∂(ν n)) l
      (𝓝 (∫ x, f x * cutoff δ x ∂ν₀)) := by
    have hle : ∀ x, ‖f x * cutoff δ x‖ ≤ c * levyWeight x := fun x => by
      rw [norm_mul, Complex.norm_of_nonneg (cutoff_nonneg δ x)]
      exact (mul_le_of_le_one_right (norm_nonneg _) (cutoff_le_one δ x)).trans (hc x)
    refine h.complex (c := |c|) (by fun_prop) (fun x => (hle x).trans ?_)
      ⟨δ, hδ, fun x hx => by simp [cutoff_eq_zero hδ hx.le]⟩
      (fun n => (hν n).of_norm_le (by fun_prop) hle) (hν₀.of_norm_le (by fun_prop) hle)
    calc c * levyWeight x ≤ |c| * 1 := by
          gcongr
          · exact levyWeight_nonneg x
          · exact le_abs_self c
          · exact levyWeight_le_one x
      _ = |c| := mul_one _
  have hBm : max B (∫ x, levyWeight x ∂ν₀) ≤ B' :=
    (le_max_left _ 0).trans (le_add_of_nonneg_right zero_le_one)
  have hBB : B ≤ B' := (le_max_left _ _).trans hBm
  have hB₀ : ∫ x, levyWeight x ∂ν₀ ≤ B' := (le_max_right _ _).trans hBm
  filter_upwards [hB, Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity)] with n hn hn2
  have h7 := hcut (ν n) (hν n) (hn.trans hBB)
  have h8 := hcut ν₀ hν₀ hB₀
  rw [dist_eq_norm] at hn2 ⊢
  have h9 : ∫ x, f x ∂(ν n) - ∫ x, f x ∂ν₀ =
      (∫ x, f x ∂(ν n) - ∫ x, f x * cutoff δ x ∂(ν n)) +
      (∫ x, f x * cutoff δ x ∂(ν n) - ∫ x, f x * cutoff δ x ∂ν₀) -
      (∫ x, f x ∂ν₀ - ∫ x, f x * cutoff δ x ∂ν₀) := by ring
  rw [h9]
  refine (norm_sub_le _ _).trans_lt ?_
  linarith [norm_add_le (∫ x, f x ∂(ν n) - ∫ x, f x * cutoff δ x ∂(ν n))
    (∫ x, f x * cutoff δ x ∂(ν n) - ∫ x, f x * cutoff δ x ∂ν₀)]

variable [FiniteDimensional ℝ E]

omit [SecondCountableTopology E] in
/-- The Lévy weight is dominated by the modified covariance. -/
theorem integral_levyWeight_le {C : E →L[ℝ] E →L[ℝ] ℝ} (hC : ∀ t, 0 ≤ C t t) {ν : Measure E}
    (hν : LevyIntegrable ν) :
    ∫ x, levyWeight x ∂ν ≤ ∑ i, modifiedCovariance C ν (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  have h1 : ∀ x : E, levyWeight x = ∑ i, ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫ *
      ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫ := by
    intro x
    rw [← norm_radialClip_sq, ← (stdOrthonormalBasis ℝ E).sum_sq_inner_left (radialClip x)]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_two]
  simp_rw [h1]
  rw [integral_finsetSum _ fun i _ => hν.inner_radialClip_mul _ _]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [modifiedCovariance]
  linarith [hC (stdOrthonormalBasis ℝ E i)]

variable {b : ι → E} {C : ι → E →L[ℝ] E →L[ℝ] ℝ} {ν : ι → Measure E}
  {b₀ : E} {C₀ : E →L[ℝ] E →L[ℝ] ℝ} {ν₀ : Measure E}

omit [SecondCountableTopology E] in
theorem TendstoLevyTriplet.eventually_integral_levyWeight_le (h : TendstoLevyTriplet b C ν l b₀ C₀ ν₀)
    (hν : ∀ n, LevyIntegrable (ν n)) (hC : ∀ n t, 0 ≤ C n t t) :
    ∃ B, ∀ᶠ n in l, ∫ x, levyWeight x ∂(ν n) ≤ B := by
  have h1 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    h.cov (stdOrthonormalBasis ℝ E i)
  refine ⟨∑ i, modifiedCovariance C₀ ν₀ (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) + 1,
    (h1.eventually (ge_mem_nhds (lt_add_one _))).mono fun n hn => ?_⟩
  exact (integral_levyWeight_le (hC n) (hν n)).trans hn

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] in
theorem TendstoAwayFromZero.tendsto_integral_modifiedLevyKernel (h : TendstoAwayFromZero ν l ν₀)
    (hν : ∀ n, LevyIntegrable (ν n)) (hν₀ : LevyIntegrable ν₀) {B : ℝ}
    (hB : ∀ᶠ n in l, ∫ x, levyWeight x ∂(ν n) ≤ B) (t : E) :
    Tendsto (fun n => ∫ x, modifiedLevyKernel t x ∂(ν n)) l (𝓝 (∫ x, modifiedLevyKernel t x ∂ν₀)) := by
  refine h.tendsto_integral hν hν₀ hB (continuous_modifiedLevyKernel t) (norm_modifiedLevyKernel_le t)
    (K := ‖t‖ ^ 3) (r := (1 + ‖t‖)⁻¹) (by positivity) fun x hx => ?_
  have h1 : ‖x‖ * (1 + ‖t‖) ≤ 1 := by
    rwa [← le_div_iff₀ (by positivity), one_div]
  have h2 := mul_nonneg (norm_nonneg x) (norm_nonneg t)
  exact norm_modifiedLevyKernel_le_cube t x (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg x])

omit [SecondCountableTopology E] in
/-- **Convergence of triplets implies convergence of the exponents.** -/
theorem TendstoLevyTriplet.tendsto_levyExponent (h : TendstoLevyTriplet b C ν l b₀ C₀ ν₀)
    (hν : ∀ n, LevyIntegrable (ν n)) (hν₀ : LevyIntegrable ν₀) (hC : ∀ n t, 0 ≤ C n t t) (t : E) :
    Tendsto (fun n => levyExponent (b n) (C n) (ν n) t) l (𝓝 (levyExponent b₀ C₀ ν₀ t)) := by
  obtain ⟨B, hB⟩ := h.eventually_integral_levyWeight_le hν hC
  rw [levyExponent_eq_modifiedCovariance hν₀]
  simp_rw [fun n => levyExponent_eq_modifiedCovariance (b := b n) (C := C n) (hν n) t]
  refine Tendsto.add (Tendsto.sub ?_ ?_) (h.away.tendsto_integral_modifiedLevyKernel hν hν₀ hB t)
  · exact ((Complex.continuous_ofReal.tendsto _).comp
      (h.drift.inner tendsto_const_nhds)).mul_const I
  · exact ((Complex.continuous_ofReal.tendsto _).comp (h.cov t)).div_const 2

/-! ### Uniqueness -/

/-- The inverse of `levyMass`: from the finite measure to the Lévy measure. -/
noncomputable def levyMeasureOfMass (M : Measure E) : Measure E :=
  (M.restrict {0}ᶜ).withDensity fun x => (ENNReal.ofReal (gaussWeight x))⁻¹

omit [SecondCountableTopology E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem measurable_ofReal_gaussWeight :
    Measurable fun x : E => ENNReal.ofReal (gaussWeight x) :=
  (ENNReal.continuous_ofReal.comp continuous_gaussWeight).measurable

theorem levyMeasureOfMass_singleton (M : Measure E) : levyMeasureOfMass M {0} = 0 :=
  withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply (measurableSet_singleton _)]; simp)

theorem levyMeasureOfMass_levyMass {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E} (h0 : ν {0} = 0) :
    levyMeasureOfMass (levyMass C ν) = ν := by
  have hs : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  have hr : ν.restrict {0}ᶜ = ν :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (by simpa using h0))
  have h1 : (levyMass C ν).restrict {0}ᶜ =
      ν.withDensity fun x => ENNReal.ofReal (gaussWeight x) := by
    rw [levyMass, Measure.restrict_add, Measure.restrict_smul, restrict_withDensity hs, hr]
    have : (Measure.dirac (0 : E)).restrict {0}ᶜ = 0 := by
      rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hs]; simp
    rw [this, smul_zero, zero_add]
  rw [levyMeasureOfMass, h1]
  refine withDensity_inv_same measurable_ofReal_gaussWeight ?_
    (ae_of_all _ fun x => ENNReal.ofReal_ne_top)
  have : ∀ᵐ x ∂ν, x ≠ 0 := compl_mem_ae_iff.2 (by simpa using h0)
  filter_upwards [this] with x hx
  exact (ENNReal.ofReal_pos.2 (gaussWeight_pos hx)).ne'

theorem sigmaFinite_levyMeasureOfMass (M : Measure E) [IsFiniteMeasure M] :
    SigmaFinite (levyMeasureOfMass M) := by
  have h : levyMeasureOfMass M = (M.restrict {0}ᶜ).withDensity
      fun x => (((gaussWeight x).toNNReal⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : E)).compl] with x hx
    have : (gaussWeight x).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (gaussWeight_pos hx)).ne'
    rw [ENNReal.coe_inv this]; rfl
  rw [h]
  exact SigmaFinite.withDensity _

/-- A Lévy measure is σ-finite. -/
theorem LevyIntegrable.sigmaFinite {ν : Measure E} (hν : LevyIntegrable ν) (h0 : ν {0} = 0) :
    SigmaFinite ν := by
  have := isFiniteMeasure_levyMass (0 : E →L[ℝ] E →L[ℝ] ℝ) hν
  rw [← levyMeasureOfMass_levyMass (C := 0) h0]
  exact sigmaFinite_levyMeasureOfMass _

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] in
/-- Two exponents with the same exponential are equal. -/
theorem levyExponent_eq_of_exp_eq {b b' : E} {C C' : E →L[ℝ] E →L[ℝ] ℝ} {ν ν' : Measure E}
    (hν : LevyIntegrable ν) (hν' : LevyIntegrable ν')
    (h : ∀ t, exp (levyExponent b C ν t) = exp (levyExponent b' C' ν' t)) :
    levyExponent b C ν = levyExponent b' C' ν' := by
  funext t
  exact eqOn_of_exp_eq (x₀ := (0 : E)) isPreconnected_univ
    (continuous_levyExponent hν).continuousOn (continuous_levyExponent hν').continuousOn
    (mem_univ 0) (by simp) (fun x _ => h x) (mem_univ t)

/-- **Uniqueness in the Lévy–Khintchine formula.** -/
theorem levyTriplet_unique {b b' : E} {C C' : E →L[ℝ] E →L[ℝ] ℝ} {ν ν' : Measure E}
    (hν : LevyIntegrable ν) (hν' : LevyIntegrable ν') (h0 : ν {0} = 0) (h0' : ν' {0} = 0)
    (hC : ∀ t, 0 ≤ C t t) (hC' : ∀ t, 0 ≤ C' t t)
    (h : ∀ t, exp (levyExponent b C ν t) = exp (levyExponent b' C' ν' t)) :
    b = b' ∧ (∀ t, C t t = C' t t) ∧ ν = ν' := by
  have hψ := levyExponent_eq_of_exp_eq hν hν' h
  have := hν.sigmaFinite h0
  have := hν'.sigmaFinite h0'
  have := isFiniteMeasure_levyMass C hν
  have := isFiniteMeasure_levyMass C' hν'
  have hM : levyMass C ν = levyMass C' ν' := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [← levyExponent_sub_average (b := b) hν hC, ← levyExponent_sub_average (b := b') hν' hC', hψ]
  have hνν : ν = ν' := by
    rw [← levyMeasureOfMass_levyMass (C := C) h0, hM, levyMeasureOfMass_levyMass h0']
  subst hνν
  have key : ∀ t, (⟪b, t⟫ : ℂ) * I - (C t t : ℂ) / 2 = ⟪b', t⟫ * I - (C' t t : ℂ) / 2 := fun t => by
    have := congrFun hψ t
    simpa only [levyExponent, add_left_inj] using this
  have him : ∀ t, ⟪b, t⟫ = ⟪b', t⟫ := fun t => by
    have := congrArg Complex.im (key t)
    simpa [← Complex.ofReal_ofNat, ← Complex.ofReal_div, -Complex.ofReal_div,
      Complex.div_ofReal_im] using this
  have hre : ∀ t, C t t = C' t t := fun t => by
    have h1 := key t
    rw [him t, sub_right_inj] at h1
    have h2 : (C t t : ℂ) = C' t t := by linear_combination 2 * h1
    exact_mod_cast h2
  exact ⟨ext_inner_right ℝ him, hre, rfl⟩

end InfinitelyDivisible
