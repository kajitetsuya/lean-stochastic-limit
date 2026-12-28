/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.AdaptedCLT

/-!
# The stable martingale central limit theorem

Let `X n j` be integrable martingale differences with values in a finite-dimensional inner product
space. If the largest norm tends to zero in `L¹`, or more generally the conditional `L¹` Lindeberg
condition holds, and `∑ ⟪X, u⟫² → Q u` in probability with `Q u` random, then `∑ X` converges
stably to the centered Gaussian mixture with conditional variance `Q`. Second moments are not
assumed.

## Main statements

* `stableTendsto_of_condLindebergL1`: the theorem under the conditional `L¹` Lindeberg condition.
* `stableTendsto_of_tendsto_lintegral_max`: the theorem under `E max ‖X‖ → 0`.
* `stableTendsto_gaussianKernel`, `stableTendsto_multivariateGaussianKernel`: the limits
  `N(0, Q)` for real `X`, and `N(0, S)` for `X` in Euclidean space with `∑ X Xᵀ → S`.
* `stableTendsto_gaussianKernel_of_condLindeberg`: the limit `N(0, Q)` when the conditional variances
  converge to `Q` and the conditional Lindeberg condition holds.
* `tendsto_lintegral_max_of_sq`: `E max ‖X‖ → 0` under the assumptions of Hall and Heyde (1980).

Random norming and the case of nested filtrations are in `MartingaleLimit.HallHeyde`.

## References

* Hall and Heyde (1980), *Martingale Limit Theory and Its Application*, Chapter 3.
* Häusler and Luschgy (2015), *Stable Convergence and Stable Limit Theorems*, Chapter 6.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open Complex (I exp)
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace MartingaleLimit

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ}

section Conditions

variable {E : Type*} [NormedAddCommGroup E] {X : ι → ℕ → Ω → E}

/-- The **conditional `L¹` Lindeberg condition**:
`∑_{j < K n} E[‖X n j‖ 1{‖X n j‖ > ε} | ℱ n j] → 0` in probability for every `ε > 0`. Use it
for integrable arrays only: Mathlib's conditional expectation of a non-integrable function is zero, so
the condition says nothing about such summands. -/
def CondLindebergL1 (X : ι → ℕ → Ω → E) (ℱ : ι → Filtration ℕ mΩ) (K : ι → ℕ) (μ : Measure Ω)
    (l : Filter ι) : Prop :=
  ∀ ε > 0, TendstoInMeasure μ (fun n => compensator
    (fun j => {ω | ε < ‖X n j ω‖}.indicator fun ω => ‖X n j ω‖) (ℱ n) μ (K n)) l 0

omit [IsProbabilityMeasure μ] in
theorem integrable_indicator_norm {W : Ω → E} (hW : Integrable W μ) (ε : ℝ) :
    Integrable ({ω | ε < ‖W ω‖}.indicator fun ω => ‖W ω‖) μ :=
  hW.norm.indicator₀ (nullMeasurableSet_lt aemeasurable_const hW.norm.aemeasurable)

/-- Under the conditional `L¹` Lindeberg condition, the largest norm vanishes in probability. -/
theorem CondLindebergL1.tendsto_max (h : CondLindebergL1 X ℱ K μ l)
    (hX : ∀ n j, Integrable (X n j) μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0) := by
  have h0 : ∀ n j ω, 0 ≤ {ω | ε < ‖X n j ω‖}.indicator (fun ω => ‖X n j ω‖) ω :=
    fun n j ω => indicator_nonneg (fun ω _ => norm_nonneg _) ω
  have h1 := tendstoInMeasure_sum_of_compensator (fun n j => integrable_indicator_norm (hX n j) ε)
    h0 (h ε hε)
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_of_all _ fun ω =>
    Finset.sum_nonneg fun j _ => h0 n j ω] at h1
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [h1 ε hε (η / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans hn) (by linarith)
  rintro ω ⟨j, hj, hjω⟩
  change ε ≤ _
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => h0 n j ω) (Finset.mem_range.2 hj))
  rw [indicator_of_mem (show ω ∈ {ω | ε < ‖X n j ω‖} from hjω)]
  exact hjω.le

omit [IsProbabilityMeasure μ] in
/-- If `E max ‖X‖ → 0`, the largest norm vanishes in probability. -/
theorem tendsto_max_of_tendsto_lintegral_max [IsFiniteMeasure μ]
    (hX : ∀ n j, AEStronglyMeasurable (X n j) μ)
    (h : Tendsto (fun n => ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ∂μ) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0) := by
  have hε' : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.2 hε).ne'
  refine (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).2 ?_
  have h1 : Tendsto (fun n => (∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ∂μ) /
      ENNReal.ofReal ε) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.div_const h (Or.inr hε')
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have hM : AEMeasurable (fun ω => ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ) μ :=
    AEMeasurable.biSup _ (Finset.countable_toSet _) fun j _ => (hX n j).eNorm
  refine (measure_mono ?_).trans (meas_ge_le_lintegral_div hM hε' ENNReal.ofReal_ne_top)
  rintro ω ⟨j, hj, hjω⟩
  refine le_trans ?_ (le_biSup (fun j => ‖X n j ω‖ₑ) (Finset.mem_range.2 hj))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hjω.le

/-- If `E max ‖X‖ → 0`, the conditional `L¹` Lindeberg condition holds. -/
theorem condLindebergL1_of_tendsto_lintegral_max
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (h : Tendsto (fun n => ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ∂μ) l (𝓝 0)) :
    CondLindebergL1 X ℱ K μ l := by
  intro ε hε
  set M : ι → Ω → ℝ≥0∞ := fun n ω => ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ with hM
  have hMm : ∀ n, AEMeasurable (M n) μ := fun n =>
    AEMeasurable.biSup _ (Finset.countable_toSet _) fun j _ => (hX n j).1.eNorm
  have hMle : ∀ n ω, M n ω ≤ ∑ j ∈ Finset.range (K n), ‖X n j ω‖ₑ := fun n ω =>
    iSup₂_le fun j hj => Finset.single_le_sum (f := fun j => ‖X n j ω‖ₑ) (fun _ _ => zero_le) hj
  have hMt : ∀ n ω, M n ω ≠ ∞ := fun n ω =>
    ((hMle n ω).trans_lt (ENNReal.sum_lt_top.2 fun j _ => eNorm_lt_top)).ne
  have hMi : ∀ n, ∫⁻ ω, M n ω ∂μ ≠ ∞ := fun n => by
    refine ((lintegral_mono (hMle n)).trans_lt ?_).ne
    rw [lintegral_finsetSum' _ fun j _ => (hX n j).1.eNorm]
    exact ENNReal.sum_lt_top.2 fun j _ => (hX n j).2
  refine tendstoInMeasure_compensator_of_sum (W := fun n ω => (M n ω).toReal) (fun n j => ?_)
    (fun n j => integrable_indicator_norm (hX n j) ε)
    (fun n j ω => indicator_nonneg (fun ω _ => norm_nonneg _) ω)
    (fun n => integrable_toReal_of_lintegral_ne_top (hMm n) (hMi n))
    (fun n ω => ENNReal.toReal_nonneg) (fun n j hj ω => ?_) ?_ ?_
  · exact (hXm n j).norm.indicator ((hXm n j).norm.measurable measurableSet_Ioi)
  · refine (indicator_le_self' (fun _ _ => norm_nonneg _) ω).trans ?_
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono (hMt n ω)
      (le_biSup (fun j => ‖X n j ω‖ₑ) (Finset.mem_range.2 hj))
  · have e : ∀ n, ∫ ω, (M n ω).toReal ∂μ = (∫⁻ ω, M n ω ∂μ).toReal := fun n =>
      integral_toReal (hMm n) (ae_of_all _ fun ω => (hMt n ω).lt_top)
    simp_rw [e]
    exact (ENNReal.tendsto_toReal_zero_iff hMi).2 h
  · refine tendstoInMeasure_zero_of_eq_zero_off
      (tendsto_max_of_tendsto_lintegral_max (fun n j => (hX n j).1) h hε) fun n ω hω => ?_
    refine Finset.sum_eq_zero fun j hj => ?_
    have hn : ω ∉ {ω | ε < ‖X n j ω‖} := fun h' => hω ⟨j, Finset.mem_range.1 hj, h'⟩
    exact indicator_of_notMem hn _

omit [IsProbabilityMeasure μ] in
/-- If the largest norm vanishes in probability and `E max ‖X‖²` is bounded, then
`E max ‖X‖ → 0`. -/
theorem tendsto_lintegral_max_of_sq [IsProbabilityMeasure μ]
    (hX : ∀ n j, StronglyMeasurable (X n j))
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0))
    {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hC2 : ∀ᶠ n in l, ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ^ 2 ∂μ ≤ C) :
    Tendsto (fun n => ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ∂μ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨θ, hθ0, hθη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hη
  have hθ : 0 < θ := ENNReal.coe_pos.1 hθ0
  lift C to ℝ≥0 using hC
  set R : ℝ≥0 := 3 * C / θ + 1 with hR
  have hR0 : 0 < R := by positivity
  set s : ι → Set Ω := fun n => {ω | ∃ j < K n, ((θ / 3 : ℝ≥0) : ℝ) < ‖X n j ω‖} with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => by
    have : s n = ⋃ j ∈ Finset.range (K n), {ω | ((θ / 3 : ℝ≥0) : ℝ) < ‖X n j ω‖} := by
      ext ω; simp [hs]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun j _ => (hX n j).norm.measurable measurableSet_Ioi
  have h1 : Tendsto (fun n => μ (s n)) l (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).1
      (hmax ((θ / 3 : ℝ≥0) : ℝ) (by positivity))
  have h2 : (0 : ℝ≥0∞) < ((θ / (3 * R) : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_pos.2 (by positivity)
  filter_upwards [hC2, (ENNReal.tendsto_nhds_zero.1 h1) _ h2] with n hn1 hn2
  have hpt : ∀ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ≤ (((θ / 3 : ℝ≥0) : ℝ≥0∞) +
      (s n).indicator (fun _ => (R : ℝ≥0∞)) ω) +
        (R : ℝ≥0∞)⁻¹ * ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ^ 2 := fun ω => by
    refine iSup₂_le fun j hj => ?_
    by_cases c1 : ((θ / 3 : ℝ≥0) : ℝ) < ‖X n j ω‖
    · have hω : ω ∈ s n := ⟨j, Finset.mem_range.1 hj, c1⟩
      rw [indicator_of_mem hω]
      rcases le_total ‖X n j ω‖ₑ R with c2 | c2
      · exact c2.trans (le_add_self.trans le_self_add)
      · refine le_trans ?_ le_add_self
        calc ‖X n j ω‖ₑ = (R : ℝ≥0∞)⁻¹ * (R * ‖X n j ω‖ₑ) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_pos.2 hR0).ne'
                ENNReal.coe_ne_top, one_mul]
          _ ≤ (R : ℝ≥0∞)⁻¹ * ‖X n j ω‖ₑ ^ 2 := by rw [sq]; gcongr
          _ ≤ _ := by
              gcongr
              exact le_biSup (fun j => ‖X n j ω‖ₑ ^ 2) hj
    · refine le_trans ?_ (le_self_add.trans le_self_add)
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.2 (not_lt.1 c1)
  have hm1 : Measurable fun ω => ((θ / 3 : ℝ≥0) : ℝ≥0∞) +
      (s n).indicator (fun _ => (R : ℝ≥0∞)) ω :=
    (measurable_const.indicator (hsm n)).const_add _
  calc ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ∂μ
      ≤ (((θ / 3 : ℝ≥0) : ℝ≥0∞) + R * μ (s n)) +
          (R : ℝ≥0∞)⁻¹ * ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ^ 2 ∂μ := by
        refine (lintegral_mono hpt).trans (le_of_eq ?_)
        rw [lintegral_add_left hm1, lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one, lintegral_indicator_const (hsm n),
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.coe_pos.2 hR0).ne')]
    _ ≤ (((θ / 3 : ℝ≥0) : ℝ≥0∞) + R * ((θ / (3 * R) : ℝ≥0) : ℝ≥0∞)) + (R : ℝ≥0∞)⁻¹ * C := by
        gcongr
    _ = ((θ / 3 + R * (θ / (3 * R)) + R⁻¹ * C : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.coe_inv hR0.ne']
        push_cast
        rfl
    _ ≤ θ := by
        refine ENNReal.coe_le_coe.2 ?_
        have e1 : R * (θ / (3 * R)) = θ / 3 := by field_simp
        have e2 : R⁻¹ * C ≤ θ / 3 := by
          rw [inv_mul_le_iff₀ hR0, hR]
          calc C = 3 * C / θ * (θ / 3) := by field_simp
            _ ≤ (3 * C / θ + 1) * (θ / 3) := by gcongr; exact le_self_add
        rw [e1]
        calc θ / 3 + θ / 3 + R⁻¹ * C ≤ θ / 3 + θ / 3 + θ / 3 := by gcongr
          _ = θ := by rw [← add_div, ← add_div, div_eq_iff three_ne_zero]; ring
    _ ≤ η := hθη.le

end Conditions

section CLT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mE : MeasurableSpace E] [BorelSpace E] {X : ι → ℕ → Ω → E}

omit [IsProbabilityMeasure μ] [BorelSpace E] mE [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem sub_normTruncation (W : Ω → E) (a : ℝ) : W - normTruncation a W = {ω | a < ‖W ω‖}.indicator W := by
  funext ω
  simp only [normTruncation, Pi.sub_apply, indicator_apply, mem_ofPred_eq]
  by_cases h : ‖W ω‖ ≤ a
  · simp [h, not_lt.2 h]
  · simp [h, not_le.1 h]

omit [IsProbabilityMeasure μ] [BorelSpace E] mE in
/-- If `E[W | m] = 0`, the conditional mean of the truncation of `W` is at most the conditional mean
of what is cut off. -/
theorem ae_norm_condExp_normTruncation_le {m : MeasurableSpace Ω} {W : Ω → E} (hW : Integrable W μ)
    (hW0 : μ[W | m] =ᵐ[μ] 0) (a : ℝ) : ∀ᵐ ω ∂μ, ‖(μ[normTruncation a W | m]) ω‖ ≤
      (μ[{ω | a < ‖W ω‖}.indicator fun ω => ‖W ω‖ | m]) ω := by
  set T : Ω → E := {ω | a < ‖W ω‖}.indicator W with hT
  have hTi : Integrable T μ := hW.indicator₀
    (nullMeasurableSet_lt aemeasurable_const hW.norm.aemeasurable)
  have e1 : normTruncation a W = W - T := by rw [hT, ← sub_normTruncation, sub_sub_cancel]
  have e2 : (fun ω => ‖T ω‖) = {ω | a < ‖W ω‖}.indicator fun ω => ‖W ω‖ := by
    funext ω
    rw [hT, norm_indicator_eq_indicator_norm]
  have h1 := condExp_sub hW hTi m
  rw [← e1] at h1
  rw [← e2]
  filter_upwards [h1, hW0, norm_condExp_le (μ := μ) (m := m) T] with ω h1 h2 h3
  rw [h1, Pi.sub_apply, h2, Pi.zero_apply, zero_sub, norm_neg]
  exact h3

/-- **Stable martingale central limit theorem.** Let `X n j` be integrable martingale differences
that satisfy the conditional `L¹` Lindeberg condition. If `∑ ⟪X, u⟫² → Q u` in probability for
every `u`, with `Q u` measurable for the limit σ-field, then `∑ X` converges stably to the kernel
with characteristic function `exp (-Q u / 2)`. -/
theorem stableTendsto_of_condLindebergL1 [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l) {Q : E → Ω → ℝ}
    (hQm : ∀ u, StronglyMeasurable[limitSigmaAlgebra ℱ l] (Q u))
    (hQ : ∀ u, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), ⟪X n j ω, u⟫ ^ 2) l (Q u))
    {κ : Kernel[limitSigmaAlgebra ℱ l, mE] Ω E} [IsMarkovKernel κ]
    (hκ : ∀ u, ∀ᵐ ω ∂μ, charFun (κ ω) u = exp (-(Q u ω : ℂ) / 2)) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l κ := by
  -- the truncated conditional means are dominated by the Lindeberg terms
  have hmean : ∀ n, ∀ᵐ ω ∂μ, ∀ j, ‖(μ[normTruncation 1 (X n j) | ℱ n j]) ω‖ ≤
      (μ[{ω | 1 < ‖X n j ω‖}.indicator fun ω => ‖X n j ω‖ | ℱ n j]) ω := fun n =>
    ae_all_iff.2 fun j => ae_norm_condExp_normTruncation_le (hX n j) (hmd n j) 1
  have h1 := hL 1 one_pos
  have hnorm : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n),
      ‖(μ[normTruncation 1 (X n j) | ℱ n j]) ω‖) l 0 := by
    refine tendstoInMeasure_zero_of_le h1 (Eventually.of_forall fun n => ?_)
    filter_upwards [hmean n] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    exact Finset.sum_le_sum fun j _ => hω j
  refine stableTendsto_of_sum_sq (B := fun _ => 0) hXm one_pos (fun ε hε => hL.tendsto_max hX hε)
    stronglyMeasurable_const hQm ?_ ?_ hQ fun u => ?_
  · exact tendstoInMeasure_zero_of_le hnorm (Eventually.of_forall fun n => ae_of_all _ fun ω =>
      norm_sum_le _ _)
  · refine tendstoInMeasure_zero_of_le hnorm (Eventually.of_forall fun n => ?_)
    have h2 : ∀ᵐ ω ∂μ, ∀ j, ‖(μ[normTruncation 1 (X n j) | ℱ n j]) ω‖ ≤ 1 := ae_all_iff.2 fun j =>
      ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ (norm_normTruncation_le zero_le_one (X n j)))
    filter_upwards [h2] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [hω j, norm_nonneg ((μ[normTruncation 1 (X n j) | ℱ n j]) ω)]
  · filter_upwards [hκ u] with ω hω
    rw [hω, inner_zero_left, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- **Stable martingale central limit theorem under `E max ‖X‖ → 0`.** -/
theorem stableTendsto_of_tendsto_lintegral_max [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0)
    (hmax : Tendsto (fun n => ∫⁻ ω, ⨆ j ∈ Finset.range (K n), ‖X n j ω‖ₑ ∂μ) l (𝓝 0))
    {Q : E → Ω → ℝ} (hQm : ∀ u, StronglyMeasurable[limitSigmaAlgebra ℱ l] (Q u))
    (hQ : ∀ u, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), ⟪X n j ω, u⟫ ^ 2) l (Q u))
    {κ : Kernel[limitSigmaAlgebra ℱ l, mE] Ω E} [IsMarkovKernel κ]
    (hκ : ∀ u, ∀ᵐ ω ∂μ, charFun (κ ω) u = exp (-(Q u ω : ℂ) / 2)) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l κ :=
  stableTendsto_of_condLindebergL1 hXm hX hmd
    (condLindebergL1_of_tendsto_lintegral_max hXm hX hmax) hQm hQ hκ

end CLT

section Gaussian

/-- **Real martingale differences**: under the conditional `L¹` Lindeberg condition and
`∑ X² → Q` in probability, `∑ X → N(0, Q)` stably. -/
theorem stableTendsto_gaussianKernel [l.IsCountablyGenerated] {X : ι → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l) {Q : Ω → ℝ}
    (hQm : Measurable[limitSigmaAlgebra ℱ l] Q)
    (hQ : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) l Q) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l
      (gaussianKernel (@measurable_const _ _ _ (limitSigmaAlgebra ℱ l) (0 : ℝ)) hQm) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ _ => tendsto_bot
  have hQ0 : ∀ᵐ ω ∂μ, 0 ≤ Q ω := ae_nonneg_of_tendstoInMeasure hQ
    (Eventually.of_forall fun n => ae_of_all _ fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine stableTendsto_of_condLindebergL1 (Q := fun u ω => u ^ 2 * Q ω) hXm hX hmd hL
    (fun u => (hQm.const_mul _).stronglyMeasurable) (fun u => ?_) fun u => ?_
  · refine (hQ.const_mul (u ^ 2)).congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
      (ae_of_all _ fun _ => rfl)
    simp only [Finset.mul_sum, RCLike.inner_apply, conj_trivial, mul_pow]
  · filter_upwards [hQ0] with ω hω
    rw [gaussianKernel_apply, charFun_gaussianReal]
    congr 1
    rw [Real.coe_toNNReal _ hω]
    push_cast
    ring

/-- Under the conditional Lindeberg condition, the sums of squares inherit the limit of the
conditional variances. -/
theorem CondLindeberg.tendstoInMeasure_sum_sq {X : ι → ℕ → Ω → ℝ} (hL : CondLindeberg X ℱ K μ l)
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX2 : ∀ n j, MemLp (X n j) 2 μ) {Q : Ω → ℝ}
    (hQm : AEMeasurable Q μ)
    (hQ : TendstoInMeasure μ (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) l Q) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) l Q := by
  have h := tendstoInMeasure_sum_sub_compensator (μ := μ) (l := l) (ℱ := ℱ) (K := K)
    (Z := fun n j ω => X n j ω ^ 2) (fun n j => (hXm n j).pow 2) (fun n j => (hX2 n j).integrable_sq)
    (fun _ _ _ => sq_nonneg _)
    (fun δ hδ => by
      have h := hL (√δ) (Real.sqrt_pos.2 hδ)
      have e : ∀ n j, {ω | √δ < |X n j ω|} = {ω | δ < X n j ω ^ 2} := fun n j => by
        ext ω
        rw [mem_ofPred_eq, mem_ofPred_eq, ← sq_abs (X n j ω), ← Real.sqrt_lt_sqrt_iff hδ.le,
          Real.sqrt_sq (abs_nonneg _)]
      simpa only [e] using h) (hQ.boundedAbove hQm)
  simpa using h.add hQ

/-- The conditional Lindeberg condition implies its `L¹` version. -/
theorem CondLindeberg.condLindebergL1 {X : ι → ℕ → Ω → ℝ} (hX2 : ∀ n j, MemLp (X n j) 2 μ) (hL : CondLindeberg X ℱ K μ l) :
    CondLindebergL1 X ℱ K μ l := fun ε hε => by
  have hX : ∀ n j, Integrable (X n j) μ := fun n j => (hX2 n j).integrable (by norm_num)
  refine tendstoInMeasure_zero_of_le ((hL ε hε).const_mul ε⁻¹ |>.congr_right (by simp; rfl)) ?_
  refine Eventually.of_forall fun n => ?_
  have h1 := ae_compensator_mono (μ := μ) (ℱ := ℱ n)
    (Z := fun j => {ω | ε < ‖X n j ω‖}.indicator fun ω => ‖X n j ω‖)
    (Z' := fun j => ε⁻¹ • {ω | ε < |X n j ω|}.indicator fun ω => X n j ω ^ 2)
    (fun j => integrable_indicator_norm (hX n j) ε)
    (fun j => (integrable_indicator_sq (hX2 n j) ε).smul ε⁻¹) (fun j ω => by
      by_cases h : ε < |X n j ω|
      · have : |X n j ω| ≤ ε⁻¹ * X n j ω ^ 2 := by
          rw [← sq_abs, inv_mul_eq_div, le_div_iff₀ hε]; nlinarith [abs_nonneg (X n j ω)]
        simpa [indicator, h] using this
      · simp [indicator, h]) (K n)
  have h2 : ∀ᵐ ω ∂μ, ∀ j, (μ[ε⁻¹ • {ω | ε < |X n j ω|}.indicator fun ω => X n j ω ^ 2 | ℱ n j]) ω =
      ε⁻¹ * (μ[{ω | ε < |X n j ω|}.indicator fun ω => X n j ω ^ 2 | ℱ n j]) ω :=
    ae_all_iff.2 fun j => condExp_smul _ _ _
  filter_upwards [h1, h2, ae_compensator_nonneg (μ := μ) (ℱ := ℱ n)
    (Z := fun j => {ω | ε < ‖X n j ω‖}.indicator fun ω => ‖X n j ω‖)
    (fun j ω => indicator_nonneg (fun _ _ => norm_nonneg _) _) (K n)] with ω h3 h4 h5
  rw [Real.norm_of_nonneg h5]
  refine h3.trans (le_of_eq ?_)
  simp only [compensator, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h4 j

/-- Where the conditional variance vanishes, the increment vanishes. -/
theorem ae_eq_zero_of_condExp_sq_eq_zero {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {Y : Ω → ℝ}
    (hY : MemLp Y 2 μ) : ∀ᵐ ω ∂μ, (μ[fun ω => Y ω ^ 2 | m]) ω = 0 → Y ω = 0 := by
  set A : Set Ω := {ω | (μ[fun ω => Y ω ^ 2 | m]) ω = 0} with hA
  have hAm : MeasurableSet[m] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have h1 : ∫ ω in A, Y ω ^ 2 ∂μ = 0 := by
    rw [← setIntegral_condExp hm hY.integrable_sq hAm]
    exact setIntegral_eq_zero_of_forall_eq_zero fun ω hω => hω
  have h2 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (Y ω))
    hY.integrable_sq.integrableOn).1 h1
  filter_upwards [(ae_restrict_iff' (hm _ hAm)).1 h2] with ω h3 h4
  exact pow_eq_zero_iff two_ne_zero |>.1 (h3 h4)

omit [IsProbabilityMeasure μ] in
/-- The conditional Lindeberg condition passes to shorter rows. -/
theorem CondLindeberg.of_le {K' : ι → ℕ}
    {X : ι → ℕ → Ω → ℝ} (hL : CondLindeberg X ℱ K μ l) (hK : ∀ n, K' n ≤ K n) :
    CondLindeberg X ℱ K' μ l := fun δ hδ => by
  refine tendstoInMeasure_zero_of_le (hL δ hδ) (Eventually.of_forall fun n => ?_)
  have h : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (μ[{ω | δ < |X n j ω|}.indicator fun ω => X n j ω ^ 2 | ℱ n j]) ω :=
    ae_all_iff.2 fun j => condExp_nonneg (ae_of_all _ fun ω => indicator_nonneg (fun _ _ => sq_nonneg _) _)
  filter_upwards [h] with ω h
  simp only [compensator]
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => h j)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hK n)) fun j _ _ => h j

/-- **Conditional variances and the conditional Lindeberg condition**: for square-integrable
martingale differences with `∑ E[X² | ℱ] → Q` in probability, `∑ X → N(0, Q)` stably. This is the
form of Häusler and Luschgy (2015), Theorem 6.1. -/
theorem stableTendsto_gaussianKernel_of_condLindeberg [l.IsCountablyGenerated]
    {X : ι → ℕ → Ω → ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX2 : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ l) {Q : Ω → ℝ}
    (hQm : Measurable[limitSigmaAlgebra ℱ l] Q)
    (hQ : TendstoInMeasure μ
      (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) l Q) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l
      (gaussianKernel (@measurable_const _ _ _ (limitSigmaAlgebra ℱ l) (0 : ℝ)) hQm) := by
  exact stableTendsto_gaussianKernel hXm (fun n j => (hX2 n j).integrable one_le_two) hmd
    (hL.condLindebergL1 hX2) hQm
    (hL.tendstoInMeasure_sum_sq hXm hX2 (hQm.mono limitSigmaAlgebra_le le_rfl).aemeasurable hQ)

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
private theorem sum_inner_sq (k : ℕ) (x : ℕ → EuclideanSpace ℝ d) (u : EuclideanSpace ℝ d) :
    ∑ j ∈ Finset.range k, ⟪x j, u⟫ ^ 2 =
      ∑ a, ∑ b, u a * u b * ∑ j ∈ Finset.range k, x j a * x j b := by
  have h : ∀ j, ⟪x j, u⟫ ^ 2 = ∑ a, ∑ b, u a * u b * (x j a * x j b) := fun j => by
    rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  simp only [h, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

omit [IsProbabilityMeasure μ] [DecidableEq d] in
/-- A limit in measure of the matrices `∑ x xᵀ` is positive semidefinite almost surely. -/
theorem ae_posSemidef_of_tendstoInMeasure [l.NeBot] [l.IsCountablyGenerated]
    {X : ι → ℕ → Ω → EuclideanSpace ℝ d} {S : Ω → Matrix d d ℝ}
    (hS : ∀ a b, TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω a * X n j ω b) l (fun ω => S ω a b)) :
    ∀ᵐ ω ∂μ, (S ω).PosSemidef := by
  have hsymm : ∀ᵐ ω ∂μ, ∀ a b, S ω a b = S ω b a := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine tendstoInMeasure_ae_unique (hS a b) ?_
    simpa only [mul_comm] using hS b a
  have hq : ∀ u : EuclideanSpace ℝ d, ∀ᵐ ω ∂μ, 0 ≤ ∑ a, ∑ b, u a * u b * S ω a b := fun u => by
    have h1 : TendstoInMeasure μ (fun n ω => ∑ a, ∑ b, u a * u b *
        ∑ j ∈ Finset.range (K n), X n j ω a * X n j ω b) l
        (fun ω => ∑ a, ∑ b, u a * u b * S ω a b) :=
      TendstoInMeasure.finsetSum _ fun a _ => TendstoInMeasure.finsetSum _ fun b _ =>
        (hS a b).const_mul _
    refine ae_nonneg_of_tendstoInMeasure h1 (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
    rw [← sum_inner_sq (K n) (fun j => X n j ω) u]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : ∀ᵐ ω ∂μ, ∀ k, 0 ≤ ∑ a, ∑ b, (TopologicalSpace.denseSeq (EuclideanSpace ℝ d) k) a *
      (TopologicalSpace.denseSeq (EuclideanSpace ℝ d) k) b * S ω a b :=
    ae_all_iff.2 fun k => hq _
  filter_upwards [hsymm, hd] with ω h1 h2
  have h3 : ∀ u : EuclideanSpace ℝ d, 0 ≤ ∑ a, ∑ b, u a * u b * S ω a b := fun u => by
    have hc : IsClosed {u : EuclideanSpace ℝ d | 0 ≤ ∑ a, ∑ b, u a * u b * S ω a b} :=
      isClosed_le continuous_const (by fun_prop)
    have := (TopologicalSpace.denseRange_denseSeq (EuclideanSpace ℝ d)).closure_range
    exact hc.closure_subset_iff.2 (range_subset_iff.2 h2) (this ▸ mem_univ u)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp [Matrix.conjTranspose_apply, h1 b a]
  · have h4 := h3 (WithLp.toLp 2 x)
    refine h4.trans (le_of_eq ?_)
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Euclidean martingale differences**: under the conditional `L¹` Lindeberg condition and
`∑ X Xᵀ → S` entrywise in probability, with `S` random, `∑ X → N(0, S)` stably. -/
theorem stableTendsto_multivariateGaussianKernel [l.IsCountablyGenerated]
    {X : ι → ℕ → Ω → EuclideanSpace ℝ d}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {S : Ω → Matrix d d ℝ} (hSm : Measurable[limitSigmaAlgebra ℱ l] S)
    (hS : ∀ a b, TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω a * X n j ω b) l (fun ω => S ω a b)) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l
      (multivariateGaussianKernel
        (@measurable_const _ _ _ (limitSigmaAlgebra ℱ l) (0 : EuclideanSpace ℝ d)) hSm) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ _ _ => tendsto_bot
  refine stableTendsto_of_condLindebergL1 (Q := fun u ω => ∑ a, ∑ b, u a * u b * S ω a b)
    hXm hX hmd hL (fun u => ?_) (fun u => ?_) fun u => ?_
  · refine Finset.stronglyMeasurable_fun_sum _ fun a _ => Finset.stronglyMeasurable_fun_sum _
      fun b _ => Measurable.stronglyMeasurable (Measurable.const_mul ?_ _)
    exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hSm)
  · simp only [sum_inner_sq]
    exact TendstoInMeasure.finsetSum _ fun a _ => TendstoInMeasure.finsetSum _ fun b _ =>
      (hS a b).const_mul _
  · filter_upwards [ae_posSemidef_of_tendstoInMeasure hS] with ω hω
    rw [multivariateGaussianKernel_apply, charFun_multivariateGaussian hω]
    congr 1
    rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]
    congr 3
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

end Gaussian

end MartingaleLimit
