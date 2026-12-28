/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.ScalarCLT
import MartingaleLimit.StableLimit

/-!
# Stable central limit theorems for adapted arrays, without moments

Let `X n j` be random vectors in a finite-dimensional inner product space, adapted to a filtration
`ℱ n` for each `n`. No moments and no martingale property are assumed. If the largest summand
vanishes in probability, the truncated conditional means sum to `B`, and the truncated conditional
variances of `⟪X, u⟫` sum to `Q u`, then `∑ X` converges stably, relative to the limit σ-field, to
the Gaussian mixture with characteristic function `exp (i ⟪B, u⟫ - Q u / 2)`.

## Main statements

* `tendsto_integral_mul_cexp_of_bounded`: the scalar bounded case, for characteristic functions.
* `tendsto_integral_mul_cexp_of_bounded_of_sum_sq`: the same with the realized sum of squares.
* `stableTendsto_of_condVar`: the vector theorem with truncated conditional variances.
* `stableTendsto_of_sum_sq`: the vector theorem with realized sums of squares.

The limit `κ` is any Markov kernel with the stated characteristic function, for example
`gaussianKernel` or `multivariateGaussianKernel`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open Complex (I exp)
open scoped ENNReal NNReal RealInnerProductSpace

namespace MartingaleLimit

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ}

section Tools

omit [IsProbabilityMeasure μ] in
/-- Bounded factors that agree in the limit in measure can be exchanged under the integral. -/
theorem tendsto_integral_mul_congr {Y : Ω → ℂ} (hY : Integrable Y μ) {F G : ι → Ω → ℂ}
    (hF : ∀ n, AEStronglyMeasurable (F n) μ) (hG : ∀ n, AEStronglyMeasurable (G n) μ)
    (hF1 : ∀ n ω, ‖F n ω‖ ≤ 1) (hG1 : ∀ n ω, ‖G n ω‖ ≤ 1)
    (hFG : TendstoInMeasure μ (fun n ω => G n ω - F n ω) l 0) {c : ℂ}
    (h : Tendsto (fun n => ∫ ω, Y ω * F n ω ∂μ) l (𝓝 c)) :
    Tendsto (fun n => ∫ ω, Y ω * G n ω ∂μ) l (𝓝 c) := by
  have h1 := tendsto_integral_norm_mul_norm_of_tendstoInMeasure hY (C := 2)
    (Eventually.of_forall fun n => (hG n).sub (hF n))
    (Eventually.of_forall fun n => ae_of_all _ fun ω =>
      (norm_sub_le _ _).trans (by linarith [hF1 n ω, hG1 n ω])) hFG
  have h2 : Tendsto (fun n => ∫ ω, Y ω * (G n ω - F n ω) ∂μ) l (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h1
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [norm_mul]
    rfl
  have h3 := h.add h2
  rw [add_zero] at h3
  refine h3.congr fun n => ?_
  have i1 : Integrable (fun ω => Y ω * F n ω) μ := hY.mul_bdd (hF n) (ae_of_all _ (hF1 n))
  have i2 : Integrable (fun ω => Y ω * (G n ω - F n ω)) μ :=
    hY.mul_bdd (c := 2) ((hG n).sub (hF n)) (ae_of_all _ fun ω =>
      (norm_sub_le _ _).trans (by linarith [hF1 n ω, hG1 n ω]))
  rw [← integral_add i1 i2]
  exact integral_congr_ae (ae_of_all _ fun ω => by ring)

omit [IsProbabilityMeasure μ] in
/-- Functions that vanish off events of vanishing probability converge to zero in measure. -/
theorem tendstoInMeasure_zero_of_eq_zero_off [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] {f : ι → Ω → E} {s : ι → Set Ω}
    (hs : Tendsto (fun n => μ.real (s n)) l (𝓝 0)) (h : ∀ n, ∀ ω ∉ s n, f n ω = 0) :
    TendstoInMeasure μ f l 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) hs
  intro ω (hω : ε ≤ ‖f n ω - (0 : Ω → E) ω‖)
  by_contra hcon
  rw [h n ω hcon, Pi.zero_apply, sub_zero, norm_zero] at hω
  linarith

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {X : ι → ℕ → Ω → E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- If the largest summand vanishes in probability, then
`∑ P(‖X n j‖ > ε | ℱ n j) → 0` in probability. -/
theorem tendstoInMeasure_compensator_exceed
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j))
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    TendstoInMeasure μ (fun n => compensator
      (fun j => {ω | ε < ‖X n j ω‖}.indicator fun _ => (1 : ℝ)) (ℱ n) μ (K n)) l 0 := by
  refine tendstoInMeasure_compensator_of_sum_of_le (b := 1) (fun n j => ?_)
    (fun n j ω => indicator_nonneg (fun _ _ => zero_le_one) ω)
    (fun n j ω => indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) ω)
    (tendstoInMeasure_zero_of_eq_zero_off (hmax ε hε) fun n ω hω => ?_)
  · exact stronglyMeasurable_const.indicator ((hXm n j).norm.measurable measurableSet_Ioi)
  · refine Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun h => hω ?_) _
    exact ⟨j, Finset.mem_range.1 hj, h⟩

omit [IsProbabilityMeasure μ] in
theorem ae_norm_condExp_le_of_abs_le {m : MeasurableSpace Ω} {f : Ω → ℝ} {a : ℝ}
    (h : ∀ ω, |f ω| ≤ a) : ∀ᵐ ω ∂μ, |(μ[f | m]) ω| ≤ a := by
  have h1 : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ a := ae_of_all _ h
  exact ae_bdd_norm_condExp_of_ae_bdd_norm h1

end Tools

section Bounded

variable {Z : ι → ℕ → Ω → ℝ} {a : ℝ}

/-- For bounded adapted arrays whose largest summand vanishes in probability, the centered array
satisfies the conditional Lindeberg condition. -/
theorem condLindeberg_centered (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j))
    (ha : 0 < a) (hZa : ∀ n j ω, |Z n j ω| ≤ a)
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < |Z n j ω|}) l (𝓝 0)) :
    CondLindeberg (fun n j ω => Z n j ω - (μ[Z n j | ℱ n j]) ω) ℱ K μ l := by
  intro δ hδ
  have hZi : ∀ n j, Integrable (Z n j) μ := fun n j =>
    Integrable.of_bound ((hZm n j).mono ((ℱ n).le _)).aestronglyMeasurable a (ae_of_all _ (hZa n j))
  set p : ℝ → ι → ℕ → Ω → ℝ := fun ε n j => {ω | ε < ‖Z n j ω‖}.indicator fun _ => (1 : ℝ) with hp
  have hpi : ∀ ε n j, Integrable (p ε n j) μ := fun ε n j =>
    (integrable_const 1).indicator
      (((hZm n j).mono ((ℱ n).le _)).norm.measurable measurableSet_Ioi)
  have h1 := (tendstoInMeasure_compensator_exceed hZm hmax (show 0 < δ / 2 by positivity)).const_mul
    (4 * a ^ 2)
  have h2 := (tendstoInMeasure_compensator_exceed hZm hmax (show 0 < δ / 4 by positivity)).const_mul
    (4 * a ^ 2 * (4 * a / δ))
  have h3 := h1.add h2
  simp only [Pi.zero_apply, mul_zero, add_zero] at h3
  refine tendstoInMeasure_zero_of_le h3 (Eventually.of_forall fun n => ?_)
  -- a bound for the conditional means
  have hm : ∀ᵐ ω ∂μ, ∀ j, |(μ[Z n j | ℱ n j]) ω| ≤ δ / 4 + a * (μ[p (δ / 4) n j | ℱ n j]) ω := by
    refine ae_all_iff.2 fun j => ?_
    have b1 : ∀ᵐ ω ∂μ, (μ[fun ω => ‖Z n j ω‖ | ℱ n j]) ω ≤
        (μ[(fun _ => δ / 4) + a • p (δ / 4) n j | ℱ n j]) ω :=
      condExp_mono (hZi n j).norm ((integrable_const _).add ((hpi _ n j).smul a))
        (ae_of_all _ fun ω => by
          simp only [hp, Pi.add_apply, Pi.smul_apply, indicator_apply, mem_ofPred_eq, smul_eq_mul]
          split_ifs with h
          · have := hZa n j ω
            rw [Real.norm_eq_abs]; linarith
          · rw [mul_zero, add_zero]; exact not_lt.1 h)
    have b2 := condExp_add (integrable_const (δ / 4)) ((hpi (δ / 4) n j).smul a) (ℱ n j)
    rw [condExp_const ((ℱ n).le j)] at b2
    filter_upwards [b1, b2, condExp_smul (μ := μ) (m := ℱ n j) a (p (δ / 4) n j),
      norm_condExp_le (μ := μ) (m := ℱ n j) (Z n j)] with ω b1 b2 b3 b4
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at b2 b3
    rw [b2, b3] at b1
    exact b4.trans b1
  have hma : ∀ᵐ ω ∂μ, ∀ j, |(μ[Z n j | ℱ n j]) ω| ≤ a := ae_all_iff.2 fun j =>
    ae_norm_condExp_le_of_abs_le (hZa n j)
  have hp0 : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (μ[p (δ / 4) n j | ℱ n j]) ω :=
    ae_condExp_nonneg fun j ω => indicator_nonneg (fun _ _ => zero_le_one) ω
  have hWm : ∀ j, StronglyMeasurable fun ω => Z n j ω - (μ[Z n j | ℱ n j]) ω := fun j =>
    ((hZm n j).mono ((ℱ n).le _)).sub (stronglyMeasurable_condExp.mono ((ℱ n).le j))
  -- the pointwise bound for one summand
  have hterm : ∀ j, ∀ᵐ ω ∂μ, {ω | δ < |Z n j ω - (μ[Z n j | ℱ n j]) ω|}.indicator
      (fun ω => (Z n j ω - (μ[Z n j | ℱ n j]) ω) ^ 2) ω ≤
      (4 * a ^ 2) * p (δ / 2) n j ω +
        (4 * a ^ 2 * (4 * a / δ)) * (μ[p (δ / 4) n j | ℱ n j]) ω := fun j => by
    filter_upwards [hm, hma, hp0] with ω c1 c2 c3
    have hr : 0 ≤ (4 * a ^ 2 * (4 * a / δ)) * (μ[p (δ / 4) n j | ℱ n j]) ω :=
      mul_nonneg (by positivity) (c3 j)
    have hl : 0 ≤ (4 * a ^ 2) * p (δ / 2) n j ω :=
      mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) ω)
    by_cases h : δ < |Z n j ω - (μ[Z n j | ℱ n j]) ω|
    · rw [indicator_of_mem (show ω ∈ {ω | δ < |Z n j ω - (μ[Z n j | ℱ n j]) ω|} from h)]
      have hsq : (Z n j ω - (μ[Z n j | ℱ n j]) ω) ^ 2 ≤ 4 * a ^ 2 := by
        have d1 : |Z n j ω - (μ[Z n j | ℱ n j]) ω| ≤ 2 * a :=
          (abs_sub _ _).trans (by linarith [hZa n j ω, c2 j])
        rw [← sq_abs]
        calc |Z n j ω - (μ[Z n j | ℱ n j]) ω| ^ 2 ≤ (2 * a) ^ 2 := by gcongr
          _ = 4 * a ^ 2 := by ring
      by_cases h' : δ / 2 < ‖Z n j ω‖
      · have : p (δ / 2) n j ω = 1 := indicator_of_mem (show ω ∈ {ω | δ / 2 < ‖Z n j ω‖} from h') _
        rw [this] at hl ⊢
        linarith
      · have d2 : δ / 2 < |(μ[Z n j | ℱ n j]) ω| := by
          have d3 := abs_sub (Z n j ω) ((μ[Z n j | ℱ n j]) ω)
          rw [Real.norm_eq_abs, not_lt] at h'
          linarith
        have d4 : 1 ≤ (4 * a / δ) * (μ[p (δ / 4) n j | ℱ n j]) ω := by
          have := c1 j
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          linarith
        have d5 : 4 * a ^ 2 * 1 ≤ 4 * a ^ 2 * ((4 * a / δ) * (μ[p (δ / 4) n j | ℱ n j]) ω) := by
          gcongr
        rw [← mul_assoc] at d5
        linarith
    · rw [indicator_of_notMem (show ω ∉ {ω | δ < |Z n j ω - (μ[Z n j | ℱ n j]) ω|} from h)]
      linarith
  have hWint : ∀ j, Integrable ({ω | δ < |Z n j ω - (μ[Z n j | ℱ n j]) ω|}.indicator
      fun ω => (Z n j ω - (μ[Z n j | ℱ n j]) ω) ^ 2) μ := fun j => by
    refine integrable_indicator_sq (MemLp.of_bound (hWm j).aestronglyMeasurable (2 * a) ?_) δ
    filter_upwards [hma] with ω hω
    exact (abs_sub _ _).trans (by linarith [hZa n j ω, hω j])
  have hce : ∀ᵐ ω ∂μ, ∀ j, (μ[{ω | δ < |Z n j ω - (μ[Z n j | ℱ n j]) ω|}.indicator
      fun ω => (Z n j ω - (μ[Z n j | ℱ n j]) ω) ^ 2 | ℱ n j]) ω ≤
      (4 * a ^ 2) * (μ[p (δ / 2) n j | ℱ n j]) ω +
        (4 * a ^ 2 * (4 * a / δ)) * (μ[p (δ / 4) n j | ℱ n j]) ω := by
    refine ae_all_iff.2 fun j => ?_
    have i1 := (hpi (δ / 2) n j).smul (4 * a ^ 2)
    have i2 := (integrable_condExp (μ := μ) (m := ℱ n j) (f := p (δ / 4) n j)).smul
      (4 * a ^ 2 * (4 * a / δ))
    have b1 := condExp_mono (m := ℱ n j) (hWint j) (i1.add i2) (hterm j)
    have b2 := condExp_add i1 i2 (ℱ n j)
    have b3 := condExp_smul (μ := μ) (m := ℱ n j) (4 * a ^ 2) (p (δ / 2) n j)
    have b4 := condExp_of_stronglyMeasurable (μ := μ) ((ℱ n).le j)
      ((stronglyMeasurable_condExp (μ := μ) (m := ℱ n j) (f := p (δ / 4) n j)).const_smul
        (4 * a ^ 2 * (4 * a / δ))) i2
    filter_upwards [b1, b2, b3] with ω b1 b2 b3
    rw [b2, Pi.add_apply, b3, b4] at b1
    exact b1
  filter_upwards [hce, ae_compensator_nonneg (μ := μ) (ℱ := ℱ n) (k := K n) (Z := fun j =>
    {ω | δ < |Z n j ω - (μ[Z n j | ℱ n j]) ω|}.indicator
      fun ω => (Z n j ω - (μ[Z n j | ℱ n j]) ω) ^ 2)
    fun j ω => indicator_nonneg (fun _ _ => sq_nonneg _) ω] with ω c1 c2
  rw [Real.norm_of_nonneg c2]
  simp only [compensator, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => c1 j

/-- **Bounded adapted arrays**: if the largest summand vanishes in probability,
`∑ E[Z n j | ℱ n j] → B`, and `∑ Var(Z n j | ℱ n j) → Q` in probability, then
`E[Y exp (i ∑ Z)] → E[Y exp (i B - Q / 2)]`. -/
theorem tendsto_integral_mul_cexp_of_bounded
    (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j))
    (ha : 0 < a) (hZa : ∀ n j ω, |Z n j ω| ≤ a)
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < |Z n j ω|}) l (𝓝 0))
    {B Q : Ω → ℝ} (hBm : StronglyMeasurable[limitSigmaAlgebra ℱ l] B)
    (hQm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Q)
    (hB : TendstoInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l B)
    (hQ : TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (K n), (Var[Z n j; μ | ℱ n j]) ω) l Q)
    {Y : Ω → ℂ} (hY : Integrable Y μ) (hYm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Y) :
    Tendsto (fun n => ∫ ω, Y ω * exp ((∑ j ∈ Finset.range (K n), Z n j ω : ℝ) * I) ∂μ) l
      (𝓝 (∫ ω, Y ω * exp (B ω * I - Q ω / 2) ∂μ)) := by
  have hcont : Continuous fun x : ℝ => exp (x * I) := by fun_prop
  have hZi : ∀ n j, Integrable (Z n j) μ := fun n j =>
    Integrable.of_bound ((hZm n j).mono ((ℱ n).le _)).aestronglyMeasurable a (ae_of_all _ (hZa n j))
  have hBmΩ : StronglyMeasurable B := hBm.mono limitSigmaAlgebra_le
  set W : ι → ℕ → Ω → ℝ := fun n j ω => Z n j ω - (μ[Z n j | ℱ n j]) ω with hW
  have hWm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (W n j) := fun n j =>
    (hZm n j).sub (stronglyMeasurable_condExp.mono ((ℱ n).mono (Nat.le_succ j)))
  have hW2 : ∀ n j, MemLp (W n j) 2 μ := fun n j => by
    refine MemLp.of_bound ((hWm n j).mono ((ℱ n).le _)).aestronglyMeasurable (2 * a) ?_
    filter_upwards [ae_norm_condExp_le_of_abs_le (μ := μ) (m := ℱ n j) (hZa n j)]
      with ω hω
    refine (norm_sub_le _ _).trans ?_
    have := hZa n j ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hW0 : ∀ n j, μ[W n j | ℱ n j] =ᵐ[μ] 0 := fun n j => by
    have h1 := condExp_sub (hZi n j) (integrable_condExp (μ := μ) (m := ℱ n j) (f := Z n j)) (ℱ n j)
    rw [condExp_of_stronglyMeasurable ((ℱ n).le j) (stronglyMeasurable_condExp (μ := μ))
      integrable_condExp, sub_self] at h1
    exact h1
  -- the drift is absorbed into the test variable
  have hY' : Integrable (fun ω => Y ω * exp (B ω * I)) μ :=
    hY.mul_bdd (c := 1) (hcont.comp_stronglyMeasurable hBmΩ).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I])
  have key := tendsto_integral_mul_cexp_of_condLindeberg (Q := Q) hWm hW2 hW0
    (condLindeberg_centered hZm ha hZa hmax) hQm hQ hY'
    (hYm.mul (hcont.comp_stronglyMeasurable hBm))
  have hBn : TendstoInMeasure μ
      (fun n ω => exp ((compensator (Z n) (ℱ n) μ (K n) ω : ℝ) * I)) l
      (fun ω => exp (B ω * I)) :=
    hB.lipschitz_comp (Φ := fun x : ℝ => exp (x * I)) (C := 1) (s := univ)
      (LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => by
        rw [Complex.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
        exact norm_cexp_sub_cexp_le x y)) (by simp) (by simp)
  have hsm : ∀ (V : ι → ℕ → Ω → ℝ), (∀ n j, StronglyMeasurable[ℱ n (j + 1)] (V n j)) → ∀ n,
      AEStronglyMeasurable
        (fun ω => exp ((∑ j ∈ Finset.range (K n), V n j ω : ℝ) * I)) μ := fun V hV n =>
    (hcont.comp_stronglyMeasurable
      ((stronglyMeasurable_partialSum (hV n) (K n)).mono ((ℱ n).le _))).aestronglyMeasurable
  have e2 : ∫ ω, Y ω * exp (B ω * I) * exp (-(Q ω : ℂ) / 2) ∂μ =
      ∫ ω, Y ω * exp (B ω * I - Q ω / 2) ∂μ := by
    congr 1
    funext ω
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [e2] at key
  simp only [mul_assoc] at key
  refine tendsto_integral_mul_congr (F := fun n ω => exp (B ω * I) *
      exp ((∑ j ∈ Finset.range (K n), W n j ω : ℝ) * I)) hY
    (fun n => (hcont.comp_stronglyMeasurable hBmΩ).aestronglyMeasurable.mul (hsm W hWm n))
    (hsm Z hZm) (fun n ω => ?_) (fun n ω => ?_) ?_ key
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
  · rw [Complex.norm_exp_ofReal_mul_I]
  · refine tendstoInMeasure_zero_of_le hBn.norm_sub (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => le_of_eq ?_)
    have e3 : exp ((∑ j ∈ Finset.range (K n), Z n j ω : ℝ) * I) =
        exp ((compensator (Z n) (ℱ n) μ (K n) ω : ℝ) * I) *
          exp ((∑ j ∈ Finset.range (K n), W n j ω : ℝ) * I) := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      simp only [hW, compensator, Finset.sum_sub_distrib, add_sub_cancel]
    rw [e3, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- If nonnegative adapted sums with bounded summands are bounded in probability, then so are their
compensators. -/
theorem boundedAbove_compensator (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j))
    (h0 : ∀ n j ω, 0 ≤ Z n j ω) (ha : 0 ≤ a) (hZa : ∀ n j ω, Z n j ω ≤ a)
    (h : BoundedAboveInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω) l) :
    BoundedAboveInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l := by
  intro η hη
  obtain ⟨M, hM, h1⟩ := h (η / 2) (by positivity)
  refine ⟨2 * (M + a + 1) / η, by positivity, ?_⟩
  filter_upwards [h1] with n hn
  have h2 := measureReal_compensator_ge_le (μ := μ) (hZm n) (fun j => Integrable.of_bound
    ((hZm n j).mono ((ℱ n).le _)).aestronglyMeasurable a (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (h0 n j ω)]; exact hZa n j ω)) (h0 n) (K n)
    (integrable_const a) (fun _ => ha) (fun j _ => hZa n j)
    (show 0 < 2 * (M + a + 1) / η by positivity) hM
  refine (measureReal_mono (ofPred_subset_ofPred.2 fun ω hω => hω.le)).trans (h2.trans ?_)
  have h3 : (M + ∫ _, a ∂μ) / (2 * (M + a + 1) / η) ≤ η / 2 := by
    rw [integral_const, probReal_univ, one_smul, div_le_iff₀ (by positivity)]
    field_simp
    linarith
  linarith

/-- For bounded adapted arrays whose largest summand vanishes in probability, the limit of the sum
of squares is also the limit of the sum of conditional second moments. -/
theorem tendstoInMeasure_compensator_sq
    (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j))
    (hZa : ∀ n j ω, |Z n j ω| ≤ a)
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < |Z n j ω|}) l (𝓝 0))
    {Q : Ω → ℝ} (hQm : AEMeasurable Q μ)
    (hQ : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω ^ 2) l Q) :
    TendstoInMeasure μ (fun n => compensator (fun j ω => Z n j ω ^ 2) (ℱ n) μ (K n)) l Q := by
  have hZ2m : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] fun ω => Z n j ω ^ 2 :=
    fun n j => (hZm n j).pow 2
  have hZ2a : ∀ n j ω, Z n j ω ^ 2 ≤ a ^ 2 := fun n j ω => by
    rw [← sq_abs]; gcongr; exact hZa n j ω
  have hZ2i : ∀ n j, Integrable (fun ω => Z n j ω ^ 2) μ := fun n j =>
    Integrable.of_bound ((hZ2m n j).mono ((ℱ n).le _)).aestronglyMeasurable (a ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hZ2a n j ω)
  have h1 := tendstoInMeasure_sum_sub_compensator (μ := μ) (l := l) (K := K) hZ2m hZ2i
    (fun n j ω => sq_nonneg _) (fun δ hδ => ?_)
    (boundedAbove_compensator hZ2m (fun n j ω => sq_nonneg _) (sq_nonneg a) hZ2a
      (hQ.boundedAbove hQm))
  · have h2 := hQ.sub h1
    simpa using h2
  · refine tendstoInMeasure_compensator_of_sum_of_le (b := a ^ 2) (fun n j => ?_)
      (fun n j ω => indicator_nonneg (fun _ _ => sq_nonneg _) ω)
      (fun n j ω => indicator_le' (fun ω _ => hZ2a n j ω) (fun _ _ => sq_nonneg a) ω)
      (tendstoInMeasure_zero_of_eq_zero_off (hmax (Real.sqrt δ) (Real.sqrt_pos.2 hδ))
        fun n ω hω => ?_)
    · exact (hZ2m n j).indicator ((hZ2m n j).measurable measurableSet_Ioi)
    · refine Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun h => hω ?_) _
      refine ⟨j, Finset.mem_range.1 hj, ?_⟩
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt hδ.le h

/-- **Bounded adapted arrays, realized variance**: as `tendsto_integral_mul_cexp_of_bounded`, but
with the realized sum of squares `∑ Z n j ^ 2 → Q` in place of the conditional variances, provided
that the squared conditional means are negligible. -/
theorem tendsto_integral_mul_cexp_of_bounded_of_sum_sq
    (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j))
    (ha : 0 < a) (hZa : ∀ n j ω, |Z n j ω| ≤ a)
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < |Z n j ω|}) l (𝓝 0))
    {B Q : Ω → ℝ} (hBm : StronglyMeasurable[limitSigmaAlgebra ℱ l] B)
    (hQm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Q)
    (hB : TendstoInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l B)
    (hB2 : TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (K n), (μ[Z n j | ℱ n j]) ω ^ 2) l 0)
    (hQ : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω ^ 2) l Q)
    {Y : Ω → ℂ} (hY : Integrable Y μ) (hYm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Y) :
    Tendsto (fun n => ∫ ω, Y ω * exp ((∑ j ∈ Finset.range (K n), Z n j ω : ℝ) * I) ∂μ) l
      (𝓝 (∫ ω, Y ω * exp (B ω * I - Q ω / 2) ∂μ)) := by
  refine tendsto_integral_mul_cexp_of_bounded hZm ha hZa hmax hBm hQm hB ?_ hY hYm
  have h1 := (tendstoInMeasure_compensator_sq hZm hZa hmax
    (hQm.mono limitSigmaAlgebra_le).measurable.aemeasurable hQ).sub hB2
  simp only [Pi.zero_apply, sub_zero] at h1
  refine h1.congr' (Eventually.of_forall fun n => ?_) (ae_of_all _ fun _ => rfl)
  have h2 : ∀ᵐ ω ∂μ, ∀ j, (Var[Z n j; μ | ℱ n j]) ω =
      (μ[fun ω => Z n j ω ^ 2 | ℱ n j]) ω - (μ[Z n j | ℱ n j]) ω ^ 2 :=
    ae_all_iff.2 fun j => condVar_ae_eq_condExp_sq_sub_sq_condExp ((ℱ n).le j)
      (MemLp.of_bound ((hZm n j).mono ((ℱ n).le _)).aestronglyMeasurable a (ae_of_all _ (hZa n j)))
  filter_upwards [h2] with ω hω
  simp only [compensator, hω, Finset.sum_sub_distrib]

end Bounded

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The truncation `X 1{‖X‖ ≤ a}`. -/
noncomputable def normTruncation (a : ℝ) (X : Ω → E) : Ω → E := {ω | ‖X ω‖ ≤ a}.indicator X

omit [InnerProductSpace ℝ E] in
theorem norm_normTruncation_le {a : ℝ} (ha : 0 ≤ a) (X : Ω → E) (ω : Ω) : ‖normTruncation a X ω‖ ≤ a := by
  simp only [normTruncation, indicator_apply, mem_ofPred_eq]
  split_ifs with h
  · exact h
  · simpa using ha

omit [InnerProductSpace ℝ E] in
theorem norm_normTruncation_le_norm (a : ℝ) (X : Ω → E) (ω : Ω) : ‖normTruncation a X ω‖ ≤ ‖X ω‖ :=
  norm_indicator_le_norm_self X ω

omit [InnerProductSpace ℝ E] in
theorem normTruncation_of_le {a : ℝ} {X : Ω → E} {ω : Ω} (h : ‖X ω‖ ≤ a) : normTruncation a X ω = X ω :=
  indicator_of_mem (show ω ∈ {ω | ‖X ω‖ ≤ a} from h) X

omit [InnerProductSpace ℝ E] in
theorem stronglyMeasurable_normTruncation {m : MeasurableSpace Ω} {X : Ω → E}
    (hX : StronglyMeasurable[m] X) (a : ℝ) : StronglyMeasurable[m] (normTruncation a X) :=
  hX.indicator (hX.norm.measurable measurableSet_Iic)

variable {X : ι → ℕ → Ω → E} {a : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem max_inner_normTruncation [IsFiniteMeasure μ]
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0)) (u : E) :
    ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < |⟪normTruncation a (X n j) ω, u⟫|}) l (𝓝 0) := by
  intro ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (hmax (ε / (‖u‖ + 1)) (by positivity))
  rintro ω ⟨j, hj, h⟩
  refine ⟨j, hj, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  calc ε < |⟪normTruncation a (X n j) ω, u⟫| := h
    _ ≤ ‖normTruncation a (X n j) ω‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖X n j ω‖ * (‖u‖ + 1) := by
        gcongr
        · exact norm_normTruncation_le_norm _ _ _
        · linarith

private theorem abs_inner_normTruncation_le (ha : 0 < a) (u : E) (n : ι) (j : ℕ) (ω : Ω) :
    |⟪normTruncation a (X n j) ω, u⟫| ≤ a * (‖u‖ + 1) :=
  (abs_real_inner_le_norm _ _).trans (by
    gcongr
    · exact norm_normTruncation_le ha.le _ _
    · linarith)

variable [FiniteDimensional ℝ E]

private theorem ae_condExp_inner_normTruncation
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (ha : 0 < a) (u : E) (n : ι) :
    ∀ᵐ ω ∂μ, ∀ j, (μ[fun ω => ⟪normTruncation a (X n j) ω, u⟫ | ℱ n j]) ω =
      ⟪(μ[normTruncation a (X n j) | ℱ n j]) ω, u⟫ := by
  refine ae_all_iff.2 fun j => ?_
  have hi : Integrable (normTruncation a (X n j)) μ :=
    Integrable.of_bound ((stronglyMeasurable_normTruncation (hXm n j) a).mono
      ((ℱ n).le _)).aestronglyMeasurable a (ae_of_all _ (norm_normTruncation_le ha.le _))
  have h := (innerSL ℝ u).comp_condExp_comm (m := ℱ n j) hi
  have e : (innerSL ℝ u) ∘ normTruncation a (X n j) = fun ω => ⟪normTruncation a (X n j) ω, u⟫ := by
    funext ω
    simp [real_inner_comm]
  rw [e] at h
  filter_upwards [h] with ω hω
  rw [← hω]
  simp [real_inner_comm]

private theorem compensator_inner_normTruncation
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (ha : 0 < a) {B : Ω → E}
    (hB : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n),
      (μ[normTruncation a (X n j) | ℱ n j]) ω) l B) (u : E) :
    TendstoInMeasure μ (fun n => compensator (fun j ω => ⟪normTruncation a (X n j) ω, u⟫) (ℱ n) μ (K n)) l
      (fun ω => ⟪B ω, u⟫) := by
  have h1 : TendstoInMeasure μ (fun n ω => ⟪∑ j ∈ Finset.range (K n),
      (μ[normTruncation a (X n j) | ℱ n j]) ω, u⟫) l (fun ω => ⟪B ω, u⟫) :=
    hB.lipschitz_comp (Φ := fun x : E => ⟪x, u⟫) (C := ‖u‖₊) (s := univ)
      (LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, ← inner_sub_left, dist_eq_norm, coe_nnNorm, mul_comm]
        exact abs_real_inner_le_norm _ _)) (by simp) (by simp)
  refine h1.congr' (Eventually.of_forall fun n => ?_) (ae_of_all _ fun _ => rfl)
  filter_upwards [ae_condExp_inner_normTruncation (μ := μ) (ℱ := ℱ) hXm ha u n] with ω hω
  simp only [compensator, hω, sum_inner]

variable [mE : MeasurableSpace E] [BorelSpace E]

/-- Passing from the truncated characteristic functions to stable convergence. -/
private theorem stableTendsto_of_normTruncation [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (ha : 0 < a)
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0))
    {φ : E → Ω → ℂ} {κ : Kernel[limitSigmaAlgebra ℱ l, mE] Ω E} [IsMarkovKernel κ]
    (hκ : ∀ u, ∀ᵐ ω ∂μ, charFun (κ ω) u = φ u ω)
    (h : ∀ (u : E) (Y : Ω → ℂ), Integrable Y μ → StronglyMeasurable[limitSigmaAlgebra ℱ l] Y →
      Tendsto (fun n => ∫ ω, Y ω *
        exp ((∑ j ∈ Finset.range (K n), ⟪normTruncation a (X n j) ω, u⟫ : ℝ) * I) ∂μ) l
        (𝓝 (∫ ω, Y ω * φ u ω ∂μ))) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l κ := by
  have hSm : ∀ {V : ι → ℕ → Ω → E}, (∀ n j, StronglyMeasurable[ℱ n (j + 1)] (V n j)) → ∀ n,
      StronglyMeasurable fun ω => ∑ j ∈ Finset.range (K n), V n j ω := fun hV n =>
    (stronglyMeasurable_partialSum (hV n) (K n)).mono ((ℱ n).le _)
  refine stableTendsto_of_charFun limitSigmaAlgebra_le
    (fun n => (hSm hXm n).measurable.aemeasurable) fun u Y hY hYm => ?_
  have h1 := h u (fun ω => (Y ω : ℂ)) hY.ofReal
    (Complex.continuous_ofReal.comp_stronglyMeasurable hYm)
  have e1 : ∫ ω, (Y ω : ℂ) * φ u ω ∂μ = ∫ ω, (Y ω : ℂ) * charFun (κ ω) u ∂μ :=
    integral_congr_ae ((hκ u).mono fun ω hω => by simp only [hω])
  rw [e1] at h1
  have hc : Continuous fun x : E => exp (⟪x, u⟫ * I) := by fun_prop
  have h2 : ∀ n ω, exp ((∑ j ∈ Finset.range (K n), ⟪normTruncation a (X n j) ω, u⟫ : ℝ) * I) =
      exp (⟪∑ j ∈ Finset.range (K n), normTruncation a (X n j) ω, u⟫ * I) := fun n ω => by
    rw [sum_inner]
  simp only [h2] at h1
  refine tendsto_integral_mul_congr hY.ofReal
    (fun n => (hc.comp_stronglyMeasurable
      (hSm (fun n j => stronglyMeasurable_normTruncation (hXm n j) a) n)).aestronglyMeasurable)
    (fun n => (hc.comp_stronglyMeasurable (hSm hXm n)).aestronglyMeasurable)
    (fun n ω => by rw [Complex.norm_exp_ofReal_mul_I])
    (fun n ω => by rw [Complex.norm_exp_ofReal_mul_I]) ?_ h1
  refine tendstoInMeasure_zero_of_eq_zero_off (hmax a ha) fun n ω hω => ?_
  have e2 : ∑ j ∈ Finset.range (K n), normTruncation a (X n j) ω = ∑ j ∈ Finset.range (K n), X n j ω :=
    Finset.sum_congr rfl fun j hj =>
      normTruncation_of_le (not_lt.1 fun h' => hω ⟨j, Finset.mem_range.1 hj, h'⟩)
  simp only [e2, sub_self]

/-- **Stable central limit theorem for adapted arrays without moments.** Let `X n j` be adapted
random vectors whose largest norm vanishes in probability. If, for one truncation level `a > 0`,
`∑ E[X 1{‖X‖ ≤ a} | ℱ] → B` and `∑ Var(⟪X 1{‖X‖ ≤ a}, u⟫ | ℱ) → Q u` in probability for every
`u`, with `B` and `Q u` measurable for the limit σ-field, then `∑ X` converges stably to the kernel
with characteristic function `exp (i ⟪B, u⟫ - Q u / 2)`. -/
theorem stableTendsto_of_condVar [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (ha : 0 < a)
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0))
    {B : Ω → E} (hBm : StronglyMeasurable[limitSigmaAlgebra ℱ l] B) {Q : E → Ω → ℝ}
    (hQm : ∀ u, StronglyMeasurable[limitSigmaAlgebra ℱ l] (Q u))
    (hB : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n),
      (μ[normTruncation a (X n j) | ℱ n j]) ω) l B)
    (hQ : ∀ u, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n),
      (Var[fun ω => ⟪normTruncation a (X n j) ω, u⟫; μ | ℱ n j]) ω) l (Q u))
    {κ : Kernel[limitSigmaAlgebra ℱ l, mE] Ω E} [IsMarkovKernel κ]
    (hκ : ∀ u, ∀ᵐ ω ∂μ, charFun (κ ω) u = exp (⟪B ω, u⟫ * I - Q u ω / 2)) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l κ :=
  stableTendsto_of_normTruncation hXm ha hmax hκ fun u _ hY hYm =>
    tendsto_integral_mul_cexp_of_bounded (B := fun ω => ⟪B ω, u⟫)
      (fun n j => (stronglyMeasurable_normTruncation (hXm n j) a).inner stronglyMeasurable_const)
      (by positivity) (abs_inner_normTruncation_le ha u) (max_inner_normTruncation hmax u)
      (hBm.inner stronglyMeasurable_const) (hQm u) (compensator_inner_normTruncation hXm ha hB u) (hQ u)
      hY hYm

/-- **Stable central limit theorem for adapted arrays, realized variance.** As
`stableTendsto_of_condVar`, but with the realized sums of squares `∑ ⟪X, u⟫² → Q u`, provided that
the truncated conditional means satisfy `∑ ‖E[X 1{‖X‖ ≤ a} | ℱ]‖² → 0`. -/
theorem stableTendsto_of_sum_sq [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (ha : 0 < a)
    (hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0))
    {B : Ω → E} (hBm : StronglyMeasurable[limitSigmaAlgebra ℱ l] B) {Q : E → Ω → ℝ}
    (hQm : ∀ u, StronglyMeasurable[limitSigmaAlgebra ℱ l] (Q u))
    (hB : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n),
      (μ[normTruncation a (X n j) | ℱ n j]) ω) l B)
    (hB2 : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n),
      ‖(μ[normTruncation a (X n j) | ℱ n j]) ω‖ ^ 2) l 0)
    (hQ : ∀ u, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), ⟪X n j ω, u⟫ ^ 2) l (Q u))
    {κ : Kernel[limitSigmaAlgebra ℱ l, mE] Ω E} [IsMarkovKernel κ]
    (hκ : ∀ u, ∀ᵐ ω ∂μ, charFun (κ ω) u = exp (⟪B ω, u⟫ * I - Q u ω / 2)) :
    StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l κ := by
  refine stableTendsto_of_normTruncation hXm ha hmax hκ fun u _ hY hYm =>
    tendsto_integral_mul_cexp_of_bounded_of_sum_sq (B := fun ω => ⟪B ω, u⟫)
      (fun n j => (stronglyMeasurable_normTruncation (hXm n j) a).inner stronglyMeasurable_const)
      (by positivity) (abs_inner_normTruncation_le ha u) (max_inner_normTruncation hmax u)
      (hBm.inner stronglyMeasurable_const) (hQm u) (compensator_inner_normTruncation hXm ha hB u) ?_ ?_
      hY hYm
  · have h1 := hB2.const_mul (‖u‖ ^ 2)
    simp only [Pi.zero_apply, mul_zero] at h1
    refine tendstoInMeasure_zero_of_le h1 (Eventually.of_forall fun n => ?_)
    filter_upwards [ae_condExp_inner_normTruncation (μ := μ) (ℱ := ℱ) hXm ha u n] with ω hω
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hω, ← sq_abs, ← mul_pow, mul_comm]
    gcongr
    exact abs_real_inner_le_norm _ _
  · have h1 : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), ⟪normTruncation a (X n j) ω, u⟫ ^ 2 -
        ∑ j ∈ Finset.range (K n), ⟪X n j ω, u⟫ ^ 2) l 0 :=
      tendstoInMeasure_zero_of_eq_zero_off (hmax a ha) fun n ω hω => by
        rw [sub_eq_zero]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [normTruncation_of_le (not_lt.1 fun h' => hω ⟨j, Finset.mem_range.1 hj, h'⟩)]
    simpa using h1.add (hQ u)

end Vector

end MartingaleLimit
