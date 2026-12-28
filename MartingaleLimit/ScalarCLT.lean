/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Conditioning
import MartingaleLimit.Domination
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Probability.CondVar

/-!
# Characteristic functions of martingale arrays with a random limit variance

For an array of square-integrable martingale differences `X n j` whose conditional variances
`∑_{j < K n} E[X n j ^ 2 | ℱ n j]` converge in probability to a random `Q`, and which satisfies the
conditional Lindeberg condition, `E[Y exp (i ∑ X)] → E[Y exp (-Q / 2)]` for every integrable `Y`
that is measurable for the limit σ-field.

## Main statements

* `ae_norm_condExp_cexp_sub_le`: the conditional second-order Taylor expansion.
* `tendstoInMeasure_condProd_cexp`: the product of conditional characteristic functions converges
  to `exp (-Q / 2)`.
* `tendsto_integral_mul_cexp_of_condLindeberg`: the limit theorem above.

The Taylor bounds in the first section are taken from `lean-empirical-process`
(`EmpiricalProcess.Probability.LindebergFeller`, same author and license), so that this library
depends on Mathlib only.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open Complex (I exp ofReal_mul)
open scoped ENNReal NNReal

namespace MartingaleLimit

section Deterministic

/-- `‖∏ aᵢ − ∏ bᵢ‖ ≤ ∑ ‖aᵢ − bᵢ‖` for elements of norm at most one of a normed commutative
ring. -/
theorem norm_prod_sub_prod_le_sum_of_norm_le_one {R ι : Type*} [NormedCommRing R]
    [NormOneClass R] (s : Finset ι) {a b : ι → R}
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ha' := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hpb : ‖∏ i ∈ s, b i‖ ≤ 1 :=
      (Finset.norm_prod_le _ _).trans (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hb')
    have hdecomp : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [hdecomp]
    calc _ ≤ ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ + ‖(a j - b j) * ∏ i ∈ s, b i‖ :=
          norm_add_le _ _
      _ ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr
          · exact ha j (Finset.mem_insert_self j s)
          · exact ih ha' hb'
      _ = _ := by ring

/-- Third-order Taylor bound for `x ↦ e^{ix}` on `[-1, 1]`:
`|e^{ix} − 1 − ix + x²/2| ≤ |x|³`. -/
theorem norm_cexp_mul_I_sub_taylor_le_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ |x| ^ 3 := by
  have hn : ‖(x : ℂ) * I‖ = |x| := by simp
  have h := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hn]; exact hx) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ Finset.range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + x * I - (x : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    simp only [Nat.factorial, Nat.succ_eq_add_one]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsum, hn] at h
  have heq : exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2 =
      exp (x * I) - (1 + x * I - (x : ℂ) ^ 2 / 2) := by ring
  rw [heq]
  refine h.trans ?_
  have h3 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  norm_num
  nlinarith

/-- Uniform second-order bound: `|e^{ix} − 1 − ix + x²/2| ≤ 4 x²` for every real `x`. -/
theorem norm_cexp_mul_I_sub_taylor_le_four_mul_sq (x : ℝ) :
    ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤ 4 * x ^ 2 := by
  rcases le_or_gt |x| 1 with hx | hx
  · refine (norm_cexp_mul_I_sub_taylor_le_of_abs_le_one hx).trans ?_
    have h0 : 0 ≤ |x| := abs_nonneg x
    have : |x| ^ 3 ≤ |x| ^ 2 := by nlinarith [sq_nonneg |x|]
    rw [sq_abs] at this
    nlinarith [sq_nonneg x]
  · have hx2 : 1 < x ^ 2 := by
      rw [← sq_abs]; nlinarith
    calc ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖
        ≤ ‖exp (x * I)‖ + ‖(1 : ℂ)‖ + ‖(x : ℂ) * I‖ + ‖(x : ℂ) ^ 2 / 2‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact norm_sub_le _ _
      _ = 1 + 1 + |x| + x ^ 2 / 2 := by
          rw [Complex.norm_exp_ofReal_mul_I]
          simp [norm_pow]
      _ ≤ 4 * x ^ 2 := by
          have : |x| ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
          linarith

/-- The pointwise Lindeberg bound: for `0 ≤ ε ≤ 1`,
`|e^{ix} − 1 − ix + x²/2| ≤ ε x² + 4 x² 1{|x| > ε}`. -/
theorem norm_cexp_mul_I_sub_taylor_le_lindeberg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : ℝ) :
    ‖exp (x * I) - 1 - x * I + (x : ℂ) ^ 2 / 2‖ ≤
      ε * x ^ 2 + 4 * {y : ℝ | ε < |y|}.indicator (fun y => y ^ 2) x := by
  by_cases hx : ε < |x|
  · rw [indicator_of_mem (by exact hx)]
    have := norm_cexp_mul_I_sub_taylor_le_four_mul_sq x
    nlinarith [sq_nonneg x]
  · rw [indicator_of_notMem (by exact hx)]
    push Not at hx
    refine (norm_cexp_mul_I_sub_taylor_le_of_abs_le_one (hx.trans hε1)).trans ?_
    have h0 : 0 ≤ |x| := abs_nonneg x
    have : |x| ^ 3 ≤ ε * |x| ^ 2 := by
      have : |x| ^ 3 = |x| * |x| ^ 2 := by ring
      rw [this]; gcongr
    rw [sq_abs] at this
    linarith

/-- `|e^{-x} - 1 + x| ≤ x² / 2` for `x ≥ 0`. -/
theorem abs_exp_neg_sub_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1 + x| ≤ x ^ 2 / 2 := by
  have h1 := Real.add_one_le_exp (-x)
  have h2 := Real.quadratic_le_exp_of_nonneg hx
  have h3 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos x) (by nlinarith [sq_nonneg (x - 1)])]
    refine le_trans ?_ h2
    rw [inv_le_iff_one_le_mul₀ (by nlinarith [sq_nonneg (x - 1)])]
    nlinarith [sq_nonneg (x ^ 2)]
  rw [abs_le]
  constructor <;> linarith [sq_nonneg x]

/-- If the factors `g j` agree with `1 - v j / 2` up to `δ v j + 4 L j`, and `v j ≤ δ² + L j`, then
their product agrees with `exp (-∑ v / 2)`. -/
theorem norm_prod_sub_exp_le {g : ℕ → ℂ} {v L : ℕ → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hg : ∀ j, ‖g j‖ ≤ 1) (hv : ∀ j, 0 ≤ v j) (hL : ∀ j, 0 ≤ L j)
    (hvL : ∀ j, v j ≤ δ ^ 2 + L j)
    (h : ∀ j, ‖g j - 1 + (v j : ℂ) / 2‖ ≤ δ * v j + 4 * L j) (K : ℕ) :
    ‖∏ j ∈ Finset.range K, g j - exp (-((∑ j ∈ Finset.range K, v j : ℝ) : ℂ) / 2)‖ ≤
      δ * (2 * ∑ j ∈ Finset.range K, v j) + (4 * ∑ j ∈ Finset.range K, L j +
        (∑ j ∈ Finset.range K, L j) * ∑ j ∈ Finset.range K, v j) := by
  have e1 : exp (-((∑ j ∈ Finset.range K, v j : ℝ) : ℂ) / 2) =
      ∏ j ∈ Finset.range K, ((Real.exp (-(v j / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_prod, ← Real.exp_sum, Complex.ofReal_exp]
    congr 1
    push_cast
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
  set S := ∑ j ∈ Finset.range K, L j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => hL j
  have hterm : ∀ j ∈ Finset.range K, ‖g j - ((Real.exp (-(v j / 2)) : ℝ) : ℂ)‖ ≤
      δ * (2 * v j) + (4 * L j + S * v j) := fun j hj => by
    have h1 : ‖((Real.exp (-(v j / 2)) - 1 + v j / 2 : ℝ) : ℂ)‖ ≤ (v j / 2) ^ 2 / 2 := by
      rw [Complex.norm_real]
      exact abs_exp_neg_sub_one_add_le (by linarith [hv j])
    have h2 : g j - ((Real.exp (-(v j / 2)) : ℝ) : ℂ) = (g j - 1 + (v j : ℂ) / 2) -
        ((Real.exp (-(v j / 2)) - 1 + v j / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h2]
    refine (norm_sub_le _ _).trans ((add_le_add (h j) h1).trans ?_)
    have h3 : L j ≤ S := Finset.single_le_sum (fun j _ => hL j) hj
    have h4 : v j * v j ≤ v j * (δ + S) :=
      mul_le_mul_of_nonneg_left ((hvL j).trans (by nlinarith)) (hv j)
    nlinarith [mul_nonneg hδ0 (hv j), mul_nonneg hS0 (hv j)]
  rw [e1]
  refine (norm_prod_sub_prod_le_sum_of_norm_le_one _ (fun j _ => hg j) fun j _ => ?_).trans
    ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (by linarith [hv j])
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hS]

end Deterministic

section CondExp

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Conditional second-order Taylor expansion** of the characteristic function of a centered
square-integrable variable, with a Lindeberg remainder. -/
theorem ae_norm_condExp_cexp_sub_le (hm : m ≤ mΩ) {W : Ω → ℝ} (hW : MemLp W 2 μ)
    (hW0 : μ[W | m] =ᵐ[μ] 0) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ᵐ ω ∂μ, ‖(μ[fun ω => exp (W ω * I) | m]) ω - 1 +
        (((μ[fun ω => W ω ^ 2 | m]) ω : ℝ) : ℂ) / 2‖ ≤
      δ * (μ[fun ω => W ω ^ 2 | m]) ω +
        4 * (μ[{ω | δ < |W ω|}.indicator fun ω => W ω ^ 2 | m]) ω := by
  have hWi : Integrable W μ := hW.integrable one_le_two
  have hW2 : Integrable (fun ω => W ω ^ 2) μ := hW.integrable_sq
  have hWm : AEMeasurable W μ := hW.aestronglyMeasurable.aemeasurable
  have hs : NullMeasurableSet {ω | δ < |W ω|} μ :=
    nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable hWm)
  have hWs : Integrable ({ω | δ < |W ω|}.indicator fun ω => W ω ^ 2) μ := hW2.indicator₀ hs
  let T₁ : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight I
  let T₂ : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (1 / 2 : ℂ)
  have hT₁ : ∀ x : ℝ, T₁ x = x * I := fun x => by simp [T₁]
  have hT₂ : ∀ x : ℝ, T₂ x = (x : ℂ) / 2 := fun x => by simp [T₂, div_eq_mul_inv]
  have hA : Integrable (fun ω => exp (W ω * I)) μ := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => by
      rw [Complex.norm_exp_ofReal_mul_I])
    exact ((by fun_prop : Measurable fun x : ℝ => exp (x * I)).comp_aemeasurable
      hWm).aestronglyMeasurable
  have hB : Integrable (T₁ ∘ W) μ := T₁.integrable_comp hWi
  have hC : Integrable (T₂ ∘ fun ω => W ω ^ 2) μ := T₂.integrable_comp hW2
  set r : Ω → ℂ := (((fun ω => exp (W ω * I)) - fun _ => 1) - T₁ ∘ W) + T₂ ∘ fun ω => W ω ^ 2
    with hr
  have hAc := hA.sub (integrable_const (1 : ℂ))
  have hri : Integrable r μ := (hAc.sub hB).add hC
  have hrb : ∀ ω, ‖r ω‖ ≤ δ * W ω ^ 2 + 4 * {ω | δ < |W ω|}.indicator (fun ω => W ω ^ 2) ω :=
    fun ω => by
      have h := norm_cexp_mul_I_sub_taylor_le_lindeberg hδ0 hδ1 (W ω)
      simp only [hr, Pi.add_apply, Pi.sub_apply, Function.comp_apply, hT₁, hT₂]
      push_cast
      exact h
  have e1 := condExp_add (hAc.sub hB) hC m
  have e2 := condExp_sub hAc hB m
  have e3 := condExp_sub hA (integrable_const (1 : ℂ)) m
  rw [condExp_const hm] at e3
  have e4 := T₁.comp_condExp_comm (m := m) hWi
  have e5 := T₂.comp_condExp_comm (m := m) hW2
  have b1 : ∀ᵐ ω ∂μ, (μ[fun ω => ‖r ω‖ | m]) ω ≤ (μ[(δ • fun ω => W ω ^ 2) +
      (4 : ℝ) • ({ω | δ < |W ω|}.indicator fun ω => W ω ^ 2) | m]) ω :=
    condExp_mono hri.norm ((hW2.smul δ).add (hWs.smul 4)) (ae_of_all _ hrb)
  have b2 := condExp_add (hW2.smul δ) (hWs.smul (4 : ℝ)) m
  have b3 := condExp_smul (μ := μ) (m := m) δ fun ω => W ω ^ 2
  have b4 := condExp_smul (μ := μ) (m := m) (4 : ℝ) ({ω | δ < |W ω|}.indicator fun ω => W ω ^ 2)
  filter_upwards [e1, e2, e3, e4, e5, b1, b2, b3, b4, hW0, norm_condExp_le (μ := μ) (m := m) r]
    with ω e1 e2 e3 e4 e5 b1 b2 b3 b4 h0 hn
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Pi.zero_apply] at e1 e2 e3 e4 e5 b2 b3 b4 h0
  rw [e2, e3, ← e4, ← e5, h0, hT₁, hT₂] at e1
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at e1
  rw [← e1, ← b3, ← b4, ← b2]
  exact hn.trans b1

/-- The conditional second moment is at most `δ²` plus the conditional Lindeberg term. -/
theorem ae_condExp_sq_le (hm : m ≤ mΩ) {W : Ω → ℝ} (hW : MemLp W 2 μ) (δ : ℝ) :
    ∀ᵐ ω ∂μ, (μ[fun ω => W ω ^ 2 | m]) ω ≤
      δ ^ 2 + (μ[{ω | δ < |W ω|}.indicator fun ω => W ω ^ 2 | m]) ω := by
  have hW2 : Integrable (fun ω => W ω ^ 2) μ := hW.integrable_sq
  have hs : NullMeasurableSet {ω | δ < |W ω|} μ :=
    nullMeasurableSet_lt aemeasurable_const
      (continuous_abs.measurable.comp_aemeasurable hW.aestronglyMeasurable.aemeasurable)
  have hWs : Integrable ({ω | δ < |W ω|}.indicator fun ω => W ω ^ 2) μ := hW2.indicator₀ hs
  have h1 : ∀ᵐ ω ∂μ, (μ[fun ω => W ω ^ 2 | m]) ω ≤
      (μ[(fun _ => δ ^ 2) + ({ω | δ < |W ω|}.indicator fun ω => W ω ^ 2) | m]) ω :=
    condExp_mono hW2 ((integrable_const _).add hWs) (ae_of_all _ fun ω => by
      simp only [Pi.add_apply, indicator_apply, mem_ofPred_eq]
      split_ifs with h
      · nlinarith [sq_nonneg δ]
      · rw [add_zero, ← sq_abs]
        gcongr
        exact not_lt.1 h)
  have h2 := condExp_add (integrable_const (δ ^ 2)) hWs m
  rw [condExp_const hm] at h2
  filter_upwards [h1, h2] with ω h1 h2
  rw [h2] at h1
  exact h1

end CondExp

section Array

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X : ι → ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- If `‖f n‖ ≤ δ V n + U δ n` for all small `δ`, with `V` bounded in measure and `U δ → 0` in
measure, then `f → 0` in measure. -/
theorem tendstoInMeasure_zero_of_forall_le [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    {f : ι → Ω → E} {V : ι → Ω → ℝ} {U : ℝ → ι → Ω → ℝ} (hV : BoundedAboveInMeasure μ V l)
    (hU : ∀ δ, 0 < δ → δ ≤ 1 → TendstoInMeasure μ (U δ) l 0)
    (h : ∀ δ, 0 < δ → δ ≤ 1 → ∀ n, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ δ * V n ω + U δ n ω) :
    TendstoInMeasure μ f l 0 := by
  have key : TendstoInMeasure μ (fun n ω => ‖f n ω‖) l 0 := by
    rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_of_all _ fun ω => norm_nonneg _]
    intro ε hε η hη
    obtain ⟨M, hM, h1⟩ := hV (η / 2) (by positivity)
    set δ : ℝ := min 1 (ε / (2 * (M + 1))) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδM : δ * M ≤ ε / 2 := by
      calc δ * M ≤ ε / (2 * (M + 1)) * (M + 1) := by
            gcongr
            · exact min_le_right _ _
            · linarith
        _ = ε / 2 := by field_simp
    have h2 := hU δ hδ0 (min_le_left _ _)
    rw [tendstoInMeasure_iff_measureReal_norm] at h2
    filter_upwards [h1, (h2 (ε / 2) (by positivity)).eventually_le_const
      (show 0 < η / 2 by positivity)] with n h3 h4
    calc μ.real {ω | ε ≤ ‖f n ω‖}
        ≤ μ.real ({ω | M < V n ω} ∪ {ω | ε / 2 ≤ ‖U δ n ω - (0 : Ω → ℝ) ω‖}) := by
          refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
          filter_upwards [h δ hδ0 (min_le_left _ _) n] with ω h5 (h6 : ε ≤ ‖f n ω‖)
          by_contra hcon
          obtain ⟨h7, h8⟩ := not_or.1 hcon
          have h7' : V n ω ≤ M := not_lt.1 h7
          have h8' : ‖U δ n ω - (0 : Ω → ℝ) ω‖ < ε / 2 := not_le.1 h8
          rw [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h8'
          have := mul_le_mul_of_nonneg_left h7' hδ0.le
          linarith [(abs_lt.1 h8').2]
      _ ≤ η / 2 + η / 2 := (measureReal_union_le _ _).trans (add_le_add h3 h4)
      _ = η := by ring
  exact tendstoInMeasure_zero_of_le key (Eventually.of_forall fun n => ae_of_all _ fun ω => le_rfl)

/-- The **conditional Lindeberg condition** for an array:
`∑_{j < K n} E[X n j ^ 2 1{|X n j| > δ} | ℱ n j] → 0` in probability for every `δ > 0`. Use it
for square-integrable arrays only: Mathlib's conditional expectation of a non-integrable function is zero, so
the condition says nothing about such summands. -/
def CondLindeberg (X : ι → ℕ → Ω → ℝ) (ℱ : ι → Filtration ℕ mΩ) (K : ι → ℕ) (μ : Measure Ω)
    (l : Filter ι) : Prop :=
  ∀ δ > 0, TendstoInMeasure μ (fun n => compensator
    (fun j => {ω | δ < |X n j ω|}.indicator fun ω => X n j ω ^ 2) (ℱ n) μ (K n)) l 0

omit [IsProbabilityMeasure μ] in
theorem integrable_indicator_sq {W : Ω → ℝ} (hW : MemLp W 2 μ) (δ : ℝ) :
    Integrable ({ω | δ < |W ω|}.indicator fun ω => W ω ^ 2) μ :=
  hW.integrable_sq.indicator₀ (nullMeasurableSet_lt aemeasurable_const
    (continuous_abs.measurable.comp_aemeasurable hW.aestronglyMeasurable.aemeasurable))

/-- Under the conditional Lindeberg condition, the largest summand vanishes in probability. -/
theorem CondLindeberg.tendsto_max (h : CondLindeberg X ℱ K μ l) (hX : ∀ n j, MemLp (X n j) 2 μ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < |X n j ω|}) l (𝓝 0) := by
  have h0 : ∀ n j ω, 0 ≤ {ω | ε < |X n j ω|}.indicator (fun ω => X n j ω ^ 2) ω :=
    fun n j ω => indicator_nonneg (fun ω _ => sq_nonneg _) ω
  have h1 := tendstoInMeasure_sum_of_compensator (fun n j => integrable_indicator_sq (hX n j) ε)
    h0 (h ε hε)
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_of_all _ fun ω =>
    Finset.sum_nonneg fun j _ => h0 n j ω] at h1
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [h1 (ε ^ 2) (by positivity) (η / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine lt_of_le_of_lt ((measureReal_mono ?_).trans hn) (by linarith)
  rintro ω ⟨j, hj, hjω⟩
  change ε ^ 2 ≤ _
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => h0 n j ω) (Finset.mem_range.2 hj))
  rw [indicator_of_mem (show ω ∈ {ω | ε < |X n j ω|} from hjω), ← sq_abs (X n j ω)]
  gcongr

omit [IsProbabilityMeasure μ] in
/-- If the largest summand vanishes in probability, then every fixed factor `exp (i X n j)` is
negligible. -/
theorem fixedIndexNegligible_cexp [IsFiniteMeasure μ]
    (h : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < |X n j ω|}) l (𝓝 0)) :
    FixedIndexNegligible (fun n j ω => exp (X n j ω * I)) K μ l := by
  intro j
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (h (ε / 2) (by positivity))
  intro ω (hω : ε ≤ ‖(if j < K n then exp (X n j ω * I) - 1 else 0) - (0 : Ω → ℂ) ω‖)
  rw [Pi.zero_apply, sub_zero] at hω
  split_ifs at hω with hj
  · refine ⟨j, hj, ?_⟩
    have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := X n j ω)
    rw [mul_comm, Real.norm_eq_abs] at this
    linarith
  · rw [norm_zero] at hω
    linarith

/-- Under the conditional Lindeberg condition, the product of the conditional characteristic
functions of martingale differences converges to `exp (-Q / 2)`, where `Q` is the limit of the
conditional variances. -/
theorem tendstoInMeasure_condProd_cexp (hX2 : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ l) {Q : Ω → ℝ}
    (hQm : AEMeasurable Q μ)
    (hQ : TendstoInMeasure μ
      (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) l Q) :
    TendstoInMeasure μ (fun n => condProd (fun j ω => exp (X n j ω * I)) (ℱ n) μ (K n)) l
      (fun ω => exp (-(Q ω : ℂ) / 2)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact fun _ _ => tendsto_bot
  set V : ι → Ω → ℝ := fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n) with hV
  set L : ℝ → ι → Ω → ℝ := fun δ n => compensator
    (fun j => {ω | δ < |X n j ω|}.indicator fun ω => X n j ω ^ 2) (ℱ n) μ (K n) with hLdef
  have hV0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω := fun n => ae_compensator_nonneg (fun _ _ => sq_nonneg _) _
  have hL0 : ∀ δ n, ∀ᵐ ω ∂μ, 0 ≤ L δ n ω := fun δ n =>
    ae_compensator_nonneg (fun j ω => indicator_nonneg (fun ω _ => sq_nonneg _) ω) _
  have hVb : BoundedAboveInMeasure μ V l := hQ.boundedAbove hQm
  have hVb2 : BoundedAboveInMeasure μ (fun n ω => 2 * V n ω) l :=
    (hQ.const_mul 2).boundedAbove (hQm.const_mul 2)
  have h1 : TendstoInMeasure μ (fun n ω =>
      condProd (fun j ω => exp (X n j ω * I)) (ℱ n) μ (K n) ω - exp (-(V n ω : ℂ) / 2)) l 0 := by
    refine tendstoInMeasure_zero_of_forall_le (U := fun δ n ω => 4 * L δ n ω + L δ n ω * V n ω)
      hVb2 (fun δ hδ _ => ?_) fun δ hδ0 hδ1 n => ?_
    · have := ((hL δ hδ).const_mul 4).add
        (tendstoInMeasure_mul_of_boundedAbove (hL0 δ) hV0 (hL δ hδ) hVb)
      simpa [Pi.zero_def] using this
    · have hge : ∀ᵐ ω ∂μ, ∀ j, ‖(μ[fun ω => exp (X n j ω * I) | ℱ n j]) ω‖ ≤ 1 :=
        ae_all_iff.2 fun j => ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ fun ω => by
          rw [Complex.norm_exp_ofReal_mul_I])
      filter_upwards [hge,
        ae_condExp_nonneg (μ := μ) (ℱ := ℱ n) (Z := fun j ω => X n j ω ^ 2)
          fun _ _ => sq_nonneg _,
        ae_condExp_nonneg (μ := μ) (ℱ := ℱ n)
          (Z := fun j => {ω | δ < |X n j ω|}.indicator fun ω => X n j ω ^ 2)
          fun j ω => indicator_nonneg (fun ω _ => sq_nonneg _) ω,
        ae_all_iff.2 fun j => ae_condExp_sq_le ((ℱ n).le j) (hX2 n j) δ,
        ae_all_iff.2 fun j => ae_norm_condExp_cexp_sub_le ((ℱ n).le j) (hX2 n j) (hmd n j)
          hδ0.le hδ1] with ω a1 a2 a3 a4 a5
      exact norm_prod_sub_exp_le hδ0.le hδ1 a1 a2 a3 a4 a5 (K n)
  have h2 : TendstoInMeasure μ (fun n ω => exp (-(V n ω : ℂ) / 2)) l
      (fun ω => exp (-(Q ω : ℂ) / 2)) := by
    have hQ0 : ∀ᵐ ω ∂μ, 0 ≤ Q ω :=
      ae_nonneg_of_tendstoInMeasure hQ (Eventually.of_forall hV0)
    refine hQ.lipschitz_comp (Φ := fun x : ℝ => exp (-(x : ℂ) / 2)) (C := 1) (s := Ici 0)
      ?_ (Eventually.of_forall hV0) hQ0
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have e : ∀ z : ℝ, exp (-(z : ℂ) / 2) = ((Real.exp (-(z / 2)) : ℝ) : ℂ) := fun z => by
      push_cast; congr 1; ring
    rw [e, e, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      Real.dist_eq, NNReal.coe_one, one_mul]
    have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        |Real.exp (-(a / 2)) - Real.exp (-(b / 2))| ≤ |a - b| := fun a b ha hab => by
      have h4 : Real.exp (-(b / 2)) = Real.exp (-(a / 2)) * Real.exp (-((b - a) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h5 := Real.add_one_le_exp (-((b - a) / 2))
      have h6 : Real.exp (-(a / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h7 : Real.exp (-((b - a) / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [abs_of_nonneg, abs_of_nonpos (by linarith), h4]
      · nlinarith [Real.exp_pos (-(a / 2))]
      · rw [h4]; nlinarith [Real.exp_pos (-(a / 2))]
    rcases le_total x y with h | h
    · exact key x y hx h
    · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x hy h
  simpa using h1.add h2

/-- **Characteristic function form of the martingale central limit theorem with a random limit
variance.** Let `X n j` be square-integrable martingale differences that satisfy the conditional
Lindeberg condition, with `∑ E[X n j ^ 2 | ℱ n j] → Q` in probability and `Q` measurable for the
limit σ-field. Then `E[Y exp (i ∑ X)] → E[Y exp (-Q / 2)]` for every integrable `Y` that is
measurable for the limit σ-field. -/
theorem tendsto_integral_mul_cexp_of_condLindeberg
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX2 : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ l) {Q : Ω → ℝ}
    (hQm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Q)
    (hQ : TendstoInMeasure μ
      (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) l Q)
    {Y : Ω → ℂ} (hY : Integrable Y μ) (hYm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Y) :
    Tendsto (fun n => ∫ ω, Y ω * exp ((∑ j ∈ Finset.range (K n), X n j ω : ℝ) * I) ∂μ) l
      (𝓝 (∫ ω, Y ω * exp (-(Q ω : ℂ) / 2) ∂μ)) := by
  have hcont : Continuous fun x : ℝ => exp (x * I) := by fun_prop
  have hcont2 : Continuous fun x : ℝ => exp (-(x : ℂ) / 2) := by fun_prop
  have key := tendsto_integral_mul_prod_of_condExp (μ := μ) (l := l) (ℱ := ℱ) (K := K)
    (ξ := fun n j ω => exp (X n j ω * I)) (φ := fun ω => exp (-(Q ω : ℂ) / 2))
    (fun n j => hcont.comp_stronglyMeasurable (hXm n j))
    (fun n j ω => by rw [Complex.norm_exp_ofReal_mul_I])
    (fixedIndexNegligible_cexp fun ε hε => hL.tendsto_max hX2 hε)
    (hcont2.comp_stronglyMeasurable hQm) (ae_of_all _ fun ω => Complex.exp_ne_zero _)
    (tendstoInMeasure_condProd_cexp hX2 hmd hL
      (hQm.mono limitSigmaAlgebra_le).measurable.aemeasurable hQ) hY hYm
  refine key.congr fun n => integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]

end Array

end MartingaleLimit
