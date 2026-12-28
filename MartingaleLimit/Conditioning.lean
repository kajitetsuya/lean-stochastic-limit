/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.WeakSigma
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# The principle of conditioning, in stable form

Let `ξ n 0, ξ n 1, …` be complex random variables of modulus at most one, adapted to a filtration
`ℱ n` (with `ξ n j` measurable for `ℱ n (j + 1)`). For limit theorems, `ξ n j = exp (i t X n j)`.
The principle of conditioning says that the product of conditional expectations
`∏_{j < K n} E[ξ n j | ℱ n j]` determines the limit of `E ∏_{j < K n} ξ n j`, as it does for
independent variables.

The classical form (Jakubowski (1986), *Ann. Probab.* 14, 902–915) has a constant nonzero limit
`φ`. Here the limit `φ` is random, and the conclusion is stable convergence:
`E[Y ∏_{j < K n} ξ n j] → E[Y φ]` for every integrable `Y` that is measurable for the limit σ-field
`limitSigmaAlgebra ℱ l`. No martingale, moment, or Gaussian assumption is involved, so the result applies
to Gaussian mixtures, to stable laws, and to infinitely divisible limits alike.

## Main statements

* `tendsto_integral_mul_prod_of_condExp`: the stable principle of conditioning, along any filter.
* `tendsto_integral_mul_prod_of_condExp_of_le`: the same for every integrable `Y`, when the rows are
  eventually measurable for the limit σ-field, as under nesting.
* `tendsto_integral_prod_of_condExp_const`: a constant limit, with rows on different probability
  spaces, no relation between the filtrations, and no negligibility condition.

## Proof

For `0 < c < 1`, stop the row before the product of conditional expectations drops to `c` in
modulus. The ratio of the two stopped products is a martingale bounded by `1 / c`
(`ratioMartingale`). It has mean one, and by asymptotic negligibility and orthogonality it converges
weakly to one on the limit σ-field. Hence it can be replaced by one when tested against
`Y φ 1{2c < |φ|}`. Finally let `c → 0`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The product `∏_{j < k} E[ξ j | ℱ j]` of conditional expectations given the past. -/
noncomputable def condProd (ξ : ℕ → Ω → ℂ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (k : ℕ)
    (ω : Ω) : ℂ :=
  ∏ j ∈ Finset.range k, (μ[ξ j | ℱ j]) ω

/-- The event that the products of conditional expectations up to time `k + 1` have all stayed
above `c` in modulus. It belongs to `ℱ k`. -/
def condProdAboveSet (ξ : ℕ → Ω → ℂ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (c : ℝ) (k : ℕ) : Set Ω :=
  {ω | ∀ j ≤ k, c < ‖condProd ξ ℱ μ (j + 1) ω‖}

/-- The predictable multiplier of the ratio martingale. -/
noncomputable def productRatio (ξ : ℕ → Ω → ℂ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (c : ℝ) (k : ℕ) :
    Ω → ℂ :=
  (condProdAboveSet ξ ℱ μ c k).indicator
    fun ω => (∏ j ∈ Finset.range k, ξ j ω) / condProd ξ ℱ μ (k + 1) ω

/-- The ratio of `∏ ξ j` and `∏ E[ξ j | ℱ j]`, stopped before the denominator drops to `c` in
modulus, written as one plus a martingale transform. -/
noncomputable def ratioMartingale (ξ : ℕ → Ω → ℂ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (c : ℝ) (k : ℕ)
    (ω : Ω) : ℂ :=
  1 + ∑ j ∈ Finset.range k, productRatio ξ ℱ μ c j ω * (ξ j ω - (μ[ξ j | ℱ j]) ω)

variable {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {ξ : ℕ → Ω → ℂ} {c : ℝ}

theorem condProd_succ (k : ℕ) (ω : Ω) :
    condProd ξ ℱ μ (k + 1) ω = condProd ξ ℱ μ k ω * (μ[ξ k | ℱ k]) ω :=
  Finset.prod_range_succ _ _

theorem stronglyMeasurable_condProd {k i : ℕ} (h : k ≤ i + 1) :
    StronglyMeasurable[ℱ i] (condProd ξ ℱ μ k) :=
  Finset.stronglyMeasurable_fun_prod _ fun _ hj =>
    stronglyMeasurable_condExp.mono (ℱ.mono (by have := Finset.mem_range.1 hj; omega))

theorem measurableSet_condProdAboveSet (k : ℕ) : MeasurableSet[ℱ k] (condProdAboveSet ξ ℱ μ c k) := by
  have : condProdAboveSet ξ ℱ μ c k = ⋂ j ∈ Finset.range (k + 1), {ω | c < ‖condProd ξ ℱ μ (j + 1) ω‖} := by
    ext ω; simp [condProdAboveSet]
  rw [this]
  refine @Finset.measurableSet_biInter _ _ (ℱ k) _ (Finset.range (k + 1)) fun j hj => ?_
  exact (stronglyMeasurable_condProd (by have := Finset.mem_range.1 hj; omega)).norm.measurable
    measurableSet_Ioi

theorem stronglyMeasurable_prod (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j)) (k : ℕ) :
    StronglyMeasurable[ℱ k] fun ω => ∏ j ∈ Finset.range k, ξ j ω :=
  Finset.stronglyMeasurable_fun_prod _ fun j hj => (hξ j).mono (ℱ.mono (Finset.mem_range.1 hj))

theorem stronglyMeasurable_productRatio (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (productRatio ξ ℱ μ c k) :=
  ((stronglyMeasurable_prod hξ k).div
    (stronglyMeasurable_condProd le_rfl)).indicator (measurableSet_condProdAboveSet k)

theorem norm_prod_le_one {f : ℕ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) (s : Finset ℕ) :
    ‖∏ j ∈ s, f j‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hf j

theorem norm_productRatio_le (hc : 0 < c) (hb : ∀ j ω, ‖ξ j ω‖ ≤ 1) (k : ℕ) (ω : Ω) :
    ‖productRatio ξ ℱ μ c k ω‖ ≤ 1 / c := by
  unfold productRatio
  by_cases h : ω ∈ condProdAboveSet ξ ℱ μ c k
  · rw [indicator_of_mem h, norm_div]
    exact div_le_div₀ zero_le_one (norm_prod_le_one (fun j => hb j ω) _) hc (h k le_rfl).le
  · rw [indicator_of_notMem h, norm_zero]
    positivity

/-- On the event that the denominator has stayed above `c`, the ratio martingale is the ratio. -/
theorem ratioMartingale_eq (hc : 0 < c) (k : ℕ) (ω : Ω) (h : ∀ j < k, c < ‖condProd ξ ℱ μ (j + 1) ω‖) :
    ratioMartingale ξ ℱ μ c k ω = (∏ j ∈ Finset.range k, ξ j ω) / condProd ξ ℱ μ k ω := by
  induction k with
  | zero => simp [ratioMartingale, condProd]
  | succ k ih =>
    have hk : ω ∈ condProdAboveSet ξ ℱ μ c k := fun j hj => h j (Nat.lt_succ_of_le hj)
    have ih' := ih fun j hj => h j (hj.trans (Nat.lt_succ_self k))
    have hne : condProd ξ ℱ μ (k + 1) ω ≠ 0 := norm_pos_iff.1 (hc.trans (h k (Nat.lt_succ_self k)))
    rw [condProd_succ] at hne
    have h1 := left_ne_zero_of_mul hne
    have h2 := right_ne_zero_of_mul hne
    rw [ratioMartingale, Finset.sum_range_succ, ← add_assoc, ← ratioMartingale, ih', productRatio,
      indicator_of_mem hk, Finset.prod_range_succ, condProd_succ]
    field_simp
    ring

theorem norm_ratioMartingale_le (hc : 0 < c) (hc1 : c ≤ 1) (hb : ∀ j ω, ‖ξ j ω‖ ≤ 1) (k : ℕ) (ω : Ω) :
    ‖ratioMartingale ξ ℱ μ c k ω‖ ≤ 1 / c := by
  induction k with
  | zero => simpa [ratioMartingale] using (one_le_inv₀ hc).2 hc1
  | succ k ih =>
    by_cases hk : ω ∈ condProdAboveSet ξ ℱ μ c k
    · rw [ratioMartingale_eq hc (k + 1) ω fun j hj => hk j (Nat.lt_succ_iff.1 hj), norm_div]
      exact div_le_div₀ zero_le_one (norm_prod_le_one (fun j => hb j ω) _) hc (hk k le_rfl).le
    · rw [ratioMartingale, Finset.sum_range_succ, ← add_assoc, ← ratioMartingale, productRatio,
        indicator_of_notMem hk, zero_mul, add_zero]
      exact ih

theorem ae_norm_condProd_le_one (hb : ∀ j ω, ‖ξ j ω‖ ≤ 1) (k : ℕ) :
    ∀ᵐ ω ∂μ, ‖condProd ξ ℱ μ k ω‖ ≤ 1 := by
  filter_upwards [ae_all_iff.2 fun j => ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ j) (μ := μ)
    (ae_of_all _ (hb j))] with ω hω
  exact norm_prod_le_one hω _

/-- The modulus of the product of conditional expectations decreases with the number of factors. -/
theorem ae_antitone_norm_condProd (hb : ∀ j ω, ‖ξ j ω‖ ≤ 1) :
    ∀ᵐ ω ∂μ, Antitone fun k => ‖condProd ξ ℱ μ k ω‖ := by
  filter_upwards [ae_all_iff.2 fun j => ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ j) (μ := μ)
    (ae_of_all _ (hb j))] with ω hω
  refine antitone_nat_of_succ_le fun k => ?_
  rw [condProd_succ, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hω k)

theorem stronglyMeasurable_ratioMartingale (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j)) (k : ℕ) :
    StronglyMeasurable (ratioMartingale ξ ℱ μ c k) :=
  stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    ((stronglyMeasurable_productRatio hξ j).mono (ℱ.le j)).mul
      (((hξ j).mono (ℱ.le _)).sub (stronglyMeasurable_condExp.mono (ℱ.le j))))

variable [IsFiniteMeasure μ]

theorem integrable_of_adapted (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hb : ∀ j ω, ‖ξ j ω‖ ≤ 1) (j : ℕ) : Integrable (ξ j) μ :=
  Integrable.of_bound ((hξ j).mono (ℱ.le _)).aestronglyMeasurable 1 (ae_of_all _ (hb j))

/-- Orthogonality: a bounded `ℱ j`-measurable multiplier integrates `ξ j - E[ξ j | ℱ j]` to
zero. -/
theorem integral_mul_sub_condExp_eq_zero {m₀ : MeasurableSpace Ω} (hm : m₀ ≤ mΩ) {W f : Ω → ℂ}
    (hW : StronglyMeasurable[m₀] W) {B : ℝ} (hWB : ∀ ω, ‖W ω‖ ≤ B) (hf : Integrable f μ) :
    ∫ ω, W ω * (f ω - (μ[f | m₀]) ω) ∂μ = 0 := by
  have hWm : AEStronglyMeasurable[mΩ] W μ := (hW.mono hm).aestronglyMeasurable
  have h1 : Integrable (fun ω => W ω * f ω) μ := hf.bdd_mul hWm (ae_of_all _ hWB)
  have h2 : Integrable (fun ω => W ω * (μ[f | m₀]) ω) μ :=
    integrable_condExp.bdd_mul hWm (ae_of_all _ hWB)
  have h3 := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := m₀)
    (ContinuousLinearMap.mul ℝ ℂ) hW (by simpa using h1) hf
  simp only [ContinuousLinearMap.mul_apply'] at h3
  simp_rw [mul_sub]
  rw [integral_sub h1 h2, ← integral_condExp hm (f := fun ω => W ω * f ω), integral_congr_ae h3,
    sub_self]

/-- The ratio martingale has the same integral over `A ∈ ℱ m` at time `K` and at time
`min K m`. -/
theorem setIntegral_ratioMartingale_eq (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hb : ∀ j ω, ‖ξ j ω‖ ≤ 1) (hc : 0 < c) (m K : ℕ) {A : Set Ω} (hA : MeasurableSet[ℱ m] A) :
    ∫ ω in A, ratioMartingale ξ ℱ μ c K ω ∂μ = ∫ ω in A, ratioMartingale ξ ℱ μ c (min K m) ω ∂μ := by
  rcases le_total K m with h | h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  induction K, h using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [← ih]
    have hsub := (integrable_of_adapted (μ := μ) hξ hb K).sub
      (integrable_condExp (m := ℱ K) (f := ξ K))
    have hint : Integrable (fun ω => productRatio ξ ℱ μ c K ω * (ξ K ω - (μ[ξ K | ℱ K]) ω)) μ :=
      hsub.bdd_mul ((stronglyMeasurable_productRatio hξ K).mono (ℱ.le K)).aestronglyMeasurable
        (ae_of_all _ (norm_productRatio_le hc hb K))
    have hterm : ∀ j, Integrable (fun ω => productRatio ξ ℱ μ c j ω * (ξ j ω - (μ[ξ j | ℱ j]) ω)) μ :=
      fun j => ((integrable_of_adapted (μ := μ) hξ hb j).sub
        (integrable_condExp (m := ℱ j) (f := ξ j))).bdd_mul
          ((stronglyMeasurable_productRatio hξ j).mono (ℱ.le j)).aestronglyMeasurable
          (ae_of_all _ (norm_productRatio_le hc hb j))
    have hMi : Integrable (ratioMartingale ξ ℱ μ c K) μ :=
      (integrable_const 1).add (integrable_finsetSum _ fun j _ => hterm j)
    have e : ∀ ω, ratioMartingale ξ ℱ μ c (K + 1) ω = ratioMartingale ξ ℱ μ c K ω +
        productRatio ξ ℱ μ c K ω * (ξ K ω - (μ[ξ K | ℱ K]) ω) := fun ω => by
      rw [ratioMartingale, Finset.sum_range_succ, ← add_assoc, ← ratioMartingale]
    simp_rw [e]
    rw [integral_add hMi.integrableOn hint.integrableOn, add_eq_left,
      ← integral_indicator (ℱ.le m _ hA)]
    have hAK : MeasurableSet[ℱ K] A := ℱ.mono hK _ hA
    rw [← integral_mul_sub_condExp_eq_zero (μ := μ) (ℱ.le K) (B := 1 / c)
      ((stronglyMeasurable_productRatio (μ := μ) (c := c) hξ K).indicator hAK) (fun ω => ?_)
      (integrable_of_adapted (μ := μ) hξ hb K)]
    · congr 1
      funext ω
      by_cases hω : ω ∈ A <;> simp [hω]
    · by_cases hω : ω ∈ A
      · simpa [hω] using norm_productRatio_le (ℱ := ℱ) (μ := μ) hc hb K ω
      · simpa [hω] using hc.le

/-- The ratio martingale is close to one in `L¹` when the first factors are. -/
theorem integral_norm_ratioMartingale_sub_one_le (hξ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (ξ j))
    (hb : ∀ j ω, ‖ξ j ω‖ ≤ 1) (hc : 0 < c) (k : ℕ) :
    ∫ ω, ‖ratioMartingale ξ ℱ μ c k ω - 1‖ ∂μ ≤
      1 / c * ∑ j ∈ Finset.range k, 2 * ∫ ω, ‖ξ j ω - 1‖ ∂μ := by
  have hi := integrable_of_adapted (μ := μ) hξ hb
  have h1 : ∀ j, ∫ ω, ‖ξ j ω - (μ[ξ j | ℱ j]) ω‖ ∂μ ≤ 2 * ∫ ω, ‖ξ j ω - 1‖ ∂μ := fun j => by
    have hi1 : Integrable (fun ω => ξ j ω - 1) μ := (hi j).sub (integrable_const 1)
    have e : μ[fun ω => ξ j ω - 1 | ℱ j] =ᵐ[μ] fun ω => (μ[ξ j | ℱ j]) ω - 1 := by
      have := condExp_sub (hi j) (integrable_const (1 : ℂ)) (ℱ j)
      rw [condExp_const (ℱ.le j)] at this
      exact this
    have h2 : ∫ ω, ‖(μ[ξ j | ℱ j]) ω - 1‖ ∂μ ≤ ∫ ω, ‖ξ j ω - 1‖ ∂μ := by
      have h3 : ∫ ω, ‖(μ[ξ j | ℱ j]) ω - 1‖ ∂μ = ∫ ω, ‖(μ[fun ω => ξ j ω - 1 | ℱ j]) ω‖ ∂μ :=
        integral_congr_ae (e.mono fun ω hω => by simp only [hω])
      rw [h3]
      exact integral_norm_condExp_le _
    have hi2 : Integrable (fun ω => (μ[ξ j | ℱ j]) ω - 1) μ :=
      integrable_condExp.sub (integrable_const 1)
    calc ∫ ω, ‖ξ j ω - (μ[ξ j | ℱ j]) ω‖ ∂μ
        ≤ ∫ ω, (‖ξ j ω - 1‖ + ‖(μ[ξ j | ℱ j]) ω - 1‖) ∂μ := by
          refine integral_mono ((hi j).sub integrable_condExp).norm (hi1.norm.add hi2.norm)
            fun ω => ?_
          change ‖ξ j ω - (μ[ξ j | ℱ j]) ω‖ ≤ ‖ξ j ω - 1‖ + ‖(μ[ξ j | ℱ j]) ω - 1‖
          rw [← sub_sub_sub_cancel_right (ξ j ω) _ 1]
          exact norm_sub_le _ _
      _ = ∫ ω, ‖ξ j ω - 1‖ ∂μ + ∫ ω, ‖(μ[ξ j | ℱ j]) ω - 1‖ ∂μ :=
          integral_add hi1.norm hi2.norm
      _ ≤ 2 * ∫ ω, ‖ξ j ω - 1‖ ∂μ := by linarith
  have hsub : ∀ j, Integrable (fun ω => ‖ξ j ω - (μ[ξ j | ℱ j]) ω‖) μ := fun j =>
    ((hi j).sub integrable_condExp).norm
  calc ∫ ω, ‖ratioMartingale ξ ℱ μ c k ω - 1‖ ∂μ
      ≤ ∫ ω, 1 / c * ∑ j ∈ Finset.range k, ‖ξ j ω - (μ[ξ j | ℱ j]) ω‖ ∂μ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((integrable_finsetSum _ fun j _ => hsub j).const_mul _) (ae_of_all _ fun ω => ?_)
        change ‖ratioMartingale ξ ℱ μ c k ω - 1‖ ≤
          1 / c * ∑ j ∈ Finset.range k, ‖ξ j ω - (μ[ξ j | ℱ j]) ω‖
        rw [ratioMartingale, add_sub_cancel_left, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        gcongr
        exact norm_productRatio_le hc hb j ω
    _ = 1 / c * ∑ j ∈ Finset.range k, ∫ ω, ‖ξ j ω - (μ[ξ j | ℱ j]) ω‖ ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ => hsub j]
    _ ≤ _ := by
        gcongr with j _
        exact h1 j

end Row

/-! ### Stable convergence -/

section Stable

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {ξ : ι → ℕ → Ω → ℂ} {K : ι → ℕ} {φ : Ω → ℂ}

/-- **Asymptotic negligibility of each fixed factor**: for every `j`, the factor `ξ n j`, read as
one when it is beyond the row length, tends to one in measure. It is much weaker than uniform
negligibility over the row. -/
def FixedIndexNegligible (ξ : ι → ℕ → Ω → ℂ) (K : ι → ℕ) (μ : Measure Ω) (l : Filter ι) : Prop :=
  ∀ j, TendstoInMeasure μ (fun n ω => if j < K n then ξ n j ω - 1 else 0) l 0

/-- The stopped ratio of a row tends weakly to one on the limit σ-field. -/
theorem tendsto_integral_mul_ratioMartingale (hξ : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (ξ n j))
    (hb : ∀ n j ω, ‖ξ n j ω‖ ≤ 1) (hneg : FixedIndexNegligible ξ K μ l) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1) {Y : Ω → ℂ} (hY : Integrable Y μ) (hYm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Y) :
    Tendsto (fun n => ∫ ω, Y ω * ratioMartingale (ξ n) (ℱ n) μ c (K n) ω ∂μ) l (𝓝 (∫ ω, Y ω ∂μ)) := by
  have h1c : 1 ≤ 1 / c := (one_le_div hc).2 hc1
  have key := tendsto_integral_mul_of_isPiSystem (μ := μ) (l := l)
    (M := fun n => ratioMartingale (ξ n) (ℱ n) μ c (K n)) (M' := fun _ => 1) (C := 1 / c)
    limitSigmaAlgebra_le rfl isPiSystem_limitSigmaAlgebraSets univ_mem_limitSigmaAlgebraSets
    (fun n => (stronglyMeasurable_ratioMartingale (hξ n) _).aestronglyMeasurable)
    aestronglyMeasurable_const (fun n => ae_of_all _ (norm_ratioMartingale_le hc hc1 (hb n) _))
    (ae_of_all _ fun _ => by simpa using h1c) ?_ hY hYm
  · simpa using key
  rintro A ⟨hA, m, hm⟩
  -- the first `m` factors are negligible in `L¹`
  have hL1 : ∀ j, Tendsto (fun n => ∫ ω, ‖if j < K n then ξ n j ω - 1 else 0‖ ∂μ) l (𝓝 0) :=
    fun j => by
      refine tendsto_integral_norm_of_tendstoInMeasure (C := 2) (Eventually.of_forall fun n => ?_)
        (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_) (hneg j)
      · split_ifs
        · exact (((hξ n j).mono ((ℱ n).le _)).sub stronglyMeasurable_const).aestronglyMeasurable
        · exact aestronglyMeasurable_const
      · split_ifs
        · refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          linarith [hb n j ω]
        · simp
  have hsum : Tendsto (fun n => 1 / c * ∑ j ∈ Finset.range m,
      2 * ∫ ω, ‖if j < K n then ξ n j ω - 1 else 0‖ ∂μ) l (𝓝 0) := by
    simpa using (tendsto_finsetSum (Finset.range m) fun j _ => (hL1 j).const_mul 2).const_mul
      (1 / c)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hm] with n hn
  have hMi : ∀ k, Integrable (ratioMartingale (ξ n) (ℱ n) μ c k) μ := fun k =>
    Integrable.of_bound (stronglyMeasurable_ratioMartingale (hξ n) k).aestronglyMeasurable _
      (ae_of_all _ (norm_ratioMartingale_le hc hc1 (hb n) k))
  rw [setIntegral_ratioMartingale_eq (hξ n) (hb n) hc m (K n) hn,
    ← integral_sub (hMi _).integrableOn (integrable_const 1).integrableOn]
  have hMi1 : Integrable (fun ω => ‖ratioMartingale (ξ n) (ℱ n) μ c (min (K n) m) ω - 1‖) μ :=
    ((hMi _).sub (integrable_const 1)).norm
  calc _ ≤ ∫ ω in A, ‖ratioMartingale (ξ n) (ℱ n) μ c (min (K n) m) ω - 1‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, ‖ratioMartingale (ξ n) (ℱ n) μ c (min (K n) m) ω - 1‖ ∂μ :=
        setIntegral_le_integral hMi1 (ae_of_all _ fun _ => norm_nonneg _)
    _ ≤ _ := integral_norm_ratioMartingale_sub_one_le (hξ n) (hb n) hc _
    _ ≤ _ := by
        gcongr 1 / c * ?_
        calc ∑ j ∈ Finset.range (min (K n) m), 2 * ∫ ω, ‖ξ n j ω - 1‖ ∂μ
            = ∑ j ∈ Finset.range (min (K n) m),
                2 * ∫ ω, ‖if j < K n then ξ n j ω - 1 else 0‖ ∂μ := by
              refine Finset.sum_congr rfl fun j hj => ?_
              simp [(lt_min_iff.1 (Finset.mem_range.1 hj)).1]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (min_le_right _ _))
              fun j _ _ => mul_nonneg zero_le_two (integral_nonneg fun _ => norm_nonneg _)

/-- **The principle of conditioning, stable form.** Let `ξ n j` be adapted complex random variables
of modulus at most one. Suppose that each fixed factor is asymptotically negligible, and that
`∏_{j < K n} E[ξ n j | ℱ n j] → φ` in measure, where `φ` is nonzero almost everywhere and measurable
for the limit σ-field of the filtrations. Then `∫ Y ∏_{j < K n} ξ n j → ∫ Y φ` for every integrable
`Y` that is measurable for the limit σ-field.

The filter `l`, the row lengths `K n`, and the filtrations are arbitrary. When `φ` is constant, there
is no condition linking the rows. -/
theorem tendsto_integral_mul_prod_of_condExp
    (hξ : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (ξ n j)) (hb : ∀ n j ω, ‖ξ n j ω‖ ≤ 1)
    (hneg : FixedIndexNegligible ξ K μ l) (hφm : StronglyMeasurable[limitSigmaAlgebra ℱ l] φ)
    (hφ0 : ∀ᵐ ω ∂μ, φ ω ≠ 0)
    (hφ : TendstoInMeasure μ (fun n => condProd (ξ n) (ℱ n) μ (K n)) l φ)
    {Y : Ω → ℂ} (hY : Integrable Y μ) (hYm : StronglyMeasurable[limitSigmaAlgebra ℱ l] Y) :
    Tendsto (fun n => ∫ ω, Y ω * ∏ j ∈ Finset.range (K n), ξ n j ω ∂μ) l
      (𝓝 (∫ ω, Y ω * φ ω ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hφ1 : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ 1 := ae_norm_le_of_tendstoInMeasure hφ
    (Eventually.of_forall fun n => ae_norm_condProd_le_one (hb n) _)
  have hφsm : AEStronglyMeasurable φ μ := (hφm.mono limitSigmaAlgebra_le).aestronglyMeasurable
  have hYφ : Integrable (fun ω => Y ω * φ ω) μ := hY.mul_bdd hφsm hφ1
  set X : ι → Ω → ℂ := fun n ω => ∏ j ∈ Finset.range (K n), ξ n j ω with hX
  have hXm : ∀ n, AEStronglyMeasurable (X n) μ := fun n =>
    ((stronglyMeasurable_prod (hξ n) (K n)).mono ((ℱ n).le _)).aestronglyMeasurable
  have hX1 : ∀ n ω, ‖X n ω‖ ≤ 1 := fun n ω => norm_prod_le_one (fun j => hb n j ω) _
  have hYX : ∀ n, Integrable (fun ω => Y ω * X n ω) μ := fun n =>
    hY.mul_bdd (hXm n) (ae_of_all _ (hX1 n))
  -- the part of `Y` where `φ` is small
  set D : ℕ → Set Ω := fun k => {ω | 2 * (1 / ((k : ℝ) + 2)) < ‖φ ω‖} with hD
  have hDm : ∀ k, MeasurableSet[limitSigmaAlgebra ℱ l] (D k) := fun k => by
    have := hφm.norm.measurable (measurableSet_Ioi (a := 2 * (1 / ((k : ℝ) + 2))))
    exact this
  have hsmall : Tendsto (fun k => ∫ ω in (D k)ᶜ, ‖Y ω‖ ∂μ) atTop (𝓝 0) := by
    have h0 : ∫ ω, (0 : ℝ) ∂μ = 0 := by simp
    rw [← h0]
    have e : ∀ k, ∫ ω in (D k)ᶜ, ‖Y ω‖ ∂μ = ∫ ω, (D k)ᶜ.indicator (fun ω => ‖Y ω‖) ω ∂μ :=
      fun k => (integral_indicator (limitSigmaAlgebra_le _ (hDm k)).compl).symm
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖Y ω‖)
      (fun k => hY.norm.1.indicator (limitSigmaAlgebra_le _ (hDm k)).compl) hY.norm
      (fun k => ae_of_all _ fun ω => ?_) ?_
    · by_cases h : ω ∈ (D k)ᶜ
      · rw [indicator_of_mem h, norm_norm]
      · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _
    · filter_upwards [hφ0] with ω hω
      refine tendsto_const_nhds.congr' ?_
      have hlim : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h2 := this.const_mul 2
        rw [mul_zero] at h2
        refine h2.congr fun k => ?_
        simp only [Function.comp_apply]
        push_cast
        ring_nf
      filter_upwards [hlim.eventually_lt_const (norm_pos_iff.2 hω)] with k hk
      have hk' : ω ∉ (D k)ᶜ := fun hc => hc hk
      exact (indicator_of_notMem hk' _).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := (hsmall.eventually_lt_const (show 0 < ε / 6 by positivity)).exists
  set c : ℝ := 1 / ((k : ℝ) + 2) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set M : ι → Ω → ℂ := fun n => ratioMartingale (ξ n) (ℱ n) μ c (K n) with hM
  have hMm : ∀ n, AEStronglyMeasurable (M n) μ := fun n =>
    (stronglyMeasurable_ratioMartingale (hξ n) _).aestronglyMeasurable
  have hM1 : ∀ n ω, ‖M n ω‖ ≤ 1 / c := fun n => norm_ratioMartingale_le hc0 hc1 (hb n) _
  have hDm' : MeasurableSet (D k) := limitSigmaAlgebra_le _ (hDm k)
  -- the main part, tested against `Y φ` on `D k`
  have hmain : Tendsto (fun n => ∫ ω, (D k).indicator (fun ω => Y ω * φ ω) ω * M n ω ∂μ) l
      (𝓝 (∫ ω, (D k).indicator (fun ω => Y ω * φ ω) ω ∂μ)) :=
    tendsto_integral_mul_ratioMartingale hξ hb hneg hc0 hc1 (hYφ.indicator hDm')
      ((hYm.mul hφm).indicator (hDm k))
  -- the replacement error
  set R : ι → Ω → ℂ := fun n => (D k).indicator fun ω => X n ω - φ ω * M n ω with hR
  have hRm : ∀ n, AEStronglyMeasurable (R n) μ := fun n =>
    ((hXm n).sub (hφsm.mul (hMm n))).indicator hDm'
  have hRC : ∀ n, ∀ᵐ ω ∂μ, ‖R n ω‖ ≤ 1 + 1 / c := fun n => by
    filter_upwards [hφ1] with ω hω
    by_cases h : ω ∈ D k
    · rw [hR]
      simp only [indicator_of_mem h]
      refine (norm_sub_le _ _).trans (add_le_add (hX1 n ω) ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hω).trans (hM1 n ω)
    · rw [hR]
      simp only [indicator_of_notMem h, norm_zero]
      positivity
  have hR0 : TendstoInMeasure μ R l 0 := by
    rw [tendstoInMeasure_iff_norm] at hφ ⊢
    intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hφ (min c (η * c)) (by positivity)) (fun _ => zero_le) fun n => measure_mono_ae ?_
    filter_upwards [ae_antitone_norm_condProd (μ := μ) (ℱ := ℱ n) (hb n)] with ω hω
      (h1 : η ≤ ‖R n ω - (0 : Ω → ℂ) ω‖)
    change min c (η * c) ≤ ‖condProd (ξ n) (ℱ n) μ (K n) ω - φ ω‖
    rw [Pi.zero_apply, sub_zero] at h1
    by_contra hcon
    push Not at hcon
    obtain ⟨h2, h3⟩ := lt_min_iff.1 hcon
    have h : ω ∈ D k := by
      by_contra h
      rw [hR] at h1
      simp only [indicator_of_notMem h, norm_zero] at h1
      linarith
    have hP : c < ‖condProd (ξ n) (ℱ n) μ (K n) ω‖ := by
      have h4 : 2 * c < ‖φ ω‖ := h
      have := norm_sub_norm_le (φ ω) (condProd (ξ n) (ℱ n) μ (K n) ω)
      rw [norm_sub_rev] at this
      linarith
    have hP0 : condProd (ξ n) (ℱ n) μ (K n) ω ≠ 0 := norm_pos_iff.1 (hc0.trans hP)
    have h5 : M n ω = X n ω / condProd (ξ n) (ℱ n) μ (K n) ω :=
      ratioMartingale_eq hc0 _ ω fun j hj => hP.trans_le (hω (Nat.succ_le_of_lt hj))
    have h6 : R n ω = M n ω * (condProd (ξ n) (ℱ n) μ (K n) ω - φ ω) := by
      rw [hR]
      simp only [indicator_of_mem h]
      rw [h5]
      field_simp
    rw [h6, norm_mul] at h1
    have h7 := hM1 n ω
    have h8 : ‖M n ω‖ * ‖condProd (ξ n) (ℱ n) μ (K n) ω - φ ω‖ < 1 / c * (η * c) :=
      mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h7 h3 (norm_nonneg _) (by positivity)
    have h9 : 1 / c * (η * c) = η := by field_simp
    linarith
  have hRI := tendsto_integral_norm_mul_norm_of_tendstoInMeasure hY
    (Eventually.of_forall hRm) (Eventually.of_forall hRC) hR0
  filter_upwards [Metric.tendsto_nhds.1 hmain (ε / 3) (by positivity),
    hRI.eventually_lt_const (show 0 < ε / 6 by positivity)] with n h1 h2
  rw [dist_eq_norm] at h1 ⊢
  have hi1 : Integrable (fun ω => (D k).indicator (fun ω => Y ω * φ ω) ω * M n ω) μ :=
    (hYφ.indicator hDm').mul_bdd (hMm n) (ae_of_all _ (hM1 n))
  have hi2 : Integrable (fun ω => (D k).indicator (fun ω => Y ω * φ ω) ω) μ := hYφ.indicator hDm'
  have hi3 : Integrable (fun ω => Y ω * R n ω) μ := hY.mul_bdd (hRm n) (hRC n)
  have hi4 : Integrable (fun ω => (D k)ᶜ.indicator (fun ω => Y ω * (X n ω - φ ω)) ω) μ :=
    (hY.mul_bdd ((hXm n).sub hφsm) (c := 2) (by
      filter_upwards [hφ1] with ω hω
      exact (norm_sub_le _ _).trans (by linarith [hX1 n ω]))).indicator hDm'.compl
  have hdec : ∫ ω, Y ω * X n ω ∂μ - ∫ ω, Y ω * φ ω ∂μ =
      (∫ ω, (D k).indicator (fun ω => Y ω * φ ω) ω * M n ω ∂μ -
        ∫ ω, (D k).indicator (fun ω => Y ω * φ ω) ω ∂μ) + ∫ ω, Y ω * R n ω ∂μ +
        ∫ ω, (D k)ᶜ.indicator (fun ω => Y ω * (X n ω - φ ω)) ω ∂μ := by
    have h12 := hi1.sub hi2
    have h123 := h12.add hi3
    have e1 := integral_sub hi1 hi2
    have e2 := integral_add h12 hi3
    have e3 := integral_add h123 hi4
    simp only [Pi.add_apply, Pi.sub_apply] at e1 e2 e3
    rw [← integral_sub (hYX n) hYφ, ← e1, ← e2, ← e3]
    congr 1
    funext ω
    simp only [hR]
    by_cases h : ω ∈ D k
    · have h' : ω ∉ (D k)ᶜ := fun hc => hc h
      rw [indicator_of_mem h, indicator_of_mem h, indicator_of_notMem h']
      ring
    · rw [indicator_of_notMem h, indicator_of_notMem h, indicator_of_mem (mem_compl h)]
      ring
  have h3 : ‖∫ ω, Y ω * R n ω ∂μ‖ ≤ ∫ ω, ‖Y ω‖ * ‖R n ω‖ ∂μ :=
    (norm_integral_le_integral_norm _).trans (le_of_eq (by simp_rw [norm_mul]))
  have h4 : ‖∫ ω, (D k)ᶜ.indicator (fun ω => Y ω * (X n ω - φ ω)) ω ∂μ‖ ≤
      2 * ∫ ω in (D k)ᶜ, ‖Y ω‖ ∂μ := by
    rw [← integral_const_mul, integral_indicator hDm'.compl]
    refine norm_integral_le_of_norm_le (hY.norm.const_mul 2).integrableOn
      (ae_restrict_of_ae ?_)
    filter_upwards [hφ1] with ω hω
    rw [norm_mul, mul_comm]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [hX1 n ω])
  rw [hdec]
  calc _ ≤ ε / 3 + ε / 6 + ε / 3 :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add h1.le (h3.trans h2.le))) (h4.trans (by linarith)))
    _ < ε := by linarith

/-- **The principle of conditioning, for all test variables.** If, in addition, the σ-field at the
end of each row is eventually contained in the limit σ-field, as under nesting, then
`∫ Y ∏_{j < K n} ξ n j → ∫ Y φ` for every integrable `Y`. -/
theorem tendsto_integral_mul_prod_of_condExp_of_le
    (hξ : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (ξ n j)) (hb : ∀ n j ω, ‖ξ n j ω‖ ≤ 1)
    (hneg : FixedIndexNegligible ξ K μ l) (hφm : StronglyMeasurable[limitSigmaAlgebra ℱ l] φ)
    (hφ0 : ∀ᵐ ω ∂μ, φ ω ≠ 0)
    (hφ : TendstoInMeasure μ (fun n => condProd (ξ n) (ℱ n) μ (K n)) l φ)
    (hle : ∀ᶠ n in l, ℱ n (K n) ≤ limitSigmaAlgebra ℱ l) {Y : Ω → ℂ} (hY : Integrable Y μ) :
    Tendsto (fun n => ∫ ω, Y ω * ∏ j ∈ Finset.range (K n), ξ n j ω ∂μ) l
      (𝓝 (∫ ω, Y ω * φ ω ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hφ1 : ∀ᵐ ω ∂μ, ‖φ ω‖ ≤ 1 := ae_norm_le_of_tendstoInMeasure hφ
    (Eventually.of_forall fun n => ae_norm_condProd_le_one (hb n) _)
  have e : ∀ W : Ω → ℂ, StronglyMeasurable[limitSigmaAlgebra ℱ l] W → (∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) →
      ∫ ω, (μ[Y | limitSigmaAlgebra ℱ l]) ω * W ω ∂μ = ∫ ω, Y ω * W ω ∂μ := fun W hW hW1 => by
    have hi : Integrable (fun ω => Y ω * W ω) μ :=
      hY.mul_bdd (hW.mono limitSigmaAlgebra_le).aestronglyMeasurable hW1
    have h := condExp_bilin_of_stronglyMeasurable_right (μ := μ) (m := limitSigmaAlgebra ℱ l)
      (ContinuousLinearMap.mul ℝ ℂ) hW (by simpa using hi) hY
    simp only [ContinuousLinearMap.mul_apply'] at h
    rw [← integral_condExp limitSigmaAlgebra_le (f := fun ω => Y ω * W ω), integral_congr_ae h]
  have key := tendsto_integral_mul_prod_of_condExp hξ hb hneg hφm hφ0 hφ
    (integrable_condExp (μ := μ) (m := limitSigmaAlgebra ℱ l) (f := Y)) stronglyMeasurable_condExp
  rw [e φ hφm hφ1] at key
  refine key.congr' ?_
  filter_upwards [hle] with n hn
  exact e _ ((stronglyMeasurable_prod (hξ n) (K n)).mono hn)
    (ae_of_all _ fun ω => norm_prod_le_one (fun j => hb n j ω) _)

end Stable

/-! ### Constant limits, with rows on different probability spaces -/

section Constant

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℕ (mΩ n)}
  {ξ : ∀ n, ℕ → Ω n → ℂ} {K : ι → ℕ} {φ : ℂ}

/-- **The principle of conditioning** (Jakubowski (1986)): if the products of conditional
expectations tend in probability to a nonzero constant `φ`, then `E ∏_{j < K n} ξ n j → φ`. Each row
may live on its own probability space, and no negligibility is needed. -/
theorem tendsto_integral_prod_of_condExp_const
    (hξ : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (ξ n j)) (hb : ∀ n j ω, ‖ξ n j ω‖ ≤ 1)
    (hφ0 : φ ≠ 0)
    (hφ : ∀ ε > 0, Tendsto (fun n => (μ n).real
      {ω | ε ≤ ‖condProd (ξ n) (ℱ n) (μ n) (K n) ω - φ‖}) l (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ∏ j ∈ Finset.range (K n), ξ n j ω ∂(μ n)) l (𝓝 φ) := by
  set c : ℝ := min 1 (‖φ‖ / 2) with hc
  have hφp : 0 < ‖φ‖ := norm_pos_iff.2 hφ0
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := min_le_left _ _
  have hc2 : c ≤ ‖φ‖ / 2 := min_le_right _ _
  set B : ℝ := 1 + ‖φ‖ / c with hB
  have hB0 : 0 < B := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := min c (ε * c / 2) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : 1 / c * η ≤ ε / 2 := by
    calc 1 / c * η ≤ 1 / c * (ε * c / 2) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  filter_upwards [(hφ η hη0).eventually_lt_const (show 0 < ε / (4 * B) by positivity)] with n hn
  set X : Ω n → ℂ := fun ω => ∏ j ∈ Finset.range (K n), ξ n j ω with hX
  set M : Ω n → ℂ := ratioMartingale (ξ n) (ℱ n) (μ n) c (K n) with hM
  set P : Ω n → ℂ := condProd (ξ n) (ℱ n) (μ n) (K n) with hP
  have hXm : StronglyMeasurable X :=
    (stronglyMeasurable_prod (hξ n) (K n)).mono ((ℱ n).le _)
  have hPm : StronglyMeasurable P :=
    (stronglyMeasurable_condProd (Nat.le_succ (K n))).mono ((ℱ n).le _)
  have hMm : StronglyMeasurable M := stronglyMeasurable_ratioMartingale (hξ n) _
  have hX1 : ∀ ω, ‖X ω‖ ≤ 1 := fun ω => norm_prod_le_one (fun j => hb n j ω) _
  have hM1 : ∀ ω, ‖M ω‖ ≤ 1 / c := norm_ratioMartingale_le hc0 hc1 (hb n) _
  have hXi : Integrable X (μ n) := Integrable.of_bound hXm.aestronglyMeasurable 1 (ae_of_all _ hX1)
  have hMi : Integrable M (μ n) :=
    Integrable.of_bound hMm.aestronglyMeasurable _ (ae_of_all _ hM1)
  have hMint : ∫ ω, M ω ∂(μ n) = 1 := by
    have h := setIntegral_ratioMartingale_eq (μ := μ n) (hξ n) (hb n) hc0 0 (K n)
      (@MeasurableSet.univ _ (ℱ n 0))
    rw [Nat.min_zero] at h
    simpa [ratioMartingale, hM] using h
  set S : Set (Ω n) := {ω | η ≤ ‖P ω - φ‖} with hS
  have hSm : MeasurableSet S := (hPm.sub stronglyMeasurable_const).norm.measurable measurableSet_Ici
  have hle : ∀ᵐ ω ∂(μ n), ‖X ω - φ * M ω‖ ≤ ε / 2 + S.indicator (fun _ => B) ω := by
    filter_upwards [ae_antitone_norm_condProd (μ := μ n) (ℱ := ℱ n) (hb n)] with ω hω
    by_cases h : ω ∈ S
    · rw [indicator_of_mem h]
      have : ‖X ω - φ * M ω‖ ≤ B := by
        refine (norm_sub_le _ _).trans (add_le_add (hX1 ω) ?_)
        rw [norm_mul, div_eq_mul_one_div]
        gcongr
        exact hM1 ω
      linarith
    · rw [indicator_of_notMem h, add_zero]
      have h1 : ‖P ω - φ‖ < η := not_le.1 h
      have h2 : c < ‖P ω‖ := by
        have h3 := norm_sub_norm_le φ (P ω)
        rw [norm_sub_rev] at h3
        have h4 : η ≤ c := min_le_left _ _
        linarith
      have h5 : P ω ≠ 0 := norm_pos_iff.1 (hc0.trans h2)
      have h6 : M ω = X ω / P ω := ratioMartingale_eq hc0 _ ω fun j hj =>
        h2.trans_le (hω (Nat.succ_le_of_lt hj))
      have h7 : X ω - φ * M ω = M ω * (P ω - φ) := by rw [h6]; field_simp
      rw [h7, norm_mul]
      exact (mul_le_mul (hM1 ω) h1.le (norm_nonneg _) (by positivity)).trans hη2
  have hfin : ‖∫ ω, X ω ∂(μ n) - φ‖ ≤ ε / 2 + B * (μ n).real S := by
    have e : ∫ ω, X ω ∂(μ n) - φ = ∫ ω, (X ω - φ * M ω) ∂(μ n) := by
      rw [integral_sub hXi (hMi.const_mul φ), integral_const_mul, hMint, mul_one]
    rw [e]
    refine (norm_integral_le_of_norm_le ((integrable_const _).add
      ((integrable_const B).indicator hSm)) hle).trans (le_of_eq ?_)
    have h9 := integral_add (integrable_const (ε / 2)) ((integrable_const (μ := μ n) B).indicator hSm)
    simp only [Pi.add_apply] at h9 ⊢
    rw [h9, integral_indicator_const _ hSm]
    simp [mul_comm]
  rw [dist_eq_norm]
  have h8 : B * (μ n).real S < ε / 2 := by
    calc B * (μ n).real S ≤ B * (ε / (4 * B)) := by gcongr
      _ = ε / 4 := by field_simp
      _ < ε / 2 := by linarith
  linarith

end Constant

end MartingaleLimit
