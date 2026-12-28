/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Bandwidth
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Studentized statistics

A consistent estimator of the long-run variance can replace the true one in a `t` statistic and in a Wald
statistic. The variance may change with `n`, need not converge, and may be random. It has only to stay away from
singularity: its inverse is bounded in probability.

## Main results

* `TendstoInProb.inverse_sub`: the inverse of a consistent estimator, in a complete normed algebra.
* `tendstoInProb_wald_sub`, `tendstoInProb_tStat_sub`: the feasible statistic is close to the infeasible one.
* `TendstoInProb.tendstoInDistribution`: so both have the same limit in distribution.
* `outerProductForm`, `covOperator`: the outer product as a bilinear form with values in a Hilbert space, and the
  covariance operator that corresponds to a value of it.
* `ShortRange.boundedInProb_sum`: the sums `∑ₜ X t` are bounded in probability.
* `ShortRange.tendstoInProb_wald_kernel`: **the Wald statistic with a kernel estimator**, with estimated scores
  and a data-dependent bandwidth.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

/-! ### Inverses -/

/-- The inverse is Lipschitz near an invertible element, with an explicit constant. -/
theorem isUnit_and_norm_inverse_sub_le {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A] {w x : A}
    (hw : IsUnit w) {K : ℝ} (hK : ‖Ring.inverse w‖ ≤ K) (hx : ‖x - w‖ * K ≤ 1 / 2) :
    IsUnit x ∧ ‖Ring.inverse x - Ring.inverse w‖ ≤ 2 * K ^ 2 * ‖x - w‖ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hux : IsUnit x := by
    have h1 : ‖Ring.inverse w * (w - x)‖ < 1 := by
      refine (norm_mul_le _ _).trans_lt ?_
      rw [norm_sub_rev, mul_comm]
      exact ((mul_le_mul_of_nonneg_left hK (norm_nonneg _)).trans hx).trans_lt (by norm_num)
    have h2 : x = w * (1 - Ring.inverse w * (w - x)) := by
      rw [mul_sub, ← mul_assoc, Ring.mul_inverse_cancel _ hw]; simp
    rw [h2]
    exact hw.mul (isUnit_one_sub_of_norm_lt_one h1)
  have e : Ring.inverse x - Ring.inverse w = Ring.inverse x * (w - x) * Ring.inverse w := by
    rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hw, Ring.inverse_mul_cancel _ hux]; simp
  have h3 : ‖Ring.inverse x - Ring.inverse w‖ ≤ ‖Ring.inverse x‖ * (‖x - w‖ * K) := by
    rw [e, mul_assoc]
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hK (norm_nonneg _)
  have h4 : ‖Ring.inverse x‖ ≤ 2 * K := by
    have h5 := norm_sub_norm_le (Ring.inverse x) (Ring.inverse w)
    have h6 := mul_le_mul_of_nonneg_left hx (norm_nonneg (Ring.inverse x))
    linarith
  refine ⟨hux, h3.trans ?_⟩
  calc _ ≤ 2 * K * (‖x - w‖ * K) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)}

/-- **The inverse of a consistent estimator is consistent for the inverse**, which may change with `n` and may be
random. -/
theorem TendstoInProb.inverse_sub {A : Type*} [NormedRing A] [NormOneClass A] [CompleteSpace A]
    {W W' : ∀ n, Ω n → A} (h : TendstoInProb μ (fun n ω => W' n ω - W n ω) l)
    (hu : ∀ᶠ n in l, ∀ᵐ ω ∂μ n, IsUnit (W n ω))
    (hb : BoundedInProb μ (fun n ω => Ring.inverse (W n ω)) l) :
    TendstoInProb μ (fun n ω => Ring.inverse (W' n ω) - Ring.inverse (W n ω)) l := by
  refine .of_forall_exists_le fun ε hε δ hδ => ?_
  have hδ2 := ENNReal.half_pos hδ.ne'
  obtain ⟨K, hK0, hK⟩ := hb (δ / 2) hδ2
  set η := min (1 / (2 * K)) (ε / (4 * K ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  filter_upwards [hu, hK, (h η hη0).eventually (ge_mem_nhds hδ2)] with n h1 h2 h3
  calc μ n {ω | ε ≤ ‖Ring.inverse (W' n ω) - Ring.inverse (W n ω)‖}
      ≤ μ n ({ω | K ≤ ‖Ring.inverse (W n ω)‖} ∪ {ω | η ≤ ‖W' n ω - W n ω‖}) := by
        refine measure_mono_ae ?_
        filter_upwards [h1] with ω hω (hε' : ε ≤ _)
        by_contra hc
        have hc' : ¬ (K ≤ ‖Ring.inverse (W n ω)‖ ∨ η ≤ ‖W' n ω - W n ω‖) := hc
        rw [not_or, not_le, not_le] at hc'
        obtain ⟨c1, c2⟩ := hc'
        have c3 := c2.le.trans (min_le_left _ _)
        have c4 := c2.trans_le (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at c3
        rw [lt_div_iff₀ (by positivity)] at c4
        have := (isUnit_and_norm_inverse_sub_le (x := W' n ω) hω c1.le (by linarith)).2
        linarith
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add h2 h3)
    _ = δ := ENNReal.add_halves δ

/-! ### Test statistics -/

/-- **Wald statistics.** The feasible statistic `⟨S, Ω̂⁻¹ S⟩` is close to `⟨S, Ω⁻¹ S⟩`. -/
theorem tendstoInProb_wald_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Nontrivial E] {S : ∀ n, Ω n → E} (hS : BoundedInProb μ S l) {W W' : ∀ n, Ω n → E →L[ℝ] E}
    (h : TendstoInProb μ (fun n ω => W' n ω - W n ω) l) (hu : ∀ᶠ n in l, ∀ᵐ ω ∂μ n, IsUnit (W n ω))
    (hb : BoundedInProb μ (fun n ω => Ring.inverse (W n ω)) l) :
    TendstoInProb μ (fun n ω => ⟪S n ω, Ring.inverse (W' n ω) (S n ω)⟫_ℝ -
      ⟪S n ω, Ring.inverse (W n ω) (S n ω)⟫_ℝ) l := by
  have hSn : BoundedInProb μ (fun n ω => ‖S n ω‖) l :=
    hS.mono (.of_forall fun n => .of_forall fun ω => by rw [norm_norm])
  have h1 : TendstoInProb μ (fun n ω => ‖Ring.inverse (W' n ω) - Ring.inverse (W n ω)‖) l :=
    (h.inverse_sub hu hb).mono (.of_forall fun n => .of_forall fun ω => by rw [norm_norm])
  refine h1.of_norm_le_mul (hSn.mul hSn) (.of_forall fun n => .of_forall fun ω => ?_)
  rw [← inner_sub_right, ← _root_.sub_apply, norm_norm, norm_mul, norm_norm]
  calc ‖⟪S n ω, (Ring.inverse (W' n ω) - Ring.inverse (W n ω)) (S n ω)⟫_ℝ‖ ≤ ‖S n ω‖ * (‖Ring.inverse (W' n ω) - Ring.inverse (W n ω)‖ * ‖S n ω‖) :=
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
          (norm_nonneg _))
    _ = _ := by ring

/-- **`t` statistics.** The feasible statistic `S / √ω̂` is close to `S / √ω`. -/
theorem tendstoInProb_tStat_sub {S W W' : ∀ n, Ω n → ℝ} (hS : BoundedInProb μ S l)
    (h : TendstoInProb μ (fun n ω => W' n ω - W n ω) l) (hu : ∀ᶠ n in l, ∀ᵐ ω ∂μ n, 0 < W n ω)
    (hb : BoundedInProb μ (fun n ω => (W n ω)⁻¹) l) :
    TendstoInProb μ (fun n ω => S n ω / √(W' n ω) - S n ω / √(W n ω)) l := by
  have h0 : TendstoInProb μ (fun n ω => √(W' n ω) - √(W n ω)) l := by
    have h1 : TendstoInProb μ (fun n ω => √|W' n ω - W n ω|) l :=
      (h.mono (Z' := fun n ω => |W' n ω - W n ω|) (.of_forall fun n => .of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs])).sqrt
    refine h1.mono (.of_forall fun n => .of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have key : ∀ x y : ℝ, √x - √y ≤ √|x - y| := fun x y => by
      rw [sub_le_iff_le_add]
      have e : √(max y 0) = √y := by
        rcases le_total y 0 with hy | hy
        · rw [max_eq_right hy, Real.sqrt_zero, Real.sqrt_eq_zero_of_nonpos hy]
        · rw [max_eq_left hy]
      rw [← e]
      refine (Real.sqrt_le_sqrt (show x ≤ |x - y| + max y 0 by
        linarith [le_abs_self (x - y), le_max_left y 0])).trans ?_
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [Real.sq_sqrt (abs_nonneg (x - y)), Real.sq_sqrt (le_max_right y 0),
        mul_nonneg (Real.sqrt_nonneg |x - y|) (Real.sqrt_nonneg (max y 0))]
    exact abs_sub_le_iff.2 ⟨key _ _, by rw [abs_sub_comm]; exact key _ _⟩
  have h1 := h0.inverse_sub (hu.mono fun n hn => hn.mono fun ω hω =>
    isUnit_iff_ne_zero.2 (Real.sqrt_pos.2 hω).ne') (by
      simpa only [Ring.inverse_eq_inv', ← Real.sqrt_inv] using hb.sqrt)
  simp only [Ring.inverse_eq_inv'] at h1
  refine h1.of_norm_le_mul hS (.of_forall fun n => .of_forall fun ω => le_of_eq ?_)
  rw [← norm_mul]; congr 1; ring

/-- A statistic that is close to one with a limit in distribution has the same limit. -/
theorem TendstoInProb.tendstoInDistribution {Ω₀ Ω' F : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {mΩ' : MeasurableSpace Ω'} {P : Measure Ω₀} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] [l.IsCountablyGenerated] {Y Y' : ι → Ω₀ → F} {Z : Ω' → F}
    (h : TendstoInProb (fun _ => P) (fun n ω => Y' n ω - Y n ω) l)
    (hY : TendstoInDistribution Y l Z (fun _ => P) P') (hY' : ∀ n, AEMeasurable (Y' n) P) :
    TendstoInDistribution Y' l Z (fun _ => P) P' :=
  tendstoInDistribution_of_tendstoInMeasure_sub Y' Z hY (tendstoInProb_iff_tendstoInMeasure.1 h) hY'

/-! ### The covariance operator -/

section Operator

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype κ] [DecidableEq κ]

/-- The outer product `x ⊗ y` in the coordinates of an orthonormal basis, as a bilinear form with values in a
Hilbert space. -/
noncomputable def outerProductForm (b : OrthonormalBasis κ ℝ E) : E →L[ℝ] E →L[ℝ] EuclideanSpace ℝ (κ × κ) :=
  ∑ i, ∑ j, (innerSL ℝ (b i)).smulRight
    ((innerSL ℝ (b j)).smulRight (EuclideanSpace.single (i, j) (1 : ℝ)))

/-- The operator with the given matrix in an orthonormal basis. -/
noncomputable def covOperator (b : OrthonormalBasis κ ℝ E) : EuclideanSpace ℝ (κ × κ) →L[ℝ] E →L[ℝ] E :=
  ∑ i, ∑ j, (EuclideanSpace.proj (i, j)).smulRight ((innerSL ℝ (b j)).smulRight (b i))

theorem outerProductForm_apply (b : OrthonormalBasis κ ℝ E) (x y : E) (i j : κ) :
    outerProductForm b x y (i, j) = ⟪b i, x⟫_ℝ * ⟪b j, y⟫_ℝ := by
  simp only [outerProductForm, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    innerSL_apply_apply, smul_smul]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj; simp [hj.symm]
    · simp
  · intro i' _ hi; simp [hi.symm]
  · simp

/-- `x ⊗ y` acts as `z ↦ ⟨y, z⟩ x`. -/
theorem covOperator_outerProductForm (b : OrthonormalBasis κ ℝ E) (x y z : E) :
    covOperator b (outerProductForm b x y) z = ⟪y, z⟫_ℝ • x := by
  simp only [covOperator, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    innerSL_apply_apply, smul_smul]
  have h1 : ∀ i j, (EuclideanSpace.proj (i, j) : EuclideanSpace ℝ (κ × κ) →L[ℝ] ℝ) (outerProductForm b x y) =
      ⟪b i, x⟫_ℝ * ⟪b j, y⟫_ℝ := outerProductForm_apply b x y
  have h2 : ∑ j, ⟪b j, y⟫_ℝ * ⟪b j, z⟫_ℝ = ⟪y, z⟫_ℝ := by
    simpa only [real_inner_comm y] using b.sum_inner_mul_inner y z
  simp_rw [h1, mul_assoc]
  calc _ = ∑ i, ⟪y, z⟫_ℝ • ⟪b i, x⟫_ℝ • b i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_smul, ← Finset.mul_sum, h2, smul_smul, mul_comm]
    _ = _ := by rw [← Finset.smul_sum, b.sum_repr']

/-- The covariance operator of the target gives the second moments of the sum: `⟨u, Ω v⟩ = E ⟨u, S⟩ ⟨v, S⟩`
with `S = ∑ₜ X t`. -/
theorem inner_covOperator_rowSumCovariance {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P : Measure Ω₀}
    (b : OrthonormalBasis κ ℝ E) {I : Finset ℤ} {X : ℤ → Ω₀ → E} (hX : ∀ t ∈ I, MemLp (X t) 2 P) (u v : E) :
    ⟪u, covOperator b (rowSumCovariance P I (outerProductForm b) X) v⟫_ℝ =
      ∫ ω, ⟪u, ∑ t ∈ I, X t ω⟫_ℝ * ⟪v, ∑ t ∈ I, X t ω⟫_ℝ ∂P := by
  have hS : MemLp (fun ω => ∑ t ∈ I, X t ω) 2 P := memLp_finsetSum _ hX
  have hi : Integrable (fun ω => outerProductForm b (∑ t ∈ I, X t ω) (∑ t ∈ I, X t ω)) P :=
    memLp_one_iff_integrable.1 ((outerProductForm b).memLp_of_bilin 1 hS hS)
  let L : EuclideanSpace ℝ (κ × κ) →L[ℝ] ℝ :=
    (innerSL ℝ u).comp ((ContinuousLinearMap.apply ℝ E v).comp (covOperator b))
  have h := L.integral_comp_comm hi
  have hL : ∀ x y, L (outerProductForm b x y) = ⟪u, x⟫_ℝ * ⟪v, y⟫_ℝ := fun x y => by
    change ⟪u, covOperator b (outerProductForm b x y) v⟫_ℝ = _
    rw [covOperator_outerProductForm, inner_smul_right, real_inner_comm v y, mul_comm]
  simp only [hL] at h
  rw [h, ← rowSumCovariance_eq_integral (outerProductForm b) hX]
  rfl

end Operator

/-! ### The Wald statistic with a kernel estimator -/

section Kernel

variable [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {X X' : ∀ n, ℤ → Ω n → E}

/-- Under `ShortRange` the sums `∑ₜ X t` are bounded in probability. -/
theorem ShortRange.boundedInProb_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : ∀ n, ℤ → Ω n → E} (hX : ShortRange l μ I c X) :
    BoundedInProb μ (fun n ω => ∑ t ∈ I n, X n t ω) l := by
  obtain ⟨T, hT0, hT⟩ := hX.exists_integral_gramSum_le
  have e : ∀ n ω, gramSum (I n) (fun _ => (1 : ℝ)) (fun t => X n t ω) = ‖∑ t ∈ I n, X n t ω‖ ^ 2 := fun n ω => by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp [gramSum, inner_sum]
  have h1 : BoundedInProb μ (fun n ω => ‖∑ t ∈ I n, X n t ω‖ ^ 2) l := by
    refine .of_integral_norm_le (fun n => ?_) (T := 1 * T) (.of_forall fun n => ?_)
    · simp_rw [← e]; exact integrable_gramSum _ (hX.memLp n)
    · simp_rw [norm_pow, norm_norm, ← e]
      exact hT n _ 1 (fun _ _ => by simp) zero_le_one
  refine h1.sqrt.mono (.of_forall fun n => .of_forall fun ω => ?_)
  rw [Real.sqrt_sq (norm_nonneg _), norm_norm]

/-- **The Wald statistic with a kernel estimator of the long-run variance.** If the estimator is consistent and
the long-run variances stay away from singularity, then the feasible statistic is close to the infeasible one. -/
theorem ShortRange.tendstoInProb_wald_kernel {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hX : ShortRange l μ I c X) (b : OrthonormalBasis κ ℝ E) {k : ℝ → ℝ} {β : ∀ n, Ω n → ℝ}
    (hcons : TendstoInProb μ (fun n ω => kernelEstimator k (I n) (outerProductForm b) (β n ω) (fun t => X' n t ω) -
      rowSumCovariance (μ n) (I n) (outerProductForm b) (X n)) l)
    {a : ℝ} (hu : ∀ᶠ n in l, IsUnit (covOperator b (rowSumCovariance (μ n) (I n) (outerProductForm b) (X n))) ∧
      ‖Ring.inverse (covOperator b (rowSumCovariance (μ n) (I n) (outerProductForm b) (X n)))‖ ≤ a) :
    TendstoInProb μ (fun n ω =>
      ⟪∑ t ∈ I n, X n t ω, Ring.inverse (covOperator b
        (kernelEstimator k (I n) (outerProductForm b) (β n ω) fun t => X' n t ω)) (∑ t ∈ I n, X n t ω)⟫_ℝ -
      ⟪∑ t ∈ I n, X n t ω, Ring.inverse (covOperator b
        (rowSumCovariance (μ n) (I n) (outerProductForm b) (X n))) (∑ t ∈ I n, X n t ω)⟫_ℝ) l := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  refine tendstoInProb_wald_sub hX.boundedInProb_sum ?_ (hu.mono fun n hn => .of_forall fun _ => hn.1) ?_
  · refine (hcons.const_smul ‖covOperator b‖).mono (.of_forall fun n => .of_forall fun ω => ?_)
    rw [← map_sub, norm_smul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    congr 1
    exact (norm_norm _).symm
  · refine fun δ hδ => ⟨|a| + 1, by positivity, hu.mono fun n hn => ?_⟩
    have : {ω : Ω n | |a| + 1 ≤ ‖Ring.inverse (covOperator b
        (rowSumCovariance (μ n) (I n) (outerProductForm b) (X n)))‖} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => by
        have h1 : |a| + 1 ≤ _ := hω
        linarith [hn.2, le_abs_self a]
    rw [this, measure_empty]; exact zero_le

end Kernel

end LongRunVariance
