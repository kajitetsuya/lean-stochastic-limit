/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Projections
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Inequalities under strong mixing

`AlphaMixingLE μ m₁ m₂ a` says that the strong mixing coefficient of the two σ-algebras is at most `a`.

## Main results

* `AlphaMixingLE.integral_abs_condExp_sub_le`: `E |E[f | m₁] - E f| ≤ 4 a L` for `|f| ≤ L`.
* `AlphaMixingLE.abs_integral_mul_sub_le`: `|Cov (f, g)| ≤ 4 a K L` for `|f| ≤ K` and `|g| ≤ L`.
* `AlphaMixingLE.integral_norm_condExp_sub_sq_le`: McLeish's inequality in `L²` for variables with values
  in a finite-dimensional space and `r > 2` moments, with exponent `1 - 2 / r`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped InnerProductSpace ENNReal

namespace StrongMixing

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The strong mixing coefficient of `m₁` and `m₂` is at most `a`. -/
def AlphaMixingLE (μ : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) (a : ℝ) : Prop :=
  ∀ A B, MeasurableSet[m₁] A → MeasurableSet[m₂] B → |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ a

namespace AlphaMixingLE

variable {m₁ m₂ : MeasurableSpace Ω} {a : ℝ}

theorem symm (h : AlphaMixingLE μ m₁ m₂ a) : AlphaMixingLE μ m₂ m₁ a := fun A B hA hB => by
  rw [Set.inter_comm, mul_comm]; exact h B A hB hA

theorem mono (h : AlphaMixingLE μ m₁ m₂ a) {m₁' m₂' : MeasurableSpace Ω} (h1 : m₁' ≤ m₁) (h2 : m₂' ≤ m₂)
    {a' : ℝ} (ha : a ≤ a') : AlphaMixingLE μ m₁' m₂' a' := fun A B hA hB =>
  (h A B (h1 A hA) (h2 B hB)).trans ha

theorem nonneg (h : AlphaMixingLE μ m₁ m₂ a) : 0 ≤ a :=
  (abs_nonneg _).trans (h ∅ ∅ (@MeasurableSet.empty _ m₁) (@MeasurableSet.empty _ m₂))

variable [IsProbabilityMeasure μ]

/-- The mean absolute deviation of a conditional expectation is twice a covariance with an indicator. -/
theorem _root_.LongRunVariance.exists_integral_abs_condExp_sub_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : Integrable f μ) : ∃ A, MeasurableSet[m] A ∧
      ∫ ω, |(μ[f | m]) ω - ∫ ω, f ω ∂μ| ∂μ = 2 * (∫ ω in A, f ω ∂μ - μ.real A * ∫ ω, f ω ∂μ) := by
  set e := ∫ ω, f ω ∂μ with he
  set A := {ω | e ≤ (μ[f | m]) ω}
  have hA : MeasurableSet[m] A :=
    stronglyMeasurable_const.measurableSet_le stronglyMeasurable_condExp
  have hAm : MeasurableSet[mΩ] A := hm _ hA
  have hu : Integrable (fun ω => (μ[f | m]) ω - e) μ := integrable_condExp.sub (integrable_const _)
  have h1 : ∫ ω in A, ((μ[f | m]) ω - e) ∂μ = ∫ ω in A, f ω ∂μ - μ.real A * e := by
    rw [integral_sub integrable_condExp.integrableOn (integrable_const _), setIntegral_condExp hm hf hA]
    simp
  have h0 : ∫ ω, ((μ[f | m]) ω - e) ∂μ = 0 := by
    rw [integral_sub integrable_condExp (integrable_const _), integral_condExp hm]; simp [he]
  refine ⟨A, hA, ?_⟩
  have h2 := integral_add_compl hAm hu
  have h3 : ∫ ω in A, |(μ[f | m]) ω - e| ∂μ = ∫ ω in A, ((μ[f | m]) ω - e) ∂μ :=
    setIntegral_congr_fun hAm fun ω hω => abs_of_nonneg (sub_nonneg.2 hω)
  have h4 : ∫ ω in Aᶜ, |(μ[f | m]) ω - e| ∂μ = -∫ ω in Aᶜ, ((μ[f | m]) ω - e) ∂μ := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hAm.compl fun ω hω => abs_of_neg (sub_neg.2 (not_le.1 hω))
  rw [← integral_add_compl hAm hu.abs, h3, h4, ← h1]
  linarith

/-- The covariance with a bounded variable in terms of the conditional expectation. -/
theorem _root_.LongRunVariance.abs_integral_mul_sub_le_integral_condExp {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f) {K : ℝ} (hK : ∀ ω, |f ω| ≤ K)
    (hg : Integrable g μ) :
    |∫ ω, f ω * g ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤ K * ∫ ω, |(μ[g | m]) ω - ∫ ω, g ω ∂μ| ∂μ := by
  have hfm := hf.mono hm
  have hfb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ K := .of_forall hK
  have hfi : Integrable f μ := .of_bound hfm.aestronglyMeasurable K hfb
  have hfg : Integrable (f * g) μ := hg.bdd_mul hfm.aestronglyMeasurable hfb
  have hfc : Integrable (fun ω => f ω * (μ[g | m]) ω) μ :=
    integrable_condExp.bdd_mul hfm.aestronglyMeasurable hfb
  have h1 : ∫ ω, f ω * g ω ∂μ = ∫ ω, f ω * (μ[g | m]) ω ∂μ := by
    have := condExp_mul_of_stronglyMeasurable_left hf hfg hg
    rw [← integral_condExp hm (f := fun ω => f ω * g ω)]
    exact integral_congr_ae this
  have h2 : ∫ ω, f ω * g ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ =
      ∫ ω, f ω * ((μ[g | m]) ω - ∫ ω, g ω ∂μ) ∂μ := by
    rw [h1, ← integral_mul_const, ← integral_sub hfc (hfi.mul_const _)]
    simp only [mul_sub]
  have hu : Integrable (fun ω => (μ[g | m]) ω - ∫ ω, g ω ∂μ) μ := integrable_condExp.sub (integrable_const _)
  rw [h2, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hu.abs.const_mul K) (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hK ω) (abs_nonneg _)

theorem integral_abs_condExp_sub_le (h : AlphaMixingLE μ m₁ m₂ a) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    {f : Ω → ℝ} (hf : StronglyMeasurable[m₂] f) {L : ℝ} (hL : ∀ ω, |f ω| ≤ L) :
    ∫ ω, |(μ[f | m₁]) ω - ∫ ω, f ω ∂μ| ∂μ ≤ 4 * a * L := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL hne.some)
  have hfi : Integrable f μ := .of_bound (hf.mono h2).aestronglyMeasurable L (.of_forall hL)
  obtain ⟨A, hA, eA⟩ := exists_integral_abs_condExp_sub_eq h1 hfi
  have hAm := h1 _ hA
  have hAi : Integrable (A.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hAm
  obtain ⟨B, hB, eB⟩ := exists_integral_abs_condExp_sub_eq h2 hAi
  have hBm := h2 _ hB
  have e1 : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real A := by simp [integral_indicator hAm]
  have e2 : ∫ ω in B, A.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real (A ∩ B) := by
    rw [integral_indicator hAm, Measure.restrict_restrict hAm]; simp
  have e3 : ∫ ω, f ω * A.indicator (fun _ => (1 : ℝ)) ω ∂μ = ∫ ω in A, f ω ∂μ := by
    rw [← integral_indicator hAm]; congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω]
  have h3 := abs_integral_mul_sub_le_integral_condExp h2 hf hL hAi
  rw [e3, eB, e1, e2, mul_comm (∫ ω, f ω ∂μ)] at h3
  have h4 := (le_abs_self _).trans (h A B hA hB)
  have h5 := (le_abs_self _).trans h3
  rw [eA]
  have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 zero_le_two) hL0
  rw [mul_comm (μ.real A) (μ.real B)] at h6
  linarith

/-- The covariance inequality for bounded variables. -/
theorem abs_integral_mul_sub_le (h : AlphaMixingLE μ m₁ m₂ a) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    {f g : Ω → ℝ} (hf : StronglyMeasurable[m₁] f) (hg : StronglyMeasurable[m₂] g) {K L : ℝ}
    (hK : ∀ ω, |f ω| ≤ K) (hL : ∀ ω, |g ω| ≤ L) :
    |∫ ω, f ω * g ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤ 4 * a * K * L := by
  have hne : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK hne.some)
  have hgi : Integrable g μ := .of_bound (hg.mono h2).aestronglyMeasurable L (.of_forall hL)
  refine (abs_integral_mul_sub_le_integral_condExp h1 hf hK hgi).trans ?_
  refine (mul_le_mul_of_nonneg_left (h.integral_abs_condExp_sub_le h1 h2 hg hL) hK0).trans (le_of_eq ?_)
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The covariance inequality for bounded vectors. -/
theorem abs_integral_inner_sub_le (h : AlphaMixingLE μ m₁ m₂ a) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    {f g : Ω → E} (hf : StronglyMeasurable[m₁] f) (hg : StronglyMeasurable[m₂] g) {K L : ℝ}
    (hK : ∀ ω, ‖f ω‖ ≤ K) (hL : ∀ ω, ‖g ω‖ ≤ L) :
    |∫ ω, ⟪f ω, g ω⟫_ℝ ∂μ - ⟪∫ ω, f ω ∂μ, ∫ ω, g ω ∂μ⟫_ℝ| ≤
      Module.finrank ℝ E * (4 * a * K * L) := by
  let b := stdOrthonormalBasis ℝ E
  have hfi : Integrable f μ := .of_bound (hf.mono h1).aestronglyMeasurable K (.of_forall hK)
  have hgi : Integrable g μ := .of_bound (hg.mono h2).aestronglyMeasurable L (.of_forall hL)
  have hfb : ∀ i ω, |⟪b i, f ω⟫_ℝ| ≤ K := fun i ω =>
    (abs_real_inner_le_norm _ _).trans (by rw [b.norm_eq_one, one_mul]; exact hK ω)
  have hgb : ∀ i ω, |⟪b i, g ω⟫_ℝ| ≤ L := fun i ω =>
    (abs_real_inner_le_norm _ _).trans (by rw [b.norm_eq_one, one_mul]; exact hL ω)
  have hfm : ∀ i, StronglyMeasurable[m₁] fun ω => ⟪b i, f ω⟫_ℝ := fun i => stronglyMeasurable_const.inner hf
  have hgm : ∀ i, StronglyMeasurable[m₂] fun ω => ⟪b i, g ω⟫_ℝ := fun i => stronglyMeasurable_const.inner hg
  have hi : ∀ i, Integrable (fun ω => ⟪b i, f ω⟫_ℝ * ⟪b i, g ω⟫_ℝ) μ := fun i =>
    (hgi.const_inner (b i)).bdd_mul ((hfm i).mono h1).aestronglyMeasurable (.of_forall (hfb i))
  have e1 : ∀ x y : E, ⟪x, y⟫_ℝ = ∑ i, ⟪b i, x⟫_ℝ * ⟪b i, y⟫_ℝ := fun x y => by
    rw [← b.sum_inner_mul_inner x y]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [e1 (∫ ω, f ω ∂μ)]
  simp_rw [e1 (f _)]
  rw [integral_finsetSum _ fun i _ => hi i, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3 : ∀ i ∈ Finset.univ, |∫ ω, ⟪b i, f ω⟫_ℝ * ⟪b i, g ω⟫_ℝ ∂μ -
      ⟪b i, ∫ ω, f ω ∂μ⟫_ℝ * ⟪b i, ∫ ω, g ω ∂μ⟫_ℝ| ≤ 4 * a * K * L := fun i _ => by
    rw [← integral_inner hfi, ← integral_inner hgi]
    exact h.abs_integral_mul_sub_le h1 h2 (hfm i) (hgm i) (hfb i) (hgb i)
  refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
  simp

theorem _root_.LongRunVariance.inner_condExp_sub_ae_eq {m : MeasurableSpace Ω} (e : E) {f : Ω → E}
    (hfi : Integrable f μ) : (fun ω => ⟪e, (μ[f | m]) ω - ∫ ω, f ω ∂μ⟫_ℝ) =ᵐ[μ]
      fun ω => (μ[fun ω => ⟪e, f ω⟫_ℝ | m]) ω - ∫ ω, ⟪e, f ω⟫_ℝ ∂μ := by
  have h3 := (innerSL ℝ e).comp_condExp_comm hfi (m := m)
  filter_upwards [h3] with ω hω
  rw [inner_sub_right, integral_inner hfi]
  exact congrArg (· - _) hω

theorem _root_.LongRunVariance.norm_le_sum_abs_inner {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E)
    (x : E) : ‖x‖ ≤ ∑ i, |⟪b i, x⟫_ℝ| := by
  conv_lhs => rw [← b.sum_repr x]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, b.norm_eq_one, mul_one, b.repr_apply_apply, Real.norm_eq_abs]

theorem _root_.LongRunVariance.integral_norm_le_sum_abs_inner {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ E) {u : Ω → E} (hu : Integrable u μ) {C : ℝ}
    (hC : ∀ i, ∫ ω, |⟪b i, u ω⟫_ℝ| ∂μ ≤ C) : ∫ ω, ‖u ω‖ ∂μ ≤ Fintype.card κ * C := by
  have hi : ∀ i ∈ Finset.univ, Integrable (fun ω => |⟪b i, u ω⟫_ℝ|) μ := fun i _ => (hu.const_inner (b i)).abs
  have h1 : ∫ ω, ‖u ω‖ ∂μ ≤ ∫ ω, ∑ i, |⟪b i, u ω⟫_ℝ| ∂μ :=
    integral_mono hu.norm (integrable_finsetSum _ hi) fun ω => norm_le_sum_abs_inner b _
  rw [integral_finsetSum _ hi] at h1
  refine h1.trans ((Finset.sum_le_sum fun i _ => hC i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The conditional expectation of a bounded vector is close to its mean. -/
theorem integral_norm_condExp_sub_le (h : AlphaMixingLE μ m₁ m₂ a) (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ)
    {f : Ω → E} (hf : StronglyMeasurable[m₂] f) {L : ℝ} (hL : ∀ ω, ‖f ω‖ ≤ L) :
    ∫ ω, ‖(μ[f | m₁]) ω - ∫ ω, f ω ∂μ‖ ∂μ ≤ Module.finrank ℝ E * (4 * a * L) := by
  have hfi : Integrable f μ := .of_bound (hf.mono h2).aestronglyMeasurable L (.of_forall hL)
  have h3 := integral_norm_le_sum_abs_inner (stdOrthonormalBasis ℝ E) (C := 4 * a * L)
    (integrable_condExp.sub (integrable_const (∫ ω, f ω ∂μ)) :
      Integrable (fun ω => (μ[f | m₁]) ω - ∫ ω, f ω ∂μ) μ) fun i => ?_
  · rwa [Fintype.card_fin] at h3
  generalize hb : stdOrthonormalBasis ℝ E i = e
  have he : ‖e‖ = 1 := by rw [← hb]; exact (stdOrthonormalBasis ℝ E).norm_eq_one i
  change ∫ ω, |⟪e, (μ[f | m₁]) ω - ∫ ω, f ω ∂μ⟫_ℝ| ∂μ ≤ _
  rw [integral_congr_ae (g := fun ω => |(μ[fun ω => ⟪e, f ω⟫_ℝ | m₁]) ω - ∫ ω, ⟪e, f ω⟫_ℝ ∂μ|)
    ((inner_condExp_sub_ae_eq (m := m₁) e hfi).mono fun ω hω => congrArg abs hω)]
  exact h.integral_abs_condExp_sub_le h1 h2 (stronglyMeasurable_const.inner hf) fun ω =>
    (abs_real_inner_le_norm _ _).trans (by rw [he, one_mul]; exact hL ω)

/-- **McLeish's inequality** in `L²`: for `r > 2` moments, the mean squared distance of `E[f | m₁]` from
`E f` is at most a multiple of `a ^ (1 - 2 / r) * M ^ 2`, where `M` bounds the `L^r` norm. -/
theorem integral_norm_condExp_sub_sq_le (h : AlphaMixingLE μ m₁ m₂ a) (ha : 0 < a) (h1 : m₁ ≤ mΩ)
    (h2 : m₂ ≤ mΩ) {f : Ω → E} (hf : StronglyMeasurable[m₂] f) {r : ℝ} (hr : 2 < r) {M : ℝ} (hM : 0 ≤ M)
    (hfr : Integrable (fun ω => ‖f ω‖ ^ r) μ) (hfM : ∫ ω, ‖f ω‖ ^ r ∂μ ≤ M ^ r) :
    ∫ ω, ‖(μ[f | m₁]) ω - ∫ ω, f ω ∂μ‖ ^ 2 ∂μ ≤
      (16 * Module.finrank ℝ E + 2) * (a ^ (1 - 2 / r) * M ^ 2) := by
  have hfm := (hf.mono h2)
  have hr0 : 0 < r := by linarith
  have hf2 : MemLp f 2 μ := by
    have h3 : MemLp f (ENNReal.ofReal r) μ := by
      rw [← integrable_norm_rpow_iff hfm.aestronglyMeasurable (by simpa using hr0) (by simp)]
      simpa [ENNReal.toReal_ofReal hr0.le] using hfr
    exact h3.mono_exponent (by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hr.le)
  rcases hM.eq_or_lt with rfl | hM0
  · -- the variable vanishes
    rw [Real.zero_rpow hr0.ne'] at hfM
    have h3 : (fun ω => ‖f ω‖ ^ r) =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg
      (fun ω => Real.rpow_nonneg (norm_nonneg _) r) hfr).1
      (le_antisymm hfM (integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) r))
    have h4 : f =ᵐ[μ] 0 := h3.mono fun ω hω => by
      have : ‖f ω‖ ^ r = 0 := hω
      simpa using (Real.rpow_eq_zero (norm_nonneg _) hr0.ne').1 this
    have h5 : ∫ ω, f ω ∂μ = 0 := by rw [integral_congr_ae h4]; simp
    have h6 := condExp_congr_ae (m := m₁) h4
    rw [condExp_zero] at h6
    rw [integral_congr_ae (g := fun _ => 0) (h6.mono fun ω hω => by simp [hω, h5])]
    simp
  set K : ℝ := a ^ (-1 / r) * M with hK
  have hK0 : 0 < K := mul_pos (Real.rpow_pos_of_pos ha _) hM0
  set A : Set Ω := {ω | K < ‖f ω‖}
  have hA : MeasurableSet[m₂] A := stronglyMeasurable_const.measurableSet_lt hf.norm
  set g := Aᶜ.indicator f
  set g' := A.indicator f
  have hgm : StronglyMeasurable[m₂] g := hf.indicator hA.compl
  have hgK : ∀ ω, ‖g ω‖ ≤ K := fun ω => by
    by_cases hω : ω ∈ A
    · simp [g, hω, hK0.le]
    · simp only [g, Set.indicator_of_mem (show ω ∈ Aᶜ from hω)]; exact not_lt.1 hω
  have hg2 : MemLp g 2 μ := hf2.indicator (h2 _ hA.compl).nullMeasurableSet
  have hg'2 : MemLp g' 2 μ := hf2.indicator (h2 _ hA).nullMeasurableSet
  have hgg' : f = g + g' := (Set.indicator_compl_add_self A f).symm
  have hgi := hg2.integrable one_le_two
  have hg'i := hg'2.integrable one_le_two
  have hmean : ∫ ω, f ω ∂μ = ∫ ω, g ω ∂μ + ∫ ω, g' ω ∂μ := by
    rw [← integral_add hgi hg'i]; rw [hgg']; rfl
  have hsplit : ∀ᵐ ω ∂μ, (μ[f | m₁]) ω - ∫ ω, f ω ∂μ =
      ((μ[g | m₁]) ω - ∫ ω, g ω ∂μ) + ((μ[g' | m₁]) ω - ∫ ω, g' ω ∂μ) := by
    have h3 := condExp_add hgi hg'i m₁
    filter_upwards [h3] with ω hω
    rw [hmean]
    have : (μ[f | m₁]) ω = (μ[g | m₁]) ω + (μ[g' | m₁]) ω := by rw [hgg']; exact hω
    rw [this]; abel
  have m1 : MemLp (fun ω => (μ[g | m₁]) ω - ∫ ω, g ω ∂μ) 2 μ := (hg2.condExp one_le_two).sub (memLp_const _)
  have m2 : MemLp (fun ω => (μ[g' | m₁]) ω - ∫ ω, g' ω ∂μ) 2 μ :=
    (hg'2.condExp one_le_two).sub (memLp_const _)
  -- the bounded part
  have b1 : ∫ ω, ‖(μ[g | m₁]) ω - ∫ ω, g ω ∂μ‖ ^ 2 ∂μ ≤ 8 * Module.finrank ℝ E * (K ^ 2 * a) := by
    have h3 : ∀ᵐ ω ∂μ, ‖(μ[g | m₁]) ω - ∫ ω, g ω ∂μ‖ ≤ 2 * K := by
      filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := m₁) (μ := μ) (.of_forall hgK)] with ω hω
      have h4 : ‖∫ ω, g ω ∂μ‖ ≤ K := by
        simpa using norm_integral_le_of_norm_le_const (μ := μ) (.of_forall hgK)
      exact (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ ∫ ω, 2 * K * ‖(μ[g | m₁]) ω - ∫ ω, g ω ∂μ‖ ∂μ := by
          refine integral_mono_ae m1.norm.integrable_sq
            ((m1.integrable one_le_two).norm.const_mul _) (h3.mono fun ω hω => ?_)
          simp only [sq]
          exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
      _ ≤ 2 * K * (Module.finrank ℝ E * (4 * a * K)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (h.integral_norm_condExp_sub_le h1 h2 hgm hgK) (by positivity)
      _ = _ := by ring
  -- the tail
  have b2 : ∫ ω, ‖(μ[g' | m₁]) ω - ∫ ω, g' ω ∂μ‖ ^ 2 ∂μ ≤ K ^ (2 - r) * M ^ r := by
    have h3 : ∫ ω, ‖(μ[g' | m₁]) ω - ∫ ω, g' ω ∂μ‖ ^ 2 ∂μ ≤ ∫ ω, ‖g' ω‖ ^ 2 ∂μ := by
      have h4 := integral_norm_condExp_sub_sq (bot_le : (⊥ : MeasurableSpace Ω) ≤ m₁) h1 hg'2
      rw [condExp_bot] at h4
      rw [h4]
      have h5 := integral_norm_condExp_sq_le hg'2 m₁
      have h6 : 0 ≤ ∫ _ω : Ω, ‖∫ ω, g' ω ∂μ‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      linarith
    refine h3.trans ?_
    calc ∫ ω, ‖g' ω‖ ^ 2 ∂μ ≤ ∫ ω, K ^ (2 - r) * ‖f ω‖ ^ r ∂μ := by
          refine integral_mono hg'2.norm.integrable_sq (hfr.const_mul _) fun ω => ?_
          by_cases hω : ω ∈ A
          · simp only [g', Set.indicator_of_mem hω]
            have h7 : K < ‖f ω‖ := hω
            have h8 : 0 < ‖f ω‖ := hK0.trans h7
            have h9 : ‖f ω‖ ^ 2 = ‖f ω‖ ^ (2 - r) * ‖f ω‖ ^ r := by
              rw [← Real.rpow_add h8, ← Real.rpow_natCast]; congr 1; push_cast; ring
            rw [h9]
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hK0 h7.le (by linarith))
              (Real.rpow_nonneg h8.le _)
          · simp only [g', Set.indicator_of_notMem hω, norm_zero]
            have := Real.rpow_nonneg (norm_nonneg (f ω)) r
            have := Real.rpow_nonneg hK0.le (2 - r)
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            positivity
      _ ≤ _ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left hfM (Real.rpow_nonneg hK0.le _)
  have e1 : K ^ 2 * a = a ^ (1 - 2 / r) * M ^ 2 := by
    rw [hK, mul_pow, ← Real.rpow_natCast (a ^ (-1 / r)), ← Real.rpow_mul ha.le]
    have : a ^ (1 - 2 / r) = a ^ (-1 / r * ((2 : ℕ) : ℝ)) * a := by
      nth_rewrite 3 [← Real.rpow_one a]
      rw [← Real.rpow_add ha]; congr 1; push_cast; ring
    rw [this]; ring
  have e2 : K ^ (2 - r) * M ^ r = a ^ (1 - 2 / r) * M ^ 2 := by
    rw [hK, Real.mul_rpow (Real.rpow_nonneg ha.le _) hM0.le, ← Real.rpow_mul ha.le, mul_assoc,
      ← Real.rpow_add hM0, ← Real.rpow_natCast M 2]
    congr 2
    · field_simp; ring
    · push_cast; ring
  rw [integral_congr_ae (g := fun ω => ‖((μ[g | m₁]) ω - ∫ ω, g ω ∂μ) +
    ((μ[g' | m₁]) ω - ∫ ω, g' ω ∂μ)‖ ^ 2) (hsplit.mono fun ω hω => by simp only [hω])]
  refine (integral_norm_add_sq_le m1 m2).trans ?_
  rw [e1] at b1; rw [e2] at b2
  linarith

end AlphaMixingLE

end StrongMixing
