/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Comparison
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.PSeries

/-!
# Sufficient conditions for short-range dependence

`ShortRange` is checked through the projections
`innovationProj μ ℱ X t j = E[X t | ℱ (t + j)] - E[X t | ℱ (t + j - 1)]`, for one filtration per row.
The scores need not be adapted to it.

## Main results

* `sum_setIntegral_proj_le`: the projections inherit uniform integrability from the scores, so that it is
  assumed for the scores only.
* `exists_shortRange_of_innovationProj`: the general criterion.
* `exists_shortRange_of_summable`: **Hannan's condition**: `‖innovationProj μ ℱ X t j‖₂ ≤ δ j * c t` with
  `∑ⱼ δ j < ∞`. Martingale differences (`exists_shortRange_of_martingaleDifference`) are the case where one
  projection is nonzero.
* `exists_shortRange_of_mixingale`: **mixingales**: `‖E[X t | ℱ (t - m)]‖₂ ≤ c t * ζ m` and
  `‖X t - E[X t | ℱ (t + m)]‖₂ ≤ c t * ζ (m + 1)`, under a summability condition on `ζ`.
* `exists_shortRange_of_mixingale_rpow`: mixingales of size `-1/2`, that is, `ζ m = O(m ^ (-1/2 - ε))`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

section OneRow

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The conditional expectation is self-adjoint. -/
theorem integral_inner_condExp {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f g : Ω → E} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (hgm : StronglyMeasurable[m] g) :
    ∫ ω, ⟪f ω, g ω⟫_ℝ ∂μ = ∫ ω, ⟪(μ[f | m]) ω, g ω⟫_ℝ ∂μ := by
  have h := condExp_bilin_of_stronglyMeasurable_right (innerSL ℝ) hgm
    (integrable_inner_of_memLp hf hg) (hf.integrable (by norm_num)) (m := m) (μ := μ)
  rw [← integral_condExp hm]
  exact integral_congr_ae h

theorem integral_sub_two_mul_add {a b c : Ω → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) :
    ∫ ω, (a ω - 2 * b ω + c ω) ∂μ = ∫ ω, a ω ∂μ - 2 * ∫ ω, b ω ∂μ + ∫ ω, c ω ∂μ := by
  have h1 := integral_add (ha.sub (hb.const_mul 2)) hc
  have h2 := integral_sub ha (hb.const_mul 2)
  rw [integral_const_mul] at h2
  rw [← h2]
  exact h1

/-- Pythagoras for nested conditional expectations. -/
theorem integral_norm_condExp_sub_sq {m₁ m₂ : MeasurableSpace Ω} (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ) {f : Ω → E}
    (hf : MemLp f 2 μ) :
    ∫ ω, ‖(μ[f | m₂]) ω - (μ[f | m₁]) ω‖ ^ 2 ∂μ =
      ∫ ω, ‖(μ[f | m₂]) ω‖ ^ 2 ∂μ - ∫ ω, ‖(μ[f | m₁]) ω‖ ^ 2 ∂μ := by
  have hu : MemLp (μ[f | m₂]) 2 μ := hf.condExp one_le_two
  have hv : MemLp (μ[f | m₁]) 2 μ := hf.condExp one_le_two
  have h3 : ∫ ω, ⟪(μ[f | m₂]) ω, (μ[f | m₁]) ω⟫_ℝ ∂μ = ∫ ω, ‖(μ[f | m₁]) ω‖ ^ 2 ∂μ := by
    rw [integral_inner_condExp (h12.trans h2) hu hv stronglyMeasurable_condExp]
    refine integral_congr_ae ?_
    filter_upwards [condExp_condExp_of_le (f := f) (μ := μ) h12 h2] with ω hω
    rw [hω, real_inner_self_eq_norm_sq]
  have e : ∀ ω, ‖(μ[f | m₂]) ω - (μ[f | m₁]) ω‖ ^ 2 = ‖(μ[f | m₂]) ω‖ ^ 2 -
      2 * ⟪(μ[f | m₂]) ω, (μ[f | m₁]) ω⟫_ℝ + ‖(μ[f | m₁]) ω‖ ^ 2 := fun ω => norm_sub_sq_real _ _
  simp_rw [e]
  rw [integral_sub_two_mul_add hu.norm.integrable_sq (integrable_inner_of_memLp hu hv)
    hv.norm.integrable_sq, h3]
  ring

/-- Pythagoras for a variable and its conditional expectation. -/
theorem integral_norm_sub_condExp_sq {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → E}
    (hf : MemLp f 2 μ) :
    ∫ ω, ‖f ω - (μ[f | m]) ω‖ ^ 2 ∂μ = ∫ ω, ‖f ω‖ ^ 2 ∂μ - ∫ ω, ‖(μ[f | m]) ω‖ ^ 2 ∂μ := by
  have hv : MemLp (μ[f | m]) 2 μ := hf.condExp one_le_two
  have h3 : ∫ ω, ⟪f ω, (μ[f | m]) ω⟫_ℝ ∂μ = ∫ ω, ‖(μ[f | m]) ω‖ ^ 2 ∂μ := by
    rw [integral_inner_condExp hm hf hv stronglyMeasurable_condExp]
    simp_rw [real_inner_self_eq_norm_sq]
  simp_rw [norm_sub_sq_real]
  rw [integral_sub_two_mul_add hf.norm.integrable_sq (integrable_inner_of_memLp hf hv)
    hv.norm.integrable_sq, h3]
  ring

/-- The projection of `X t` on the innovations at `t + j`. -/
noncomputable def innovationProj (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → E) (t j : ℤ) : Ω → E :=
  fun ω => (μ[X t | ℱ (t + j)]) ω - (μ[X t | ℱ (t + j - 1)]) ω

variable {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → E}

theorem memLp_innovationProj {t : ℤ} (hX : MemLp (X t) 2 μ) (j : ℤ) : MemLp (innovationProj μ ℱ X t j) 2 μ :=
  (hX.condExp one_le_two).sub (hX.condExp one_le_two)

theorem isMartingaleDifference_innovationProj {I : Finset ℤ} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) (j : ℤ) :
    IsMartingaleDifference μ ℱ I j fun t => innovationProj μ ℱ X t j where
  memLp t ht := memLp_innovationProj (hX t ht) j
  stronglyMeasurable t _ := stronglyMeasurable_condExp.sub
    (stronglyMeasurable_condExp.mono (ℱ.mono (by omega)))
  condExp_eq_zero t ht := by
    have h1 := condExp_condExp_of_le (f := X t) (μ := μ) (ℱ.mono (show t + j - 1 ≤ t + j by omega))
      (ℱ.le (t + j))
    have h2 := condExp_condExp_of_le (f := X t) (μ := μ) (le_refl (ℱ (t + j - 1))) (ℱ.le (t + j - 1))
    have h3 := condExp_sub (μ := μ) (m := ℱ (t + j - 1)) (f := μ[X t | ℱ (t + j)])
      (g := μ[X t | ℱ (t + j - 1)]) integrable_condExp integrable_condExp
    filter_upwards [h1, h2, h3] with ω e1 e2 e3
    refine e3.trans ?_
    rw [Pi.sub_apply, e1, e2, sub_self, Pi.zero_apply]

theorem integral_norm_innovationProj_sq {t : ℤ} (hX : MemLp (X t) 2 μ) (j : ℤ) :
    ∫ ω, ‖innovationProj μ ℱ X t j ω‖ ^ 2 ∂μ = ∫ ω, ‖(μ[X t | ℱ (t + j)]) ω‖ ^ 2 ∂μ -
      ∫ ω, ‖(μ[X t | ℱ (t + j - 1)]) ω‖ ^ 2 ∂μ :=
  integral_norm_condExp_sub_sq (ℱ.mono (by omega)) (ℱ.le _) hX

theorem sum_innovationProj (t : ℤ) (M : ℕ) (ω : Ω) : ∑ j ∈ Finset.Icc (-M : ℤ) M, innovationProj μ ℱ X t j ω =
    (μ[X t | ℱ (t + M)]) ω - (μ[X t | ℱ (t - M - 1)]) ω := by
  induction M with
  | zero => simp [innovationProj]
  | succ M ih =>
    have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-M : ℤ) M)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih, innovationProj, innovationProj]
    rw [show t + -((M + 1 : ℕ) : ℤ) = t - M - 1 by push_cast; ring,
      show t + ((M + 1 : ℕ) : ℤ) - 1 = t + M by push_cast; ring,
      show t - ((M + 1 : ℕ) : ℤ) - 1 = t - M - 1 - 1 by push_cast; ring]
    abel

/-- The projections reconstruct `X t` if `X t` is approximated by its conditional expectation given the
far future of the filtration, and is asymptotically unpredictable from the far past. -/
theorem tendsto_integral_norm_sub_sum_innovationProj {t : ℤ} (hX : MemLp (X t) 2 μ)
    (h1 : Tendsto (fun m : ℕ => ∫ ω, ‖X t ω - (μ[X t | ℱ (t + m)]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun m : ℕ => ∫ ω, ‖(μ[X t | ℱ (t - m)]) ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun M : ℕ => ∫ ω, ‖X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, innovationProj μ ℱ X t j ω‖ ^ 2 ∂μ)
      atTop (𝓝 0) := by
  have h3 := (h1.const_mul 2).add ((h2.comp (tendsto_add_atTop_nat 1)).const_mul 2)
  simp only [mul_zero, add_zero] at h3
  refine squeeze_zero (fun M => integral_nonneg fun ω => sq_nonneg _) (fun M => ?_) h3
  have h4 := integral_norm_add_sq_le (hX.sub (hX.condExp (m := ℱ (t + M)) one_le_two))
    (hX.condExp (m := ℱ (t - M - 1)) one_le_two)
  simp only [Function.comp, sum_innovationProj]
  rw [show t - ((M + 1 : ℕ) : ℤ) = t - M - 1 by push_cast; ring]
  refine le_trans (le_of_eq ?_) h4
  congr 1; ext ω
  rw [Pi.sub_apply, sub_sub_eq_add_sub, sub_add_eq_add_sub]

/-- The truncated second moments of a projection are bounded by those of the variable. -/
theorem setIntegral_innovationProj_le {t : ℤ} (hX : MemLp (X t) 2 μ) (j : ℤ) {L : ℝ} (hL : 0 ≤ L) :
    ∫ ω in {ω | 4 * L < ‖innovationProj μ ℱ X t j ω‖}, ‖innovationProj μ ℱ X t j ω‖ ^ 2 ∂μ ≤
      4 * ∫ ω in {ω | L < ‖X t ω‖}, ‖X t ω‖ ^ 2 ∂μ := by
  -- replace `X t` by a strongly measurable version
  wlog hXm : StronglyMeasurable (X t) generalizing X
  · obtain ⟨Y, hYm, hY⟩ := hX.aestronglyMeasurable
    have h := this (X := fun _ => Y) (hX.ae_eq hY) hYm
    have e : innovationProj μ ℱ (fun _ => Y) t j =ᵐ[μ] innovationProj μ ℱ X t j := by
      filter_upwards [condExp_congr_ae (m := ℱ (t + j)) hY, condExp_congr_ae (m := ℱ (t + j - 1)) hY]
        with ω e1 e2
      rw [innovationProj, innovationProj, e1, e2]
    have key : ∀ {f g : Ω → E} {K : ℝ}, f =ᵐ[μ] g → ∫ ω in {ω | K < ‖f ω‖}, ‖f ω‖ ^ 2 ∂μ =
        ∫ ω in {ω | K < ‖g ω‖}, ‖g ω‖ ^ 2 ∂μ := by
      intro f g K hfg
      have hs : {ω | K < ‖f ω‖} =ᵐ[μ] {ω | K < ‖g ω‖} := by
        filter_upwards [hfg] with ω hω
        rw [hω]
      rw [setIntegral_congr_set hs]
      exact integral_congr_ae (ae_restrict_of_ae (hfg.mono fun ω hω => by simp only [hω]))
    rwa [key e, ← key hY] at h
  set S : Set Ω := {ω | L < ‖X t ω‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hXm.norm.measurable
  set g : Ω → E := S.indicator (X t)
  set f : Ω → E := Sᶜ.indicator (X t)
  have hg : MemLp g 2 μ := hX.indicator hS.nullMeasurableSet
  have hf : MemLp f 2 μ := hX.indicator hS.compl.nullMeasurableSet
  have hfb : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ L := .of_forall fun ω => by
    by_cases h : ω ∈ S
    · simp [f, h, hL]
    · simp only [f, Set.indicator_of_mem (show ω ∈ Sᶜ from h)]; exact not_lt.1 h
  have hfg : X t = f + g := (Set.indicator_compl_add_self S (X t)).symm
  have hD : innovationProj μ ℱ X t j =ᵐ[μ] fun ω => innovationProj μ ℱ (fun _ => f) t j ω + innovationProj μ ℱ (fun _ => g) t j ω := by
    have h1 := condExp_add (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) (ℱ (t + j)) (μ := μ)
    have h2 := condExp_add (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) (ℱ (t + j - 1))
      (μ := μ)
    filter_upwards [h1, h2] with ω e1 e2
    simp only [innovationProj]
    rw [hfg, e1, e2, Pi.add_apply, Pi.add_apply]; abel
  have hDf : ∀ᵐ ω ∂μ, ‖innovationProj μ ℱ (fun _ => f) t j ω‖ ≤ 2 * L := by
    filter_upwards [ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ (t + j)) hfb,
      ae_bdd_norm_condExp_of_ae_bdd_norm (m := ℱ (t + j - 1)) hfb] with ω e1 e2
    exact (norm_sub_le _ _).trans (by linarith)
  have hgL := memLp_innovationProj (ℱ := ℱ) (X := fun _ => g) (t := t) hg j
  calc ∫ ω in {ω | 4 * L < ‖innovationProj μ ℱ X t j ω‖}, ‖innovationProj μ ℱ X t j ω‖ ^ 2 ∂μ ≤
        ∫ ω in {ω | 4 * L < ‖innovationProj μ ℱ X t j ω‖}, 4 * ‖innovationProj μ ℱ (fun _ => g) t j ω‖ ^ 2 ∂μ := by
        have hDm : StronglyMeasurable (innovationProj μ ℱ X t j) :=
          (stronglyMeasurable_condExp.mono (ℱ.le _)).sub (stronglyMeasurable_condExp.mono (ℱ.le _))
        refine setIntegral_mono_on_ae (memLp_innovationProj hX j).norm.integrable_sq.integrableOn
          (hgL.norm.integrable_sq.const_mul 4).integrableOn
          (measurableSet_lt measurable_const hDm.norm.measurable) ?_
        filter_upwards [hD, hDf] with ω e1 e2 (e3 : _ < _)
        rw [e1] at e3 ⊢
        have := norm_add_le (innovationProj μ ℱ (fun _ => f) t j ω) (innovationProj μ ℱ (fun _ => g) t j ω)
        nlinarith [norm_nonneg (innovationProj μ ℱ (fun _ => f) t j ω + innovationProj μ ℱ (fun _ => g) t j ω)]
    _ ≤ ∫ ω, 4 * ‖innovationProj μ ℱ (fun _ => g) t j ω‖ ^ 2 ∂μ :=
        setIntegral_le_integral (hgL.norm.integrable_sq.const_mul 4) (.of_forall fun _ => by positivity)
    _ ≤ 4 * ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_norm_innovationProj_sq (X := fun _ => g) (t := t) hg]
        have h1 := integral_norm_condExp_sq_le hg (ℱ (t + j))
        have h2 : 0 ≤ ∫ ω, ‖(μ[g | ℱ (t + j - 1)]) ω‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
        linarith
    _ = 4 * ∫ ω in S, ‖X t ω‖ ^ 2 ∂μ := by
        rw [← integral_indicator hS]
        congr 2; ext ω
        by_cases h : ω ∈ S
        · simp only [g, Set.indicator_of_mem h]
        · simp only [g, Set.indicator_of_notMem h]; simp

end OneRow

/-! ### Criteria for arrays -/

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : ∀ n, ℤ → Ω n → E}

/-- The squares `‖X n t‖ ^ 2` are uniformly integrable relative to `c n t ^ 2`, in the aggregate. This holds
if the family `‖X n t / c n t‖ ^ 2` is uniformly integrable and the sums `∑ₜ c n t ^ 2` are bounded. -/
def AggregateUniformIntegrable (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (I : ι → Finset ℤ) (c : ι → ℤ → ℝ)
    (X : ∀ n, ℤ → Ω n → E) : Prop :=
  ∀ η > 0, ∃ K, ∀ᶠ n in l, ∑ t ∈ I n, ∫ ω in {ω | K * c n t < ‖X n t ω‖}, ‖X n t ω‖ ^ 2 ∂μ n ≤ η

theorem AggregateUniformIntegrable.exists_nonneg (h : AggregateUniformIntegrable l μ I c X) (hc : ∀ n t, 0 ≤ c n t)
    (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n)) {η : ℝ} (hη : 0 < η) : ∃ K, 0 ≤ K ∧ ∀ᶠ n in l,
      ∑ t ∈ I n, ∫ ω in {ω | K * c n t < ‖X n t ω‖}, ‖X n t ω‖ ^ 2 ∂μ n ≤ η := by
  obtain ⟨K, hK⟩ := h η hη
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  filter_upwards [hK] with n hn
  refine (Finset.sum_le_sum fun t ht => ?_).trans hn
  refine setIntegral_mono_set (hX n t ht).norm.integrable_sq.integrableOn
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun ω hω => ?_)
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (hc n t)).trans_lt hω

/-- **The general criterion.** The weighted sums of squares of the projections are bounded by
`W * c n t ^ 2`, with one summable sequence of inverse weights `b`. -/
theorem exists_shortRange_of_innovationProj {ℱ : ∀ n, Filtration ℤ (mΩ n)} {b : ℤ → ℝ} (hb1 : ∀ j, 1 ≤ b j)
    (hbs : Summable fun j => (b j)⁻¹) {S W : ℝ} (hW : 0 ≤ W) (hc : ∀ n t, 0 ≤ c n t)
    (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n))
    (hUI : AggregateUniformIntegrable l μ I c X)
    (hfut : ∀ n, ∀ t ∈ I n, Tendsto (fun m : ℕ =>
      ∫ ω, ‖X n t ω - (μ n)[X n t | ℱ n (t + m)] ω‖ ^ 2 ∂μ n) atTop (𝓝 0))
    (hpast : ∀ n, ∀ t ∈ I n, Tendsto (fun m : ℕ =>
      ∫ ω, ‖(μ n)[X n t | ℱ n (t - m)] ω‖ ^ 2 ∂μ n) atTop (𝓝 0))
    (hsum : ∀ n, ∀ t ∈ I n, ∀ J : Finset ℤ,
      ∑ j ∈ J, b j * ∫ ω, ‖innovationProj (μ n) (ℱ n) (X n) t j ω‖ ^ 2 ∂μ n ≤ W * c n t ^ 2) :
    ∃ A, 1 ≤ A ∧ ShortRangeWith l μ ℱ I (fun n t => A * c n t) X := by
  have hA : 1 ≤ √(W + 1) := Real.one_le_sqrt.2 (by linarith)
  have hA2 : √(W + 1) ^ 2 = W + 1 := Real.sq_sqrt (by linarith)
  refine ⟨√(W + 1), hA, b, (W + 1) * S, fun n => innovationProj (μ n) (ℱ n) (X n), hb1, hbs,
    fun n t => mul_nonneg (by positivity) (hc n t), fun n => ?_, fun n => ⟨hX n, isMartingaleDifference_innovationProj (hX n),
      fun t ht J => (hsum n t ht J).trans ?_, fun t ht =>
        tendsto_integral_norm_sub_sum_innovationProj (hX n t ht) (hfut n t ht) (hpast n t ht)⟩, fun j η hη => ?_⟩
  · simp_rw [mul_pow, hA2, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hS n) (by linarith)
  · rw [mul_pow, hA2]; nlinarith [sq_nonneg (c n t)]
  · obtain ⟨K, hK0, hK⟩ := hUI.exists_nonneg hc hX (show 0 < η / 4 by positivity)
    refine ⟨4 * K, ?_⟩
    filter_upwards [hK] with n hn
    calc _ ≤ ∑ t ∈ I n, 4 * ∫ ω in {ω | K * c n t < ‖X n t ω‖}, ‖X n t ω‖ ^ 2 ∂μ n := by
          refine Finset.sum_le_sum fun t ht => ?_
          refine le_trans (setIntegral_mono_set (memLp_innovationProj (hX n t ht) j).norm.integrable_sq.integrableOn
            (.of_forall fun _ => sq_nonneg _) (.of_forall fun ω hω => ?_))
            (setIntegral_innovationProj_le (ℱ := ℱ n) (hX n t ht) j (mul_nonneg hK0 (hc n t)))
          have h1 : 4 * K * (√(W + 1) * c n t) < ‖innovationProj (μ n) (ℱ n) (X n) t j ω‖ := hω
          have h2 : 4 * (K * c n t) * 1 ≤ 4 * (K * c n t) * √(W + 1) :=
            mul_le_mul_of_nonneg_left hA (by have := mul_nonneg hK0 (hc n t); linarith)
          refine lt_of_le_of_lt ?_ h1
          calc 4 * (K * c n t) = 4 * (K * c n t) * 1 := (mul_one _).symm
            _ ≤ _ := h2
            _ = _ := by ring
      _ ≤ η := by rw [← Finset.mul_sum]; linarith

/-- **Hannan's condition.** The `L²` norms of the projections at lag `j` are at most `δ j * c n t`, with
`∑ⱼ δ j < ∞`. -/
theorem exists_shortRange_of_summable {ℱ : ∀ n, Filtration ℤ (mΩ n)} {δ : ℤ → ℝ} (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ : Summable δ) {S : ℝ} (hc : ∀ n t, 0 ≤ c n t)
    (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n))
    (hUI : AggregateUniformIntegrable l μ I c X)
    (hfut : ∀ n, ∀ t ∈ I n, Tendsto (fun m : ℕ =>
      ∫ ω, ‖X n t ω - (μ n)[X n t | ℱ n (t + m)] ω‖ ^ 2 ∂μ n) atTop (𝓝 0))
    (hpast : ∀ n, ∀ t ∈ I n, Tendsto (fun m : ℕ =>
      ∫ ω, ‖(μ n)[X n t | ℱ n (t - m)] ω‖ ^ 2 ∂μ n) atTop (𝓝 0))
    (hproj : ∀ n, ∀ t ∈ I n, ∀ j,
      ∫ ω, ‖innovationProj (μ n) (ℱ n) (X n) t j ω‖ ^ 2 ∂μ n ≤ (δ j * c n t) ^ 2) :
    ∃ A, 1 ≤ A ∧ ShortRangeWith l μ ℱ I (fun n t => A * c n t) X := by
  obtain ⟨ρ, hρ0, s, hρs, -⟩ := NNReal.exists_pos_sum_of_countable (one_ne_zero (α := NNReal)) ℤ
  have hρs' : Summable fun j => (ρ j : ℝ) := NNReal.summable_coe.2 hρs.summable
  set e : ℤ → ℝ := fun j => δ j + ρ j with he
  have he0 : ∀ j, 0 < e j := fun j => add_pos_of_nonneg_of_pos (hδ0 j) (by exact_mod_cast hρ0 j)
  have hes : Summable e := hδ.add hρs'
  set T := ∑' j, e j
  have hT : ∀ j, e j ≤ T := fun j => hes.le_tsum j fun i _ => (he0 i).le
  have hT0 : 0 < T := (he0 0).trans_le (hT 0)
  refine exists_shortRange_of_innovationProj (b := fun j => T / e j) (W := T * ∑' j, δ j)
    (fun j => (one_le_div (he0 j)).2 (hT j)) ?_ (mul_nonneg hT0.le (tsum_nonneg hδ0)) hc hS hX hUI
    hfut hpast fun n t ht J => ?_
  · simp_rw [inv_div]; exact hes.div_const T
  · calc _ ≤ ∑ j ∈ J, T * c n t ^ 2 * δ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (mul_le_mul_of_nonneg_left (hproj n t ht j) (div_nonneg hT0.le (he0 j).le)).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (he0 j)]
          have h1 : δ j ≤ e j := le_add_of_nonneg_right (ρ j).2
          have h2 : 0 ≤ T * c n t ^ 2 * δ j := by have := hδ0 j; positivity
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]
      _ ≤ T * c n t ^ 2 * ∑' j, δ j := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hδ.sum_le_tsum J fun i _ => hδ0 i) (by positivity)
      _ = _ := by ring

/-- Summation by parts for a decreasing sequence. -/
theorem sum_mul_sub_le {β q : ℕ → ℝ} (hβ : Monotone β) (hβ0 : 0 ≤ β 0) (hq : ∀ m, 0 ≤ q m) {ζ : ℕ → ℝ}
    {a : ℝ} (hqζ : ∀ m, q m ≤ a * ζ m) (M : ℕ) :
    ∑ m ∈ Finset.range M, β m * (q m - q (m + 1)) ≤
      a * (β 0 * ζ 0 + ∑ m ∈ Finset.range M, (β (m + 1) - β m) * ζ (m + 1)) := by
  have h1 : ∑ m ∈ Finset.range M, β m * (q m - q (m + 1)) + β M * q M =
      β 0 * q 0 + ∑ m ∈ Finset.range M, (β (m + 1) - β m) * q (m + 1) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ← ih]; ring
  have h2 : 0 ≤ β M * q M := mul_nonneg (hβ0.trans (hβ (Nat.zero_le M))) (hq M)
  have h3 : ∑ m ∈ Finset.range M, (β (m + 1) - β m) * q (m + 1) ≤
      a * ∑ m ∈ Finset.range M, (β (m + 1) - β m) * ζ (m + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have := mul_le_mul_of_nonneg_left (hqζ (m + 1)) (sub_nonneg.2 (hβ (Nat.le_succ m)))
    linarith
  have h4 := mul_le_mul_of_nonneg_left (hqζ 0) hβ0
  linarith

/-- **Mixingales.** The condition on `ζ` holds for size `-1/2` (`exists_shortRange_of_mixingale_rpow`). -/
theorem exists_shortRange_of_mixingale {ℱ : ∀ n, Filtration ℤ (mΩ n)} {ζ β : ℕ → ℝ} (hβ : Monotone β)
    (hβ1 : 1 ≤ β 0) (hβs : Summable fun m => (β m)⁻¹)
    (hβζ : Summable fun m => (β (m + 1) - β m) * ζ (m + 1) ^ 2) (hζ : Tendsto ζ atTop (𝓝 0))
    {S : ℝ} (hc : ∀ n t, 0 ≤ c n t)
    (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n))
    (hUI : AggregateUniformIntegrable l μ I c X)
    (hfut : ∀ n, ∀ t ∈ I n, ∀ m : ℕ,
      ∫ ω, ‖X n t ω - (μ n)[X n t | ℱ n (t + m)] ω‖ ^ 2 ∂μ n ≤ (c n t * ζ (m + 1)) ^ 2)
    (hpast : ∀ n, ∀ t ∈ I n, ∀ m : ℕ,
      ∫ ω, ‖(μ n)[X n t | ℱ n (t - m)] ω‖ ^ 2 ∂μ n ≤ (c n t * ζ m) ^ 2) :
    ∃ A, 1 ≤ A ∧ ShortRangeWith l μ ℱ I (fun n t => A * c n t) X := by
  have hβ1' : ∀ m, 1 ≤ β m := fun m => hβ1.trans (hβ (Nat.zero_le m))
  set V := ∑' m, (β (m + 1) - β m) * ζ (m + 1) ^ 2
  have hV0 : ∀ m, 0 ≤ (β (m + 1) - β m) * ζ (m + 1) ^ 2 := fun m =>
    mul_nonneg (sub_nonneg.2 (hβ (Nat.le_succ m))) (sq_nonneg _)
  have hV : 0 ≤ V := tsum_nonneg hV0
  have hlim : ∀ (a : ℝ) (f : ℕ → ℝ), Tendsto f atTop (𝓝 0) → Tendsto (fun m => (a * f m) ^ 2) atTop (𝓝 0) := by
    intro a f hf
    simpa using (hf.const_mul a).pow 2
  refine exists_shortRange_of_innovationProj (b := fun j => β j.natAbs) (ℱ := ℱ)
    (W := (β 0 * ζ 0 ^ 2 + V) + (β 1 * ζ 1 ^ 2 + V)) (fun j => hβ1' _) ?_ ?_ hc hS hX hUI
    (fun n t ht => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (hfut n t ht)
      (hlim _ _ (hζ.comp (tendsto_add_atTop_nat 1))))
    (fun n t ht => squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (hpast n t ht)
      (hlim _ _ hζ)) fun n t ht J => ?_
  · refine Summable.of_nat_of_neg ?_ ?_ <;> simpa using hβs
  · have := hβ1' 1; positivity
  set Q : ℤ → ℝ := fun j => ∫ ω, ‖(μ n)[X n t | ℱ n (t + j)] ω‖ ^ 2 ∂μ n with hQ
  have hp : ∀ j, ∫ ω, ‖innovationProj (μ n) (ℱ n) (X n) t j ω‖ ^ 2 ∂μ n = Q j - Q (j - 1) := fun j => by
    rw [integral_norm_innovationProj_sq (hX n t ht), hQ]
    simp only [add_sub_assoc]
  have hp0 : ∀ j, 0 ≤ Q j - Q (j - 1) := fun j => (hp j) ▸ integral_nonneg fun _ => sq_nonneg _
  have hQ0 : ∀ j, 0 ≤ Q j := fun j => integral_nonneg fun _ => sq_nonneg _
  set R := ∫ ω, ‖X n t ω‖ ^ 2 ∂μ n with hR
  have hRQ : ∀ m : ℕ, ∫ ω, ‖X n t ω - (μ n)[X n t | ℱ n (t + m)] ω‖ ^ 2 ∂μ n = R - Q m := fun m =>
    integral_norm_sub_condExp_sq ((ℱ n).le _) (hX n t ht)
  simp_rw [hp]
  obtain ⟨M, hM⟩ : ∃ M : ℕ, J ⊆ Finset.Icc (-M : ℤ) M :=
    (tendsto_Icc_atTop.eventually (eventually_ge_atTop J)).exists
  have hback := sum_mul_sub_le hβ (zero_le_one.trans hβ1) (q := fun m => Q (-m)) (fun m => hQ0 _)
    (a := c n t ^ 2) (ζ := fun m => ζ m ^ 2) (fun m => by
      have := hpast n t ht m
      rw [mul_pow] at this
      simpa only [hQ, sub_eq_add_neg] using this) (M + 1)
  have hforw := sum_mul_sub_le (β := fun m => β (m + 1)) (fun a b h => hβ (by omega))
    (zero_le_one.trans (hβ1' 1)) (q := fun m : ℕ => R - Q m)
    (fun m => (hRQ m) ▸ integral_nonneg fun _ => sq_nonneg _)
    (a := c n t ^ 2) (ζ := fun m => ζ (m + 1) ^ 2) (fun m => by
      have := hfut n t ht m
      rwa [mul_pow, hRQ] at this) M
  have hsplit : ∑ j ∈ Finset.Icc (-M : ℤ) M, β j.natAbs * (Q j - Q (j - 1)) =
      ∑ m ∈ Finset.range (M + 1), β m * (Q (-m) - Q (-((m + 1 : ℕ) : ℤ))) +
        ∑ m ∈ Finset.range M, β (m + 1) * ((R - Q m) - (R - Q ((m + 1 : ℕ) : ℤ))) := by
    clear hback hforw hM
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-M : ℤ) M)) := by
        ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih,
        Finset.sum_range_succ _ (M + 1),
        Finset.sum_range_succ (fun m : ℕ => β (m + 1) * ((R - Q m) - (R - Q ((m + 1 : ℕ) : ℤ)))) M,
        Int.natAbs_neg, Int.natAbs_natCast,
        show -((M + 1 : ℕ) : ℤ) - 1 = -((M + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
        show ((M + 1 : ℕ) : ℤ) - 1 = M by push_cast; ring]
      ring
  have hs1 := hβζ.sum_le_tsum (Finset.range (M + 1)) fun m _ => hV0 m
  have hs2 : ∑ m ∈ Finset.range M, (β (m + 1 + 1) - β (m + 1)) * ζ (m + 1 + 1) ^ 2 ≤ V := by
    refine le_trans ?_ (hβζ.sum_le_tsum (Finset.range (M + 1)) fun m _ => hV0 m)
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (hV0 0)
  calc ∑ j ∈ J, β j.natAbs * (Q j - Q (j - 1)) ≤
        ∑ j ∈ Finset.Icc (-M : ℤ) M, β j.natAbs * (Q j - Q (j - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hM fun j _ _ =>
          mul_nonneg (zero_le_one.trans (hβ1' _)) (hp0 j)
    _ ≤ c n t ^ 2 * (β 0 * ζ 0 ^ 2 + V) + c n t ^ 2 * (β 1 * ζ 1 ^ 2 + V) := by
        rw [hsplit]
        refine add_le_add (hback.trans ?_) (hforw.trans ?_)
        · exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        · exact mul_le_mul_of_nonneg_left (by simpa using hs2) (sq_nonneg _)
    _ = _ := by ring

/-- **Mixingales of size `-1/2`.** -/
theorem exists_shortRange_of_mixingale_rpow {ℱ : ∀ n, Filtration ℤ (mΩ n)} {ζ : ℕ → ℝ} {C ε : ℝ} (hε : 0 < ε)
    (hζ0 : ∀ m, 0 ≤ ζ m) (hζ : ∀ m : ℕ, ζ m ≤ C * ((m : ℝ) + 1) ^ (-(1 / 2 + ε)))
    {S : ℝ} (hc : ∀ n t, 0 ≤ c n t)
    (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n))
    (hUI : AggregateUniformIntegrable l μ I c X)
    (hfut : ∀ n, ∀ t ∈ I n, ∀ m : ℕ,
      ∫ ω, ‖X n t ω - (μ n)[X n t | ℱ n (t + m)] ω‖ ^ 2 ∂μ n ≤ (c n t * ζ (m + 1)) ^ 2)
    (hpast : ∀ n, ∀ t ∈ I n, ∀ m : ℕ,
      ∫ ω, ‖(μ n)[X n t | ℱ n (t - m)] ω‖ ^ 2 ∂μ n ≤ (c n t * ζ m) ^ 2) :
    ∃ A, 1 ≤ A ∧ ShortRangeWith l μ ℱ I (fun n t => A * c n t) X := by
  have hm : ∀ m : ℕ, (0 : ℝ) < (m : ℝ) + 1 := fun m => by positivity
  have hsum : ∀ p : ℝ, 1 < p → Summable fun m : ℕ => (((m : ℝ) + 1) ^ p)⁻¹ := fun p hp => by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow_inv.2 hp)
    simpa using this
  refine exists_shortRange_of_mixingale (ζ := ζ) (β := fun m => ((m : ℝ) + 1) ^ (1 + ε))
    (fun a b h => ?_) (by simp) (hsum _ (by linarith)) ?_ ?_ hc hS hX hUI hfut hpast
  · exact Real.rpow_le_rpow (hm a).le (by have : (a : ℝ) ≤ b := by exact_mod_cast h
                                          linarith) (by linarith)
  · have h1 := ((summable_nat_add_iff 1).2 (hsum (1 + ε) (by linarith))).mul_left ((1 + ε) * C ^ 2)
    refine Summable.of_nonneg_of_le (fun m => mul_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)) (fun m => ?_) h1
    · exact Real.rpow_le_rpow (hm m).le (by push_cast; linarith) (by linarith)
    set x : ℝ := ((m + 1 : ℕ) : ℝ) + 1 with hx
    have hx1 : (m : ℝ) + 1 = x - 1 := by rw [hx]; push_cast; ring
    have hx2 : 1 < x := by rw [hx]; push_cast; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have hx0 : 0 < x := by linarith
    rw [hx1]
    have h2 : x ^ (1 + ε) - (x - 1) ^ (1 + ε) ≤ (1 + ε) * x ^ ε := by
      have hb := one_add_mul_self_le_rpow_one_add (s := -x⁻¹) (p := 1 + ε)
        (by have := inv_le_one_of_one_le₀ hx2.le; linarith) (by linarith)
      have e1 : (x - 1) ^ (1 + ε) = x ^ (1 + ε) * (1 + -x⁻¹) ^ (1 + ε) := by
        rw [← Real.mul_rpow hx0.le (by have := inv_le_one_of_one_le₀ hx2.le; linarith)]
        congr 1; field_simp; ring
      have e2 : x ^ (1 + ε) * x⁻¹ = x ^ ε := by
        rw [Real.rpow_add hx0, Real.rpow_one]; field_simp
      have h3 := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hx0.le (1 + ε))
      rw [e1]
      have e3 : x ^ (1 + ε) * (1 + (1 + ε) * -x⁻¹) = x ^ (1 + ε) - (1 + ε) * x ^ ε := by
        rw [← e2]; ring
      linarith
    have h4 : ζ (m + 1) ^ 2 ≤ C ^ 2 * x ^ (-(1 + 2 * ε)) := by
      refine (pow_le_pow_left₀ (hζ0 _) (hζ (m + 1)) 2).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast (_ ^ (-(1 / 2 + ε))), ← Real.rpow_mul hx0.le]
      congr 2; push_cast; ring
    calc _ ≤ (1 + ε) * x ^ ε * (C ^ 2 * x ^ (-(1 + 2 * ε))) :=
          mul_le_mul h2 h4 (sq_nonneg _) (by positivity)
      _ = (1 + ε) * C ^ 2 * (x ^ ε * x ^ (-(1 + 2 * ε))) := by ring
      _ = _ := by
          rw [← Real.rpow_add hx0, ← Real.rpow_neg hx0.le]
          congr 2; ring
  · have h1 : Tendsto (fun m : ℕ => C * ((m : ℝ) + 1) ^ (-(1 / 2 + ε))) atTop (𝓝 (C * 0)) :=
      ((tendsto_rpow_neg_atTop (by linarith)).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul C
    rw [mul_zero] at h1
    exact squeeze_zero hζ0 hζ h1

/-- **Martingale difference arrays**, with uniformly integrable squares. -/
theorem exists_shortRange_of_martingaleDifference {ℱ : ∀ n, Filtration ℤ (mΩ n)} {S : ℝ}
    (hc : ∀ n t, 0 ≤ c n t) (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S)
    (hX : ∀ n, IsMartingaleDifference (μ n) (ℱ n) (I n) 0 (X n))
    (hle : ∀ n, ∀ t ∈ I n, ∫ ω, ‖X n t ω‖ ^ 2 ∂μ n ≤ c n t ^ 2) (hUI : AggregateUniformIntegrable l μ I c X) :
    ∃ A, 1 ≤ A ∧ ShortRangeWith l μ ℱ I (fun n t => A * c n t) X := by
  refine exists_shortRange_of_mixingale (ℱ := ℱ) (ζ := fun m => if m = 0 then 1 else 0)
    (β := fun m => ((m : ℝ) + 1) ^ 2) (fun a b h => ?_) (by simp) ?_ ?_ ?_ hc hS (fun n => (hX n).memLp) hUI
    (fun n t ht m => ?_) fun n t ht m => ?_
  · have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp only
    gcongr
  · have := (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    simpa using this
  · simp
  · exact tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ne_atTop 0] with m hm; simp [hm])
  · have hm : StronglyMeasurable[ℱ n (t + m)] (X n t) :=
      ((hX n).stronglyMeasurable t ht).mono ((ℱ n).mono (by omega))
    rw [condExp_of_stronglyMeasurable ((ℱ n).le _) hm (((hX n).memLp t ht).integrable (by norm_num))]
    simp
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using (integral_norm_condExp_sq_le ((hX n).memLp t ht) _).trans (hle n t ht)
    · have h1 : (μ n)[X n t | ℱ n (t - m)] =ᵐ[μ n] 0 := by
        have h2 := condExp_condExp_of_le (f := X n t) (μ := μ n)
          ((ℱ n).mono (show t - m ≤ t + 0 - 1 by omega)) ((ℱ n).le _)
        have h3 := condExp_congr_ae (m := ℱ n (t - m)) ((hX n).condExp_eq_zero t ht)
        rw [condExp_zero] at h3
        exact h2.symm.trans h3
      rw [integral_congr_ae (g := fun _ => 0) (h1.mono fun ω hω => by simp [hω])]
      simp [hm.ne']

end LongRunVariance
