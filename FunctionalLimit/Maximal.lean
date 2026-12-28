/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Decomposition
import Mathlib.Algebra.Order.Chebyshev

/-!
# A maximal inequality for arrays that decompose into martingale differences

Doob's `L²` maximal inequality for martingales with values in a Hilbert space, and its consequence for
arrays `X t = ∑ⱼ D t j` as in `LongRunVariance.IsMartingaleDecomp`: the partial sums of `X` are close to
those of finitely many martingale difference families, uniformly over all partial sums.

A bound for a maximum is stated as the existence of a dominating function `g` with a small second
moment, `‖∑_{t ∈ I, t < k} A t‖ ≤ g` for all `k`.

## Main definitions

* `prefixSum I x k = ∑_{t ∈ I, t < k} x t`.

## Main results

* `exists_prefixSum_le`: Doob's inequality, `E g ^ 2 ≤ 4 * ∑ₜ E ‖A t‖ ^ 2`.
* `exists_sum_prefixSum_le`: the version for the sum of the maxima over finitely many families.
* `exists_prefixSum_sub_le`: uniform approximation of the partial sums of `X`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped InnerProductSpace

namespace FunctionalLimit

/-- The sum of `x t` over the `t ∈ I` with `t < k`. -/
def prefixSum {E : Type*} [AddCommMonoid E] (I : Finset ℤ) (x : ℤ → E) (k : ℤ) : E :=
  ∑ t ∈ I with t < k, x t

section Prefix

variable {E : Type*}

theorem prefixSum_add [AddCommMonoid E] (I : Finset ℤ) (x y : ℤ → E) (k : ℤ) :
    prefixSum I (fun t => x t + y t) k = prefixSum I x k + prefixSum I y k :=
  Finset.sum_add_distrib

theorem prefixSum_sub [AddCommGroup E] (I : Finset ℤ) (x y : ℤ → E) (k : ℤ) :
    prefixSum I (fun t => x t - y t) k = prefixSum I x k - prefixSum I y k :=
  Finset.sum_sub_distrib _ _

theorem prefixSum_sum [AddCommMonoid E] {β : Type*} (I : Finset ℤ) (J : Finset β) (x : β → ℤ → E)
    (k : ℤ) : prefixSum I (fun t => ∑ j ∈ J, x j t) k = ∑ j ∈ J, prefixSum I (x j) k :=
  Finset.sum_comm

theorem norm_prefixSum_le [NormedAddCommGroup E] (I : Finset ℤ) (x : ℤ → E) (k : ℤ) :
    ‖prefixSum I x k‖ ≤ ∑ t ∈ I, ‖x t‖ :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => norm_nonneg _)

theorem prefixSum_eq_of_forall_lt [AddCommMonoid E] {I : Finset ℤ} (x : ℤ → E) {k : ℤ}
    (h : ∀ t ∈ I, t < k) : prefixSum I x k = ∑ t ∈ I, x t := by
  rw [prefixSum, Finset.filter_true_of_mem h]

end Prefix

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {I : Finset ℤ} {i : ℤ} {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem _root_.LongRunVariance.IsMartingaleDifference.subset {A : ℤ → Ω → E} (hA : IsMartingaleDifference μ ℱ I i A) {J : Finset ℤ}
    (hJ : J ⊆ I) : IsMartingaleDifference μ ℱ J i A :=
  ⟨fun t ht => hA.memLp t (hJ ht), fun t ht => hA.stronglyMeasurable t (hJ ht),
    fun t ht => hA.condExp_eq_zero t (hJ ht)⟩

/-- The induction behind Doob's inequality. `g` is the running maximum of the norms and `h` is the
discrete stochastic integral of the running maximum against the norms. -/
private theorem doob_aux {A : ℤ → Ω → E} : ∀ I : Finset ℤ, IsMartingaleDifference μ ℱ I i A →
    ∃ g h : Ω → ℝ, (∀ m : ℤ, (∀ t ∈ I, t ≤ m) → StronglyMeasurable[ℱ (m + i)] g) ∧ MemLp g 2 μ ∧
      Integrable h μ ∧ 0 ≤ ∫ ω, h ω ∂μ ∧ (∀ ω k, ‖prefixSum I (fun t => A t ω) k‖ ≤ g ω) ∧
      ∀ ω, g ω ^ 2 / 2 ≤ g ω * ‖∑ t ∈ I, A t ω‖ - h ω := by
  intro I
  induction I using Finset.induction_on_max with
  | empty =>
    intro _
    exact ⟨0, 0, fun _ _ => stronglyMeasurable_zero, MemLp.zero', integrable_zero _ _ _, by simp,
      fun ω k => by simp [prefixSum], fun ω => by simp⟩
  | insert a s ha ih =>
    intro hA
    have has : a ∉ s := fun h => lt_irrefl _ (ha a h)
    obtain ⟨g, h, hgm, hg, hh, hh0, hdom, hinv⟩ := ih (hA.subset (Finset.subset_insert _ _))
    have haI := Finset.mem_insert_self a s
    have hsI : ∀ t ∈ s, t ∈ insert a s := fun t ht => Finset.mem_insert_of_mem ht
    set S : Ω → E := fun ω => ∑ t ∈ s, A t ω with hS
    have hSm : StronglyMeasurable[ℱ (a + i - 1)] S := Finset.stronglyMeasurable_fun_sum _ fun t ht =>
      (hA.stronglyMeasurable t (hsI t ht)).mono (ℱ.mono (by have := ha t ht; omega))
    have hS2 : MemLp S 2 μ := memLp_finsetSum _ fun t ht => hA.memLp t (hsI t ht)
    have hS'2 : MemLp (fun ω => A a ω + S ω) 2 μ := (hA.memLp a haI).add hS2
    have hgm' : StronglyMeasurable[ℱ (a + i - 1)] g := by
      have := hgm (a - 1) fun t ht => by have := ha t ht; omega
      rwa [show a - 1 + i = a + i - 1 by ring] at this
    have hSg : ∀ ω, ‖S ω‖ ≤ g ω := fun ω => by
      have := hdom ω a
      rwa [prefixSum_eq_of_forall_lt _ ha] at this
    have hg0 : ∀ ω, 0 ≤ g ω := fun ω => (norm_nonneg _).trans (hSg ω)
    have hprod : Integrable (fun ω => g ω * (‖A a ω + S ω‖ - ‖S ω‖)) μ :=
      hg.integrable_mul (hS'2.norm.sub hS2.norm)
    refine ⟨fun ω => max (g ω) ‖A a ω + S ω‖, fun ω => h ω + g ω * (‖A a ω + S ω‖ - ‖S ω‖),
      ?_, ?_, hh.add hprod, ?_, ?_, ?_⟩
    · intro m hm
      have ham := hm a haI
      have h1 : StronglyMeasurable[ℱ (m + i)] g := hgm'.mono (ℱ.mono (by omega))
      have h2 : StronglyMeasurable[ℱ (m + i)] fun ω => ‖A a ω + S ω‖ :=
        (((hA.stronglyMeasurable a haI).mono (ℱ.mono (by omega))).add
          (hSm.mono (ℱ.mono (by omega)))).norm
      exact @StronglyMeasurable.sup _ _ _ _ (ℱ (m + i)) _ _ _ h1 h2
    · exact hg.sup hS'2.norm
    · rw [integral_add hh hprod]
      refine add_nonneg hh0 ?_
      -- the direction of `S`, scaled by the running maximum
      let Z : Ω → E := fun ω => (g ω * ‖S ω‖⁻¹) • S ω
      have hZm : StronglyMeasurable[ℱ (a + i - 1)] Z := by
        refine StronglyMeasurable.smul (hgm'.mul ?_) hSm
        exact (measurable_inv.comp hSm.norm.measurable).stronglyMeasurable
      have hZ : MemLp Z 2 μ := by
        refine hg.of_le (hZm.mono (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω => ?_)
        simp only [Z, norm_smul, norm_mul, norm_inv, norm_norm, mul_assoc]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        exact inv_mul_le_one
      have h1 := hA.integral_bilin_eq_zero (innerSL ℝ) haI hZ hZm
      rw [← h1]
      refine integral_mono (memLp_one_iff_integrable.1 ((innerSL ℝ).memLp_of_bilin 1
        (hA.memLp a haI) hZ)) hprod fun ω => ?_
      change ⟪A a ω, (g ω * ‖S ω‖⁻¹) • S ω⟫_ℝ ≤ g ω * (‖A a ω + S ω‖ - ‖S ω‖)
      rw [real_inner_smul_right, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hg0 ω)
      rcases eq_or_ne (S ω) 0 with h0 | h0
      · simp [h0]
      · have hp : 0 < ‖S ω‖ := norm_pos_iff.2 h0
        have h2 := real_inner_le_norm (A a ω + S ω) (S ω)
        rw [inner_add_left, real_inner_self_eq_norm_sq] at h2
        rw [inv_mul_le_iff₀ hp]
        nlinarith
    · intro ω k
      by_cases hk : a < k
      · rw [prefixSum_eq_of_forall_lt _ fun t ht => ?_, Finset.sum_insert has]
        · exact le_max_right _ _
        · rcases Finset.mem_insert.1 ht with rfl | h
          exacts [hk, (ha t h).trans hk]
      · refine le_trans (le_of_eq ?_) ((hdom ω k).trans (le_max_left _ _))
        rw [prefixSum, prefixSum, Finset.filter_insert, ite_eq_right hk]
    · intro ω
      have h1 := hinv ω
      change g ω ^ 2 / 2 ≤ g ω * ‖S ω‖ - h ω at h1
      rw [Finset.sum_insert has]
      change max (g ω) ‖A a ω + S ω‖ ^ 2 / 2 ≤ max (g ω) ‖A a ω + S ω‖ * ‖A a ω + S ω‖ -
        (h ω + g ω * (‖A a ω + S ω‖ - ‖S ω‖))
      rcases le_total ‖A a ω + S ω‖ (g ω) with h2 | h2
      · rw [max_eq_left h2]; linarith
      · rw [max_eq_right h2]; nlinarith [sq_nonneg (‖A a ω + S ω‖ - g ω)]

/-- **Doob's `L²` maximal inequality** for square-integrable martingale differences in a Hilbert space,
with a dominating function in place of the maximum. -/
theorem exists_prefixSum_le {A : ℤ → Ω → E} (hA : IsMartingaleDifference μ ℱ I i A) :
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧ (∀ ω, 0 ≤ g ω) ∧ (∀ ω k, ‖prefixSum I (fun t => A t ω) k‖ ≤ g ω) ∧
      ∫ ω, g ω ^ 2 ∂μ ≤ 4 * ∑ t ∈ I, ∫ ω, ‖A t ω‖ ^ 2 ∂μ := by
  obtain ⟨g, h, -, hg, hh, hh0, hdom, hinv⟩ := doob_aux I hA
  refine ⟨g, hg, fun ω => (norm_nonneg _).trans (hdom ω 0), hdom, ?_⟩
  have h1 := hA.integral_norm_sum_sq fun _ => 1
  simp only [one_smul, one_pow, one_mul] at h1
  have hS : MemLp (fun ω => ∑ t ∈ I, A t ω) 2 μ := memLp_finsetSum _ hA.memLp
  rw [← h1]
  calc _ ≤ ∫ ω, (4 * ‖∑ t ∈ I, A t ω‖ ^ 2 - 4 * h ω) ∂μ := by
        refine integral_mono hg.integrable_sq
          ((hS.norm.integrable_sq.const_mul 4).sub (hh.const_mul 4)) fun ω => ?_
        have := hinv ω
        beta_reduce
        nlinarith [sq_nonneg (g ω - 2 * ‖∑ t ∈ I, A t ω‖)]
    _ ≤ _ := by
        rw [integral_sub (hS.norm.integrable_sq.const_mul 4) (hh.const_mul 4), integral_const_mul,
          integral_const_mul]
        linarith

section Decomp

variable {b c : ℤ → ℝ} {X : ℤ → Ω → E} {D : ℤ → ℤ → Ω → E}

theorem _root_.LongRunVariance.IsMartingaleDecomp.subset (hX : IsMartingaleDecomp μ ℱ I b c X D)
    {I' : Finset ℤ} (h : I' ⊆ I) : IsMartingaleDecomp μ ℱ I' b c X D :=
  ⟨fun t ht => hX.memLp t (h ht), fun j => (hX.isMartingaleDifference j).subset h, fun t ht => hX.sum_le t (h ht),
    fun t ht => hX.tendsto t (h ht)⟩

/-- The sum over `j ∈ J` of the maxima of the partial sums of `D · j` has a second moment of at most
`4 * ∑_{j ∈ J} 1 / b j * ∑ₜ c t ^ 2`. -/
theorem exists_sum_prefixSum_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb : ∀ j, 0 < b j) :
    ∃ g : ℤ → Ω → ℝ, (∀ j, MemLp (g j) 2 μ) ∧ (∀ j ω, 0 ≤ g j ω) ∧
      (∀ j ω k, ‖prefixSum I (fun t => D t j ω) k‖ ≤ g j ω) ∧
      ∀ J : Finset ℤ, ∫ ω, (∑ j ∈ J, g j ω) ^ 2 ∂μ ≤
        4 * (∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, c t ^ 2 := by
  choose g hg hg0 hdom hle using fun j => exists_prefixSum_le (hX.isMartingaleDifference j)
  refine ⟨g, hg, hg0, hdom, fun J => ?_⟩
  have hm : MemLp (fun ω => ∑ j ∈ J, g j ω) 2 μ := memLp_finsetSum _ fun j _ => hg j
  have hi : ∀ j ∈ J, Integrable (fun ω => b j * g j ω ^ 2) μ := fun j _ =>
    (hg j).integrable_sq.const_mul _
  calc _ ≤ ∫ ω, (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * g j ω ^ 2 ∂μ := by
        refine integral_mono hm.integrable_sq ((integrable_finsetSum _ hi).const_mul _) fun ω => ?_
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => (inv_pos.2 (hb j)).le)
          (fun j _ => mul_nonneg (hb j).le (sq_nonneg _)) fun j _ => ?_
        rw [← mul_assoc, inv_mul_cancel₀ (hb j).ne', one_mul]
    _ = (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * ∫ ω, g j ω ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ hi]
        simp_rw [integral_const_mul]
    _ ≤ (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * (4 * ∑ t ∈ I, ∫ ω, ‖D t j ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hle j) (hb j).le)
          (Finset.sum_nonneg fun j _ => (inv_pos.2 (hb j)).le)
    _ = 4 * (∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, ∑ j ∈ J, b j * ∫ ω, ‖D t j ω‖ ^ 2 ∂μ := by
        rw [Finset.sum_comm (s := I)]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => hX.sum_le t ht J)
        (mul_nonneg zero_le_four (Finset.sum_nonneg fun j _ => (inv_pos.2 (hb j)).le))

/-- **Uniform approximation of partial sums.** The largest distance between a partial sum of `X` and
that of `∑_{j ∈ J} D · j` has a second moment of at most `8 * ∑_{j ∉ J} 1 / b j * ∑ₜ c t ^ 2`, up to an
arbitrarily small `η`. -/
theorem exists_prefixSum_sub_le (hX : IsMartingaleDecomp μ ℱ I b c X D) (hb : ∀ j, 0 < b j)
    (hbs : Summable fun j => (b j)⁻¹) (J : Finset ℤ) {η : ℝ} (hη : 0 < η) :
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧ (∀ ω, 0 ≤ g ω) ∧
      (∀ ω k, ‖prefixSum I (fun t => X t ω - ∑ j ∈ J, D t j ω) k‖ ≤ g ω) ∧
      ∫ ω, g ω ^ 2 ∂μ ≤ 8 * (∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹) * ∑ t ∈ I, c t ^ 2 + η := by
  obtain ⟨g, hg, hg0, hdom, hle⟩ := exists_sum_prefixSum_le hX hb
  have h1 : Tendsto (fun M : ℕ => 2 * ((I.card : ℝ) *
      ∑ t ∈ I, ∫ ω, ‖X t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, D t j ω‖ ^ 2 ∂μ)) atTop
      (𝓝 (2 * ((I.card : ℝ) * ∑ t ∈ I, 0))) :=
    ((tendsto_finsetSum _ fun t ht => hX.tendsto t ht).const_mul _).const_mul _
  simp only [Finset.sum_const_zero, mul_zero] at h1
  obtain ⟨M, hM1, hM⟩ := ((h1.eventually (gt_mem_nhds hη)).and
    (tendsto_Icc_atTop.eventually_ge_atTop J)).exists
  set R := Finset.Icc (-M : ℤ) M
  have m1 : ∀ t ∈ I, MemLp (fun ω => X t ω - ∑ j ∈ R, D t j ω) 2 μ :=
    fun t ht => (hX.memLp t ht).sub (hX.partial_memLp _ t ht)
  have m2 : MemLp (fun ω => ∑ t ∈ I, ‖X t ω - ∑ j ∈ R, D t j ω‖) 2 μ :=
    memLp_finsetSum _ fun t ht => (m1 t ht).norm
  have m3 : MemLp (fun ω => ∑ j ∈ R \ J, g j ω) 2 μ := memLp_finsetSum _ fun j _ => hg j
  refine ⟨fun ω => ∑ t ∈ I, ‖X t ω - ∑ j ∈ R, D t j ω‖ + ∑ j ∈ R \ J, g j ω, m2.add m3,
    fun ω => add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.sum_nonneg fun j _ => hg0 j ω), fun ω k => ?_, ?_⟩
  · have e : prefixSum I (fun t => X t ω - ∑ j ∈ J, D t j ω) k =
        prefixSum I (fun t => X t ω - ∑ j ∈ R, D t j ω) k +
          ∑ j ∈ R \ J, prefixSum I (fun t => D t j ω) k := by
      rw [← prefixSum_sum, ← prefixSum_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      beta_reduce
      rw [← Finset.sum_sdiff hM]; abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (norm_prefixSum_le _ _ _)
      (norm_sum_le_of_le _ fun j _ => hdom j ω k))
  · have i1 : ∀ t ∈ I, Integrable (fun ω => ‖X t ω - ∑ j ∈ R, D t j ω‖ ^ 2) μ :=
      fun t ht => (m1 t ht).norm.integrable_sq
    calc _ ≤ ∫ ω, (2 * ((I.card : ℝ) * ∑ t ∈ I, ‖X t ω - ∑ j ∈ R, D t j ω‖ ^ 2) +
          2 * (∑ j ∈ R \ J, g j ω) ^ 2) ∂μ := by
          refine integral_mono (m2.add m3).integrable_sq
            ((((integrable_finsetSum _ i1).const_mul _).const_mul _).add
              (m3.integrable_sq.const_mul _)) fun ω => ?_
          have h2 := sq_sum_le_card_mul_sum_sq (s := I) (f := fun t => ‖X t ω - ∑ j ∈ R, D t j ω‖)
          beta_reduce
          nlinarith [sq_nonneg (∑ t ∈ I, ‖X t ω - ∑ j ∈ R, D t j ω‖ - ∑ j ∈ R \ J, g j ω)]
      _ = 2 * ((I.card : ℝ) * ∑ t ∈ I, ∫ ω, ‖X t ω - ∑ j ∈ R, D t j ω‖ ^ 2 ∂μ) +
          2 * ∫ ω, (∑ j ∈ R \ J, g j ω) ^ 2 ∂μ := by
          rw [integral_add (((integrable_finsetSum _ i1).const_mul _).const_mul _)
            (m3.integrable_sq.const_mul _), integral_const_mul, integral_const_mul,
            integral_const_mul, integral_finsetSum _ i1]
      _ ≤ _ := by
          have h3 := hle (R \ J)
          have h4 : ∑ j ∈ R \ J, (b j)⁻¹ ≤ ∑' j, (b j)⁻¹ - ∑ j ∈ J, (b j)⁻¹ := by
            have := Finset.sum_sdiff (f := fun j => (b j)⁻¹) hM
            have h3 := hbs.sum_le_tsum R fun j _ => (inv_pos.2 (hb j)).le
            linarith
          have h5 : 0 ≤ ∑ t ∈ I, c t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right h4 h5]

end Decomp

end FunctionalLimit
