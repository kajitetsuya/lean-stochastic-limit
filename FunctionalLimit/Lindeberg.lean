/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.ConditionalMaximal
import FunctionalLimit.ShortRange
import LongRunVariance.NearEpoch

/-!
# Arrays with the Lindeberg property, and quadratic variations

The Lindeberg property at fixed levels passes to finite sums, multiples, shifts, and conditional
expectations. For martingale differences with this property, the sample autocovariances at nonzero lags
are negligible, so the Bartlett forms with a fixed number of lags are close to the quadratic variation.

## Main definitions

* `IsLindeberg l μ Y`: the squares of `Y n t` above any fixed level are negligible in the aggregate.

## Main results

* `IsLindeberg.add`, `IsLindeberg.const_smul`, `IsLindeberg.shift`, `IsLindeberg.condExp`,
  `IsLindeberg.finsetSum`: closure properties.
* `IsLindeberg.tendsto_measure_exists_le`: the largest `‖Y n t‖` tends to zero in probability.
* `integral_norm_lagForm_le`: sample autocovariances of martingale differences at nonzero lags.
* `integral_norm_sum_sub_bartlett_le`: the quadratic variation and the Bartlett form.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped InnerProductSpace ENNReal

namespace FunctionalLimit

section Array

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Y Y' : ∀ n, ℤ → Ω n → E}

/-- The part of the second moment above a level. -/
noncomputable def tailSecondMoment {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ε : ℝ) (f : Ω → E) :
    ℝ := ∫ ω in {ω | ε < ‖f ω‖}, ‖f ω‖ ^ 2 ∂μ

theorem tailSecondMoment_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (ε : ℝ) (f : Ω → E) :
    0 ≤ tailSecondMoment μ ε f := integral_nonneg fun _ => sq_nonneg _

/-- **The Lindeberg property**: every `Y n t` is square-integrable, and the sum over any finite set of
times of the second moments above any fixed level tends to zero, uniformly in the set. -/
structure IsLindeberg (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (Y : ∀ n, ℤ → Ω n → E) : Prop where
  memLp : ∀ n t, MemLp (Y n t) 2 (μ n)
  sum_le : ∀ ε > 0, ∀ η > 0, ∀ᶠ n in l, ∀ J : Finset ℤ, ∑ t ∈ J, tailSecondMoment (μ n) ε (Y n t) ≤ η

namespace IsLindeberg

theorem add (h : IsLindeberg l μ Y) (h' : IsLindeberg l μ Y') :
    IsLindeberg l μ fun n t ω => Y n t ω + Y' n t ω where
  memLp n t := (h.memLp n t).add (h'.memLp n t)
  sum_le ε hε η hη := by
    filter_upwards [h.sum_le (ε / 2) (half_pos hε) (η / 8) (by positivity),
      h'.sum_le (ε / 2) (half_pos hε) (η / 8) (by positivity)] with n h1 h2 J
    have key : ∀ t, tailSecondMoment (μ n) ε (fun ω => Y n t ω + Y' n t ω) ≤
        4 * (tailSecondMoment (μ n) (ε / 2) (Y n t) + tailSecondMoment (μ n) (ε / 2) (Y' n t)) := fun t => by
      obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite (h.memLp n t) (ε / 2)
      obtain ⟨i2, e2⟩ := setIntegral_eq_integral_ite (h'.memLp n t) (ε / 2)
      have hs : MemLp (fun ω => Y n t ω + Y' n t ω) 2 (μ n) := (h.memLp n t).add (h'.memLp n t)
      obtain ⟨i3, e3⟩ := setIntegral_eq_integral_ite hs ε
      rw [tailSecondMoment, tailSecondMoment, tailSecondMoment, e1, e2, e3, ← integral_add i1 i2, ← integral_const_mul]
      refine integral_mono i3 ((i1.add i2).const_mul 4) fun ω => ?_
      have hn := norm_add_le (Y n t ω) (Y' n t ω)
      have h0 := norm_nonneg (Y n t ω)
      have h0' := norm_nonneg (Y' n t ω)
      have hs := norm_nonneg (Y n t ω + Y' n t ω)
      have hq : ‖Y n t ω + Y' n t ω‖ ^ 2 ≤ (‖Y n t ω‖ + ‖Y' n t ω‖) ^ 2 := pow_le_pow_left₀ hs hn 2
      beta_reduce
      split_ifs with h3 h4 h5 h5
      · nlinarith [sq_nonneg (‖Y n t ω‖ - ‖Y' n t ω‖)]
      · nlinarith [pow_le_pow_left₀ (add_nonneg h0 h0')
          (show ‖Y n t ω‖ + ‖Y' n t ω‖ ≤ 2 * ‖Y n t ω‖ by linarith) 2]
      · nlinarith [pow_le_pow_left₀ (add_nonneg h0 h0')
          (show ‖Y n t ω‖ + ‖Y' n t ω‖ ≤ 2 * ‖Y' n t ω‖ by linarith) 2]
      · linarith
      all_goals positivity
    refine (Finset.sum_le_sum fun t _ => key t).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith [h1 J, h2 J]

theorem const_smul (h : IsLindeberg l μ Y) (a : ℝ) : IsLindeberg l μ fun n t ω => a • Y n t ω where
  memLp n t := (h.memLp n t).const_smul a
  sum_le ε hε η hη := by
    filter_upwards [h.sum_le (ε / (|a| + 1)) (by positivity) (η / (a ^ 2 + 1)) (by positivity)]
      with n h1 J
    have key : ∀ t, tailSecondMoment (μ n) ε (fun ω => a • Y n t ω) ≤
        a ^ 2 * tailSecondMoment (μ n) (ε / (|a| + 1)) (Y n t) := fun t => by
      obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite (h.memLp n t) (ε / (|a| + 1))
      have hs : MemLp (fun ω => a • Y n t ω) 2 (μ n) := (h.memLp n t).const_smul a
      obtain ⟨i3, e3⟩ := setIntegral_eq_integral_ite hs ε
      rw [tailSecondMoment, tailSecondMoment, e1, e3, ← integral_const_mul]
      refine integral_mono i3 (i1.const_mul _) fun ω => ?_
      beta_reduce
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h0 := norm_nonneg (Y n t ω)
      split_ifs with h2 h3 h3
      · exact le_rfl
      · exfalso
        rw [not_lt, le_div_iff₀ (by positivity)] at h3
        nlinarith [abs_nonneg a]
      · positivity
      · simp
    refine (Finset.sum_le_sum fun t _ => key t).trans ?_
    rw [← Finset.mul_sum]
    have h2 := h1 J
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : 0 ≤ ∑ t ∈ J, tailSecondMoment (μ n) (ε / (|a| + 1)) (Y n t) :=
      Finset.sum_nonneg fun _ _ => tailSecondMoment_nonneg _ _ _
    nlinarith

theorem shift (h : IsLindeberg l μ Y) (a : ℤ) : IsLindeberg l μ fun n t => Y n (t + a) where
  memLp n t := h.memLp n _
  sum_le ε hε η hη := by
    filter_upwards [h.sum_le ε hε η hη] with n h1 J
    have := h1 (J.image (· + a))
    rwa [Finset.sum_image fun _ _ _ _ h => by simpa using h] at this

theorem condExp (h : IsLindeberg l μ Y) (m : ∀ n, ℤ → MeasurableSpace (Ω n)) :
    IsLindeberg l μ fun n t => (μ n)[Y n t | m n t] where
  memLp n t := (h.memLp n t).condExp one_le_two
  sum_le ε hε η hη := by
    filter_upwards [h.sum_le (ε / 2) (half_pos hε) (η / 4) (by positivity)] with n h1 J
    have key : ∀ t, tailSecondMoment (μ n) ε ((μ n)[Y n t | m n t]) ≤
        4 * tailSecondMoment (μ n) (ε / 2) (Y n t) := fun t => by
      have := setIntegral_condExp_le (m n t) (h.memLp n t) (half_pos hε).le
      rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
    refine (Finset.sum_le_sum fun t _ => key t).trans ?_
    rw [← Finset.mul_sum]
    linarith [h1 J]

theorem zero : IsLindeberg l μ fun _ _ _ => (0 : E) where
  memLp _ _ := MemLp.zero'
  sum_le ε hε η hη := .of_forall fun n J => by simp [tailSecondMoment, hη.le]

theorem finsetSum {β : Type*} (J : Finset β) {Z : β → ∀ n, ℤ → Ω n → E}
    (h : ∀ j ∈ J, IsLindeberg l μ (Z j)) : IsLindeberg l μ fun n t ω => ∑ j ∈ J, Z j n t ω := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using zero
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (by simp)).add (ih fun i hi => h i (by simp [hi]))

/-- The largest `‖Y n t‖` over a finite set of times tends to zero in probability. -/
theorem tendsto_measure_exists_le (h : IsLindeberg l μ Y) (J : ι → Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ∃ t ∈ J n, ε ≤ ‖Y n t ω‖}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  have hε2 := half_pos hε
  filter_upwards [h.sum_le (ε / 2) hε2 (r * (ε / 2) ^ 2) (by positivity)] with n hn
  have h1 : ∀ t, μ n {ω | ε ≤ ‖Y n t ω‖} ≤
      ENNReal.ofReal (tailSecondMoment (μ n) (ε / 2) (Y n t) / (ε / 2) ^ 2) := by
    intro t
    obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite (h.memLp n t) (ε / 2)
    rw [tailSecondMoment, e1]
    have h2 := meas_ge_le_ofReal_integral_div i1 (pow_pos hε2 2)
    refine (measure_mono fun ω hω => ?_).trans (h2.trans (le_of_eq ?_))
    · have hω' : ε ≤ ‖Y n t ω‖ := hω
      have h3 : ε / 2 < ‖Y n t ω‖ := by linarith
      simp only [Set.mem_ofPred_eq, h3, ite_true]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hε2.le h3.le 2
    · congr 2
      refine integral_congr_ae (.of_forall fun ω => ?_)
      exact Real.norm_of_nonneg (by split_ifs <;> positivity)
  calc _ ≤ μ n (⋃ t ∈ J n, {ω | ε ≤ ‖Y n t ω‖}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨t, ht, h⟩ := hω
        simp only [Set.mem_iUnion]; exact ⟨t, ht, h⟩
    _ ≤ ∑ t ∈ J n, ENNReal.ofReal (tailSecondMoment (μ n) (ε / 2) (Y n t) / (ε / 2) ^ 2) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun t _ => h1 t)
    _ = ENNReal.ofReal ((∑ t ∈ J n, tailSecondMoment (μ n) (ε / 2) (Y n t)) / (ε / 2) ^ 2) := by
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun t _ =>
          div_nonneg (tailSecondMoment_nonneg _ _ _) (sq_nonneg _)]
    _ ≤ _ := (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 (hn (J n)))).trans hr

end IsLindeberg

end Array

/-! ### Martingale differences: the quadratic variation and the Bartlett form -/

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {I : Finset ℤ} {i : ℤ} {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem lagForm_eq_weightedForm (I : Finset ℤ) (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G) (x : ℤ → E) :
    lagForm I h B x = weightedForm I (fun t s => if t + h = s + 0 then 1 else 0) B x x := by
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases ht : t + h ∈ I
  · rw [ite_eq_left ht, Finset.sum_eq_single_of_mem _ ht fun s _ hs => by
      beta_reduce; rw [ite_eq_right (by omega), zero_smul]]
    simp
  · rw [ite_eq_right ht, Finset.sum_eq_zero]
    intro s hs
    have : t + h ≠ s + 0 := by rintro h'; rw [add_zero] at h'; exact ht (h' ▸ hs)
    simp only [this, ite_false, zero_smul]

theorem lagForm_neg (I : Finset ℤ) (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G) (x : ℤ → E) :
    lagForm I h B x = lagForm I (-h) B.flip x := by
  rw [lagForm_eq_weightedForm, lagForm_eq_weightedForm, weightedForm, weightedForm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [ContinuousLinearMap.flip_apply]
  congr 1
  exact if_congr (by omega) rfl rfl

private theorem integral_norm_lagForm_le_of_neg {A : ℤ → Ω → E} (hA : IsMartingaleDifference μ ℱ I i A) {S ε η : ℝ}
    (hS : ∑ t ∈ I, ∫ ω, ‖A t ω‖ ^ 2 ∂μ ≤ S) (hε : 0 ≤ ε)
    (hη : ∑ t ∈ I, tailSecondMoment μ ε (A t) ≤ η) (B : E →L[ℝ] E →L[ℝ] G) {h : ℤ} (hh : h < 0) :
    ∫ ω, ‖lagForm I h B fun t => A t ω‖ ∂μ ≤ ‖B‖ * (2 * ε * √S + √(4 * η) * √S) := by
  classical
  obtain ⟨A', A'', hA', hA'', eA, bA', bA''⟩ := hA.exists_truncation fun _ => hε
  set w : ℤ → ℤ → ℝ := fun t s => if t + h = s + 0 then 1 else 0 with hw
  have hwS : SchurBound I w 1 := SchurBound.diagonal (w := fun _ _ => 1) h 0 (by simp) zero_le_one
  have e1 : ∀ ω, lagForm I h B (fun t => A t ω) = weightedForm I w B (fun t => A' t ω) (fun t => A t ω) +
      weightedForm I w B (fun t => A'' t ω) (fun t => A t ω) := fun ω => by
    rw [lagForm_eq_weightedForm]
    simp only [weightedForm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [← smul_add, ← _root_.add_apply, ← map_add, ← eA]
  simp_rw [e1]
  have i1 := integrable_weightedForm w B hA'.memLp hA.memLp
  have i2 := integrable_weightedForm w B hA''.memLp hA.memLp
  refine (integral_norm_add_le i1 i2).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · obtain ⟨m1, b1⟩ := hA'.integral_norm_sq_lower_le hA B (K := fun _ => 2 * ε) bA' w
    have e2 : ∀ ω, weightedForm I (fun t s => if s + i < t + i then w t s else 0) B (fun t => A' t ω)
        (fun t => A t ω) = weightedForm I w B (fun t => A' t ω) (fun t => A t ω) := fun ω => by
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
      congr 1
      beta_reduce
      by_cases hts : t + h = s + 0
      · rw [ite_eq_left (by omega)]
      · have : w t s = 0 := ite_eq_right hts
        rw [this, ite_self]
    simp only [e2] at m1 b1
    refine (integral_norm_le_sqrt m1).trans (Real.sqrt_le_left (by positivity) |>.2 (b1.trans ?_))
    have h0 : ∀ s, 0 ≤ ∫ ω, ‖A s ω‖ ^ 2 ∂μ := fun s => integral_nonneg fun _ => sq_nonneg _
    have hS0 : 0 ≤ S := (Finset.sum_nonneg fun s _ => h0 s).trans hS
    rw [mul_pow ‖B‖, mul_pow (2 * ε) √S, Real.sq_sqrt hS0]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun s hs => ?_)
      ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hS (sq_nonneg _)))
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) ?_) (h0 s)
    calc ∑ t ∈ I, w t s ^ 2 ≤ ∑ t ∈ I, if t = s - h then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          by_cases hts : t + h = s + 0
          · simp [hw, show t = s - h by omega]
          · simp only [hw, hts, ite_false]; split_ifs <;> simp
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> simp
  · have h4 : ∑ t ∈ I, ∫ ω, ‖A'' t ω‖ ^ 2 ∂μ ≤ 4 * η := by
      refine (Finset.sum_le_sum bA'').trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hη (by norm_num)
    simpa using hA''.integral_norm_weightedForm_le hA hwS zero_le_one B h4 hS

/-- **Sample autocovariances of martingale differences at a nonzero lag** are small under the Lindeberg
condition: `ε` is a truncation level, and `η` bounds the second moments above it. -/
theorem integral_norm_lagForm_le {A : ℤ → Ω → E} (hA : IsMartingaleDifference μ ℱ I i A) {S ε η : ℝ}
    (hS : ∑ t ∈ I, ∫ ω, ‖A t ω‖ ^ 2 ∂μ ≤ S) (hε : 0 ≤ ε)
    (hη : ∑ t ∈ I, tailSecondMoment μ ε (A t) ≤ η) (B : E →L[ℝ] E →L[ℝ] G) {h : ℤ} (hh : h ≠ 0) :
    ∫ ω, ‖lagForm I h B fun t => A t ω‖ ∂μ ≤ ‖B‖ * (2 * ε * √S + √(4 * η) * √S) := by
  rcases lt_or_gt_of_ne hh with h1 | h1
  · exact integral_norm_lagForm_le_of_neg hA hS hε hη B h1
  · simp_rw [lagForm_neg I h B]
    simpa using integral_norm_lagForm_le_of_neg hA hS hε hη B.flip (neg_lt_zero.2 h1)

theorem lagForm_zero (I : Finset ℤ) (B : E →L[ℝ] E →L[ℝ] G) (x : ℤ → E) :
    lagForm I 0 B x = ∑ t ∈ I, B (x t) (x t) :=
  Finset.sum_congr rfl fun t ht => by simp [ht]

/-- **The quadratic variation and the Bartlett form** of martingale differences. -/
theorem integral_norm_sum_sub_bartlett_le {A : ℤ → Ω → E} (hA : IsMartingaleDifference μ ℱ I i A) {S ε η : ℝ}
    (hS : ∑ t ∈ I, ∫ ω, ‖A t ω‖ ^ 2 ∂μ ≤ S) (hε : 0 ≤ ε)
    (hη : ∑ t ∈ I, tailSecondMoment μ ε (A t) ≤ η) (B : E →L[ℝ] E →L[ℝ] G) {M : ℕ} (hM : 0 < M) :
    ∫ ω, ‖∑ t ∈ I, B (A t ω) (A t ω) - weightedForm I (fun t s => bartlett M (s - t)) B
      (fun t => A t ω) (fun t => A t ω)‖ ∂μ ≤ 2 * M * (‖B‖ * (2 * ε * √S + √(4 * η) * √S)) := by
  classical
  set J := (Finset.Ioo (-M : ℤ) M).erase 0
  have h0 : (0 : ℤ) ∈ Finset.Ioo (-M : ℤ) M := by simp [hM]
  have e : ∀ ω, ∑ t ∈ I, B (A t ω) (A t ω) - weightedForm I (fun t s => bartlett M (s - t)) B
      (fun t => A t ω) (fun t => A t ω) = -∑ h ∈ J, bartlett M h • lagForm I h B fun t => A t ω := by
    intro ω
    rw [weightedForm_eq_sum_lagForm I (fun h hh => bartlett_eq_zero hM hh) B,
      ← Finset.add_sum_erase _ _ h0, lagForm_zero, show bartlett M 0 = 1 by simp [bartlett], one_smul]
    abel
  have hi : ∀ h, Integrable (fun ω => bartlett M h • lagForm I h B fun t => A t ω) μ := fun h => by
    simp_rw [lagForm_eq_weightedForm]
    exact (integrable_weightedForm _ B hA.memLp hA.memLp).smul _
  simp_rw [e, norm_neg]
  have hb : 0 ≤ ‖B‖ * (2 * ε * √S + √(4 * η) * √S) := by positivity
  refine (integral_norm_sum_le J fun h _ => hi h).trans
    ((Finset.sum_le_card_nsmul _ _ (‖B‖ * (2 * ε * √S + √(4 * η) * √S)) fun h hh => ?_).trans ?_)
  · simp_rw [norm_smul, integral_const_mul, Real.norm_of_nonneg (bartlett_nonneg M h)]
    exact (mul_le_of_le_one_left (integral_nonneg fun _ => norm_nonneg _) (bartlett_le_one M h)).trans
      (integral_norm_lagForm_le hA hS hε hη B (Finset.ne_of_mem_erase hh))
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hb
    have h1 : J.card ≤ 2 * M := by
      refine (Finset.card_erase_le).trans ?_
      rw [Int.card_Ioo]; omega
    exact_mod_cast h1

end Row

end FunctionalLimit
