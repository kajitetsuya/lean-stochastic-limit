/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Decomposition

/-!
# Comparison of weighting schemes

Let `X n t`, `t ∈ I n`, be an array with short-range dependence (`ShortRange`). Two weighting schemes
with bounded Schur norms and vanishing weighted Hilbert-Schmidt norms that agree at every fixed lag give
the same estimator up to an error that tends to zero in `L¹`. No law of large numbers is used. In
particular every admissible scheme is, in the iterated limit "first `n`, then `M`", the Bartlett
estimator with the fixed number `M` of lags, so its behavior is that of the sample autocovariances at
fixed lags.

The rows can live on different probability spaces, and the measures can change with the row, so the
results are uniform over classes of data generating processes.

## Main definitions

* `ShortRange l μ I c X`: the dependence and moment condition.
* `TendstoNearDiagonal l I w a`: the weights tend to `a` uniformly at each fixed lag.
* `AdmissibleWeights l I c w C`: Schur bound `C`, limit `1` near the diagonal, and
  `∑ₜ ∑ₛ (w n t s) ^ 2 * c n t ^ 2 * c n s ^ 2 → 0`.

## Main results

* `ShortRange.exists_forall_integral_norm_le`: the first moment of a weighted form is small, uniformly
  over weights that are small near the diagonal and in the Hilbert-Schmidt norm.
* `ShortRange.tendsto_integral_norm_sub`: two weighting schemes that agree at fixed lags are equivalent.
* `ShortRange.tendsto_integral_weightedForm_sub`: the bias tends to zero.
* `ShortRange.exists_bartlett_approx`: comparison with the Bartlett weights with fixed lag length.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace LongRunVariance

/-! ### Weights -/

section Weights

variable {α ι : Type*}

/-- The squared Hilbert-Schmidt norm of the weights `w t s * c t * c s`. -/
def weightedHilbertSchmidtSq (I : Finset α) (c : α → ℝ) (w : α → α → ℝ) : ℝ :=
  ∑ t ∈ I, ∑ s ∈ I, w t s ^ 2 * c t ^ 2 * c s ^ 2

theorem weightedHilbertSchmidtSq_nonneg (I : Finset α) (c : α → ℝ) (w : α → α → ℝ) : 0 ≤ weightedHilbertSchmidtSq I c w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem weightedHilbertSchmidtSq_sub_le (I : Finset α) (c : α → ℝ) (w w' : α → α → ℝ) :
    weightedHilbertSchmidtSq I c (fun t s => w t s - w' t s) ≤ 2 * weightedHilbertSchmidtSq I c w + 2 * weightedHilbertSchmidtSq I c w' := by
  simp only [weightedHilbertSchmidtSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => ?_
  have h : (w t s - w' t s) ^ 2 ≤ 2 * w t s ^ 2 + 2 * w' t s ^ 2 := by
    nlinarith [sq_nonneg (w t s + w' t s)]
  calc _ ≤ (2 * w t s ^ 2 + 2 * w' t s ^ 2) * c t ^ 2 * c s ^ 2 := by gcongr
    _ = _ := by ring

/-- The weights tend to `a` uniformly over pairs at bounded distance. -/
def TendstoNearDiagonal (l : Filter ι) (I : ι → Finset ℤ) (w : ι → ℤ → ℤ → ℝ) (a : ℝ) : Prop :=
  ∀ h : ℕ, ∀ ε > 0, ∀ᶠ n in l, ∀ t ∈ I n, ∀ s ∈ I n, |t - s| ≤ h → |w n t s - a| ≤ ε

/-- Weights for which the estimator of the long-run variance is consistent. -/
structure AdmissibleWeights (l : Filter ι) (I : ι → Finset ℤ) (c : ι → ℤ → ℝ) (w : ι → ℤ → ℤ → ℝ)
    (C : ℝ) : Prop where
  schur : ∀ᶠ n in l, SchurBound (I n) (w n) C
  nearDiagonal : TendstoNearDiagonal l I w 1
  weightedHilbertSchmidtSq : Tendsto (fun n => weightedHilbertSchmidtSq (I n) (c n) (w n)) l (𝓝 0)

/-- Bartlett weights with `M` lags: `1 - |t - s| / M`, or `0` if this is negative. -/
noncomputable def bartlett (M : ℕ) (h : ℤ) : ℝ := max (1 - |(h : ℝ)| / M) 0

theorem bartlett_nonneg (M : ℕ) (h : ℤ) : 0 ≤ bartlett M h := le_max_right _ _

theorem bartlett_le_one (M : ℕ) (h : ℤ) : bartlett M h ≤ 1 :=
  max_le (by have : 0 ≤ |(h : ℝ)| / M := by positivity
             linarith) zero_le_one

theorem bartlett_eq_zero {M : ℕ} (hM : 0 < M) {h : ℤ} (hh : (M : ℤ) ≤ |h|) : bartlett M h = 0 := by
  refine max_eq_right ?_
  have h1 : (M : ℝ) ≤ |(h : ℝ)| := by exact_mod_cast hh
  have : 1 ≤ |(h : ℝ)| / M := (one_le_div (by exact_mod_cast hM)).2 h1
  linarith

theorem abs_bartlett_sub_one_le (M : ℕ) (h : ℤ) : |bartlett M h - 1| ≤ |(h : ℝ)| / M := by
  have h1 := bartlett_le_one M h
  have h2 : 1 - |(h : ℝ)| / M ≤ bartlett M h := le_max_left _ _
  rw [abs_le]; constructor <;> linarith

/-- The Bartlett weights are overlaps of windows, so their Schur bound is one. -/
theorem schurBound_bartlett (I : Finset ℤ) {M : ℕ} (hM : 0 < M) :
    SchurBound I (fun t s => bartlett M (s - t)) 1 := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let J : Finset ℤ := I.biUnion fun t => Finset.Ico t (t + M)
  let e : ℤ → EuclideanSpace ℝ J := fun t => WithLp.toLp 2 fun k =>
    if (k : ℤ) ∈ Finset.Ico t (t + M) then 1 else 0
  have key : ∀ t ∈ I, ∀ s ∈ I, ⟪e t, e s⟫_ℝ = M * bartlett M (s - t) := by
    intro t ht s hs
    have h1 : ⟪e t, e s⟫_ℝ = ∑ k ∈ J, if k ∈ Finset.Ico t (t + M) ∩ Finset.Ico s (s + M)
        then (1 : ℝ) else 0 := by
      rw [← Finset.sum_coe_sort J]
      simp only [e, PiLp.inner_apply, Finset.mem_inter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases a1 : (k : ℤ) ∈ Finset.Ico t (t + M) <;> by_cases a2 : (k : ℤ) ∈ Finset.Ico s (s + M) <;>
        simp only [a1, a2] <;> simp
    have h2 : Finset.Ico t (t + M) ∩ Finset.Ico s (s + M) ⊆ J := fun k hk =>
      Finset.mem_biUnion.2 ⟨t, ht, (Finset.mem_inter.1 hk).1⟩
    rw [h1, Finset.sum_ite_mem, Finset.inter_eq_right.2 h2, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.Ico_inter_Ico, Int.card_Ico]
    rw [bartlett, mul_max_of_nonneg _ _ hM'.le, mul_zero, mul_sub, mul_one, mul_div_cancel₀ _ hM'.ne']
    have h3 : (((min (t + M) (s + M) - max t s).toNat : ℕ) : ℝ) =
        max (((min (t + M) (s + M) - max t s : ℤ)) : ℝ) 0 := by
      rw [← Int.cast_natCast, Int.toNat_eq_max]; push_cast; rfl
    rw [h3]
    congr 1
    push_cast
    rcases le_total t s with h | h
    · have h' : (t : ℝ) ≤ s := by exact_mod_cast h
      rw [min_eq_left (by linarith), max_eq_right h', abs_of_nonneg (by linarith)]; ring
    · have h' : (s : ℝ) ≤ t := by exact_mod_cast h
      rw [min_eq_right (by linarith), max_eq_left h', abs_of_nonpos (by linarith)]; ring
  have h0 : bartlett M 0 = 1 := by simp [bartlett]
  have hn : ∀ t ∈ I, ‖(√(M : ℝ))⁻¹ • e t‖ ^ 2 ≤ 1 := by
    intro t ht
    rw [norm_smul, mul_pow, ← real_inner_self_eq_norm_sq (e t), key t ht t ht, sub_self, h0, mul_one,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hM'.le, inv_mul_cancel₀ hM'.ne']
  refine .of_inner (fun t => (√(M : ℝ))⁻¹ • e t) (fun t => (√(M : ℝ))⁻¹ • e t) hn hn ?_
  intro t ht s hs
  rw [real_inner_smul_left, real_inner_smul_right, key t ht s hs, ← mul_assoc, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hM'.le, inv_mul_cancel₀ hM'.ne', one_mul]

/-- The sizes `c n t` are asymptotically negligible when an admissible scheme exists. -/
theorem AdmissibleWeights.sq_le {l : Filter ι} {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hw : AdmissibleWeights l I c w C) :
    ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ 2 * √(LongRunVariance.weightedHilbertSchmidtSq (I n) (c n) (w n)) := by
  filter_upwards [hw.nearDiagonal 0 (1 / 2) (by norm_num)] with n hn t ht
  have h1 := hn t ht t ht (by simp)
  have h2 : 1 / 2 ≤ w n t t := by have := (abs_le.1 h1).1; linarith
  have h3 : w n t t ^ 2 * c n t ^ 2 * c n t ^ 2 ≤ LongRunVariance.weightedHilbertSchmidtSq (I n) (c n) (w n) := by
    unfold LongRunVariance.weightedHilbertSchmidtSq
    refine le_trans ?_ (Finset.single_le_sum (f := fun t => ∑ s ∈ I n,
      w n t s ^ 2 * c n t ^ 2 * c n s ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ht)
    exact Finset.single_le_sum (f := fun s => w n t s ^ 2 * c n t ^ 2 * c n s ^ 2)
      (fun _ _ => by positivity) ht
  have h4 : (c n t ^ 2 / 2) ^ 2 ≤ LongRunVariance.weightedHilbertSchmidtSq (I n) (c n) (w n) := by
    refine le_trans ?_ h3
    have : (1 / 2 : ℝ) ^ 2 ≤ w n t t ^ 2 := by gcongr
    nlinarith [sq_nonneg (c n t ^ 2)]
  have h5 := Real.le_sqrt_of_sq_le h4
  linarith

/-- Weights supported on fewer than `M` lags have a small Hilbert-Schmidt norm if the sizes are
negligible. -/
theorem weightedHilbertSchmidtSq_le_of_banded {I : Finset ℤ} {c : ℤ → ℝ} {w : ℤ → ℤ → ℝ} {M : ℕ} {S r : ℝ}
    (hw : ∀ t ∈ I, ∀ s ∈ I, |w t s| ≤ 1) (hM : ∀ t ∈ I, ∀ s ∈ I, (M : ℤ) ≤ |s - t| → w t s = 0)
    (hS : ∑ t ∈ I, c t ^ 2 ≤ S) (hr : ∀ t ∈ I, c t ^ 2 ≤ r) (hr0 : 0 ≤ r) :
    weightedHilbertSchmidtSq I c w ≤ S * (2 * M * r) := by
  classical
  have h1 : ∀ t ∈ I, ∑ s ∈ I, w t s ^ 2 * c t ^ 2 * c s ^ 2 ≤ c t ^ 2 * (2 * M * r) := by
    intro t ht
    calc _ ≤ ∑ s ∈ I, if s ∈ Finset.Ico (t - M) (t + M) then c t ^ 2 * r else 0 := by
          refine Finset.sum_le_sum fun s hs => ?_
          split_ifs with h
          · have h2 : w t s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hw t ht s hs)
            calc _ ≤ 1 * c t ^ 2 * r := by gcongr; exact hr s hs
              _ = _ := by ring
          · rw [hM t ht s hs (by
              rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at h
              rcases h with h | h
              · exact (by omega : (M : ℤ) ≤ -(s - t)).trans (neg_le_abs _)
              · exact (by omega : (M : ℤ) ≤ s - t).trans (le_abs_self _))]
            simp
      _ ≤ ∑ s ∈ Finset.Ico (t - M) (t + M), c t ^ 2 * r := by
          rw [Finset.sum_ite_mem]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun _ _ _ => by positivity
      _ = _ := by
          rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
          have : ((t + M - (t - M)).toNat : ℝ) = 2 * M := by
            rw [show t + (M : ℤ) - (t - M) = ((2 * M : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
            push_cast; ring
          rw [this]; ring
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hS (by positivity)

end Weights

/-! ### Short-range dependence -/

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Short-range dependence relative to given filtrations** `ℱ n`. Each row of `X` decomposes into
martingale differences `D n t j` with `∑ⱼ b j * E ‖D n t j‖ ^ 2 ≤ c n t ^ 2` for common weights `b` with
`∑ⱼ 1 / b j < ∞`; the sums `∑ₜ c n t ^ 2` are bounded; and, for each `j`, the squares `‖D n t j‖ ^ 2` are
uniformly integrable relative to `c n t ^ 2` in the aggregate. -/
def ShortRangeWith (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℤ (mΩ n))
    (I : ι → Finset ℤ) (c : ι → ℤ → ℝ) (X : ∀ n, ℤ → Ω n → E) : Prop :=
  ∃ (b : ℤ → ℝ) (S : ℝ) (D : ∀ n, ℤ → ℤ → Ω n → E),
    (∀ j, 1 ≤ b j) ∧ (Summable fun j => (b j)⁻¹) ∧
    (∀ n t, 0 ≤ c n t) ∧ (∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) ∧
    (∀ n, IsMartingaleDecomp (μ n) (ℱ n) (I n) b (c n) (X n) (D n)) ∧
    ∀ j, ∀ η > 0, ∃ K, ∀ᶠ n in l,
      ∑ t ∈ I n, ∫ ω in {ω | K * c n t < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n ≤ η

/-- **Short-range dependence**, relative to some filtrations. Mixingales of size `-1/2`, near-epoch
dependent arrays on mixing bases, stationary processes with Hannan's condition, and linear processes
satisfy it. It implies that the `X n t` have mean zero (`ShortRange.integral_eq_zero`). -/
def ShortRange (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (I : ι → Finset ℤ) (c : ι → ℤ → ℝ)
    (X : ∀ n, ℤ → Ω n → E) : Prop :=
  ∃ ℱ : ∀ n, Filtration ℤ (mΩ n), ShortRangeWith l μ ℱ I c X

theorem ShortRangeWith.shortRange {ℱ : ∀ n, Filtration ℤ (mΩ n)} {X : ∀ n, ℤ → Ω n → E}
    (hX : ShortRangeWith l μ ℱ I c X) : ShortRange l μ I c X := ⟨ℱ, hX⟩

namespace ShortRange

variable {X : ∀ n, ℤ → Ω n → E}

theorem memLp (hX : ShortRange l μ I c X) (n : ι) : ∀ t ∈ I n, MemLp (X n t) 2 (μ n) := by
  obtain ⟨ℱ, b, S, D, -, -, -, -, h, -⟩ := hX
  exact (h n).memLp

theorem c_nonneg (hX : ShortRange l μ I c X) (n : ι) (t : ℤ) : 0 ≤ c n t := by
  obtain ⟨ℱ, b, S, D, -, -, h, -⟩ := hX
  exact h n t

theorem exists_sum_le (hX : ShortRange l μ I c X) : ∃ S, 0 ≤ S ∧ ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S := by
  obtain ⟨ℱ, b, S, D, -, -, -, h, -⟩ := hX
  exact ⟨max S 0, le_max_right _ _, fun n => (h n).trans (le_max_left _ _)⟩

/-- A uniform bound for the first moment of weighted forms with a Schur bound. -/
theorem exists_integral_gramSum_le (hX : ShortRange l μ I c X) :
    ∃ T, 0 ≤ T ∧ ∀ n, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (u : ℤ → H) (C : ℝ),
      (∀ t ∈ I n, ‖u t‖ ^ 2 ≤ C) → 0 ≤ C → ∫ ω, gramSum (I n) u (fun t => X n t ω) ∂μ n ≤ C * T := by
  obtain ⟨ℱ, b, S, D, hb1, hbs, hc, hS, hD, -⟩ := hX
  have nn : ∀ j, 0 ≤ (b j)⁻¹ := fun j => inv_nonneg.2 (zero_le_one.trans (hb1 j))
  refine ⟨2 * (∑' j, (b j)⁻¹) * max S 0, mul_nonneg (mul_nonneg zero_le_two (tsum_nonneg nn))
    (le_max_right _ _), fun n H _ _ u C hu hC => ?_⟩
  refine ((hD n).integral_gramSum_le (fun j => one_pos.trans_le (hb1 j)) hbs u).trans ?_
  calc _ ≤ 2 * (∑' j, (b j)⁻¹) * (C * max S 0) :=
        mul_le_mul_of_nonneg_left (IsMartingaleDecomp.sum_mul_le hu hC ((hS n).trans (le_max_left _ _)))
          (mul_nonneg zero_le_two (tsum_nonneg nn))
    _ = _ := by ring

/-- **Uniform smallness.** The first moment of a weighted form is small as soon as the weights are small
near the diagonal and in the weighted Hilbert-Schmidt norm, uniformly over weights with a given Schur
bound. The mean needs only the condition near the diagonal. -/
theorem exists_forall_integral_norm_le (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G) {C : ℝ}
    (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ n in l, ∀ w : ℤ → ℤ → ℝ, SchurBound (I n) w C →
      (∀ t ∈ I n, ∀ s ∈ I n, |t - s| ≤ h → |w t s| ≤ δ) →
      ‖∫ ω, weightedForm (I n) w B (fun t => X n t ω) (fun t => X n t ω) ∂μ n‖ ≤ ε ∧
      (weightedHilbertSchmidtSq (I n) (c n) w ≤ δ →
        ∫ ω, ‖weightedForm (I n) w B (fun t => X n t ω) (fun t => X n t ω)‖ ∂μ n ≤ ε) := by
  obtain ⟨ℱ, b, S, D, hb1, hbs, hc, hS, hD, hUI⟩ := hX
  have nn : ∀ j, 0 ≤ (b j)⁻¹ := fun j => inv_nonneg.2 (zero_le_one.trans (hb1 j))
  -- the number of martingale difference families
  obtain ⟨M, hM⟩ : ∃ M : ℕ, 2 * ‖B‖ * (√(2 * (∑' j, (b j)⁻¹ - ∑ j ∈ Finset.Icc (-M : ℤ) M, (b j)⁻¹) *
      (C * S)) * √(2 * (∑' j, (b j)⁻¹) * (C * S))) < ε / 3 := by
    have h1 : Tendsto (fun M : ℕ => ∑ j ∈ Finset.Icc (-M : ℤ) M, (b j)⁻¹) atTop (𝓝 (∑' j, (b j)⁻¹)) :=
      hbs.hasSum.comp tendsto_Icc_atTop
    have h2 : Tendsto (fun M : ℕ => 2 * ‖B‖ * (√(2 * (∑' j, (b j)⁻¹ -
        ∑ j ∈ Finset.Icc (-M : ℤ) M, (b j)⁻¹) * (C * S)) * √(2 * (∑' j, (b j)⁻¹) * (C * S)))) atTop
        (𝓝 (2 * ‖B‖ * (√(2 * (∑' j, (b j)⁻¹ - ∑' j, (b j)⁻¹) * (C * S)) *
          √(2 * (∑' j, (b j)⁻¹) * (C * S))))) :=
      (((Real.continuous_sqrt.tendsto _).comp (((tendsto_const_nhds.sub h1).const_mul 2).mul_const
        _)).mul_const _).const_mul _
    have h3 : 2 * ‖B‖ * (√(2 * (∑' j, (b j)⁻¹ - ∑' j, (b j)⁻¹) * (C * S)) *
          √(2 * (∑' j, (b j)⁻¹) * (C * S))) < ε / 3 := by simp; positivity
    exact (h2.eventually (gt_mem_nhds h3)).exists
  set J := Finset.Icc (-M : ℤ) M
  set N : ℝ := (J.card : ℝ) ^ 2
  -- small second moments above the truncation level
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, N * (‖B‖ * (√(2 * C * (4 * η)) * √(2 * C * S) +
      √(2 * C * (10 * S)) * √(2 * C * (4 * η)))) < ε / 3 := by
    have h1 : Continuous fun η => N * (‖B‖ * (√(2 * C * (4 * η)) * √(2 * C * S) +
      √(2 * C * (10 * S)) * √(2 * C * (4 * η)))) := by fun_prop
    have h2 : N * (‖B‖ * (√(2 * C * (4 * 0)) * √(2 * C * S) +
      √(2 * C * (10 * S)) * √(2 * C * (4 * 0)))) < ε / 3 := by simp; positivity
    have h3 := ((h1.tendsto 0).eventually (gt_mem_nhds h2)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨η, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨η, h5, h4⟩
  choose K₀ hK₀ using fun j => hUI j η hη0
  set K := ∑ j ∈ J, |K₀ j|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- small weights
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, N * (‖B‖ * (δ * S) + ‖B‖ * (2 * √(40 * K ^ 2 * δ))) < ε / 3 := by
    have h1 : Continuous fun δ => N * (‖B‖ * (δ * S) + ‖B‖ * (2 * √(40 * K ^ 2 * δ))) := by fun_prop
    have h2 : N * (‖B‖ * (0 * S) + ‖B‖ * (2 * √(40 * K ^ 2 * 0))) < ε / 3 := by simp; positivity
    have h3 := ((h1.tendsto 0).eventually (gt_mem_nhds h2)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    obtain ⟨η, h4, h5⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨η, h5, h4⟩
  refine ⟨2 * M, δ, hδ0, ?_⟩
  filter_upwards [(Finset.eventually_all J).2 fun j _ => hK₀ j] with n hn w hw hdiag
  have hUI' : ∀ j ∈ J, ∑ t ∈ I n, ∫ ω in {ω | K * c n t < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n ≤ η := by
    intro j hj
    refine (Finset.sum_le_sum fun t ht => ?_).trans (hn j hj)
    have h1 : K₀ j ≤ K := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |K₀ j|) (fun _ _ => abs_nonneg _) hj)
    refine setIntegral_mono_set (((hD n).isMartingaleDifference j).memLp t ht).norm.integrable_sq.integrableOn
      (.of_forall fun _ => sq_nonneg _) (.of_forall fun ω hω => ?_)
    exact (mul_le_mul_of_nonneg_right h1 (hc n t)).trans_lt hω
  have hρ : ∀ i ∈ J, ∀ j ∈ J, ∀ t ∈ I n, ∀ s ∈ I n, t + i = s + j → |w t s| ≤ δ := by
    intro i hi j hj t ht s hs h
    refine hdiag t ht s hs ?_
    rw [Finset.mem_Icc] at hi hj
    rw [abs_le]; push_cast; constructor <;> omega
  constructor
  · refine ((hD n).norm_integral_weightedForm_le (hD n) hb1 hbs hw hC (hS n) B J hδ0.le hρ).trans ?_
    have : N * (‖B‖ * (δ * S)) ≤ N * (‖B‖ * (δ * S) + ‖B‖ * (2 * √(40 * K ^ 2 * δ))) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg B.opNorm_nonneg (by positivity))) (by positivity)
    linarith
  · intro hhs
    refine ((hD n).integral_norm_weightedForm_le (hD n) hb1 hbs hw hC (hS n) B J (hc n) hK0 hδ0.le
      hUI' hUI' hρ hhs).trans ?_
    linarith

/-- The weighted form is linear in the weights. -/
theorem _root_.LongRunVariance.weightedForm_sub {α E F G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (I : Finset α) (w w' : α → α → ℝ) (B : E →L[ℝ] F →L[ℝ] G) (x : α → E)
    (y : α → F) : weightedForm I (fun t s => w t s - w' t s) B x y =
      weightedForm I w B x y - weightedForm I w' B x y := by
  simp only [weightedForm, sub_smul, Finset.sum_sub_distrib]

/-- **Equivalence of weighting schemes.** Two schemes with bounded Schur norms and vanishing weighted
Hilbert-Schmidt norms, whose weights agree asymptotically at each fixed lag, give estimators whose
difference tends to zero in `L¹`. -/
theorem tendsto_integral_norm_sub (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G)
    {w w' : ι → ℤ → ℤ → ℝ} {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hw : ∀ᶠ n in l, SchurBound (I n) (w n) C) (hw' : ∀ᶠ n in l, SchurBound (I n) (w' n) C')
    (hs : Tendsto (fun n => weightedHilbertSchmidtSq (I n) (c n) (w n)) l (𝓝 0))
    (hs' : Tendsto (fun n => weightedHilbertSchmidtSq (I n) (c n) (w' n)) l (𝓝 0))
    (hd : TendstoNearDiagonal l I (fun n t s => w n t s - w' n t s) 0) :
    Tendsto (fun n => ∫ ω, ‖weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
      weightedForm (I n) (w' n) B (fun t => X n t ω) (fun t => X n t ω)‖ ∂μ n) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨h, δ, hδ, H⟩ := hX.exists_forall_integral_norm_le B (add_nonneg hC hC') (half_pos hε)
  have hs2 : Tendsto (fun n => 2 * weightedHilbertSchmidtSq (I n) (c n) (w n) + 2 * weightedHilbertSchmidtSq (I n) (c n) (w' n)) l (𝓝 0) := by
    simpa using (hs.const_mul 2).add (hs'.const_mul 2)
  filter_upwards [H, hw, hw', hd h δ hδ, hs2.eventually (gt_mem_nhds hδ)] with n h1 h2 h3 h4 h5
  have := (h1 _ (h2.sub h3) (fun t ht s hs hts => by simpa using h4 t ht s hs hts)).2
    ((weightedHilbertSchmidtSq_sub_le _ _ _ _).trans h5.le)
  simp only [weightedForm_sub] at this
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  linarith

/-- **Asymptotic unbiasedness.** The mean of the estimator minus the variance-covariance form
`∑ₜ ∑ₛ E B (X t) (X s)` of the partial sum tends to zero. This needs no condition on the bandwidth
beyond the convergence of the weights at each fixed lag. -/
theorem tendsto_integral_weightedForm_sub (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G)
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : ∀ᶠ n in l, SchurBound (I n) (w n) C)
    (hd : TendstoNearDiagonal l I w 1) :
    Tendsto (fun n => ∫ ω, weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) ∂μ n -
      ∑ t ∈ I n, ∑ s ∈ I n, ∫ ω, B (X n t ω) (X n s ω) ∂μ n) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨h, δ, hδ, H⟩ := hX.exists_forall_integral_norm_le B (add_nonneg hC zero_le_one) (half_pos hε)
  filter_upwards [H, hw, hd h δ hδ] with n h1 h2 h4
  have := (h1 _ (h2.sub (SchurBound.const (I n))) h4).1
  have hm := hX.memLp n
  simp only [weightedForm_sub] at this
  rw [integral_sub (integrable_weightedForm _ B hm hm) (integrable_weightedForm _ B hm hm),
    integral_weightedForm (fun _ _ => 1) B hm hm] at this
  simp only [one_smul] at this
  rw [dist_zero_right, norm_norm]
  linarith

/-- **Comparison with the Bartlett estimator with a fixed number of lags.** For every admissible scheme
and every `ε` there is a lag length `M` such that, eventually, the estimator is within `ε` in `L¹` of
the Bartlett estimator with `M` lags, and the mean of the latter is within `ε` of
`∑ₜ ∑ₛ E B (X t) (X s)`. The first part involves no expectation of the estimator, so it also applies
when the sample autocovariances have random limits. -/
theorem exists_bartlett_approx (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G)
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M ≥ M₀, ∀ᶠ n in l,
      ∫ ω, ‖weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
        weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
          (fun t => X n t ω)‖ ∂μ n ≤ ε ∧
      ‖∫ ω, weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
          (fun t => X n t ω) ∂μ n - ∑ t ∈ I n, ∑ s ∈ I n, ∫ ω, B (X n t ω) (X n s ω) ∂μ n‖ ≤ ε := by
  obtain ⟨S, hS0, hS⟩ := hX.exists_sum_le
  obtain ⟨h, δ, hδ, H⟩ := hX.exists_forall_integral_norm_le B (add_nonneg hC zero_le_one) hε
  obtain ⟨h', δ', hδ', H'⟩ := hX.exists_forall_integral_norm_le B
    (add_nonneg (zero_le_one (α := ℝ)) zero_le_one) hε
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max (2 * h / δ) (h' / δ'))
  refine ⟨M₀ + 1, Nat.succ_pos _, fun M hM => ?_⟩
  have hMpos : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMM : max (2 * h / δ) (h' / δ') ≤ (M : ℝ) := hM₀.trans (by exact_mod_cast (by omega : M₀ ≤ M))
  have e1 : (h : ℝ) / M ≤ δ / 2 := by
    rw [div_le_iff₀ hMr]
    have := (le_max_left _ _).trans hMM
    rw [div_le_iff₀ hδ] at this; linarith
  have e2 : (h' : ℝ) / M ≤ δ' := by
    rw [div_le_iff₀ hMr]
    have := (le_max_right _ _).trans hMM
    rw [div_le_iff₀ hδ'] at this; linarith
  have hB : ∀ (k : ℕ) (t s : ℤ), |t - s| ≤ k → |bartlett M (s - t) - 1| ≤ (k : ℝ) / M := by
    intro k t s hts
    refine (abs_bartlett_sub_one_le M _).trans ?_
    gcongr
    rw [abs_sub_comm] at hts
    exact_mod_cast hts
  have hs2 : Tendsto (fun n => 2 * weightedHilbertSchmidtSq (I n) (c n) (w n) +
      2 * (S * (2 * M * (2 * √(weightedHilbertSchmidtSq (I n) (c n) (w n)))))) l (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hw.weightedHilbertSchmidtSq
    rw [Real.sqrt_zero] at h0
    simpa using (hw.weightedHilbertSchmidtSq.const_mul 2).add
      ((((h0.const_mul 2).const_mul (2 * (M : ℝ))).const_mul S).const_mul 2)
  filter_upwards [H, H', hw.schur, hw.nearDiagonal h (δ / 2) (half_pos hδ), hw.sq_le,
    hs2.eventually (gt_mem_nhds hδ)] with n h1 h1' h2 h3 h4 h5
  have hBS := schurBound_bartlett (I n) hMpos
  have hm := hX.memLp n
  constructor
  · have := (h1 _ (h2.sub hBS) (fun t ht s hs hts => ?_)).2 ((weightedHilbertSchmidtSq_sub_le _ _ _ _).trans
      (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (weightedHilbertSchmidtSq_le_of_banded (M := M) ?_ ?_ (hS n)
        h4 (by positivity)) zero_le_two)) h5.le))
    · simpa only [weightedForm_sub] using this
    · have a1 := h3 t ht s hs hts
      have a2 := (hB h t s hts).trans e1
      have : w n t s - bartlett M (s - t) = (w n t s - 1) - (bartlett M (s - t) - 1) := by ring
      rw [this]
      exact (abs_sub _ _).trans (by linarith)
    · intro t _ s _
      rw [abs_of_nonneg (bartlett_nonneg _ _)]; exact bartlett_le_one _ _
    · intro t _ s _ hts
      exact bartlett_eq_zero hMpos hts
  · have := (h1' _ (hBS.sub (SchurBound.const (I n)))
      (fun t _ s _ hts => (hB h' t s hts).trans e2)).1
    simp only [weightedForm_sub] at this
    rw [integral_sub (integrable_weightedForm _ B hm hm) (integrable_weightedForm _ B hm hm),
      integral_weightedForm (fun _ _ => 1) B hm hm] at this
    simpa only [one_smul] using this

end ShortRange

end LongRunVariance
