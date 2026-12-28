/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Projections

/-!
# Linear processes

Two-sided linear processes `X t = ∑ⱼ A j (ε (t - j))`, with martingale difference innovations and operator
coefficients that are summable in norm, are short-range dependent. The innovations can be conditionally
heteroskedastic.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] {X : ∀ n, ℤ → Ω n → E}

/-- **Linear processes.** The scale of the innovations is `σ n`, with `#(I n) * σ n ^ 2` bounded, and their squares
are uniformly integrable relative to `σ n ^ 2`. The series converges in `L²`. -/
theorem exists_shortRange_of_linearProcess {ℱ : ∀ n, Filtration ℤ (mΩ n)} {ε : ∀ n, ℤ → Ω n → F}
    {A : ℤ → F →L[ℝ] E} (hA : Summable fun j => ‖A j‖) {σ : ι → ℝ} (hσ : ∀ n, 0 ≤ σ n) {S : ℝ}
    (hS : ∀ n, ((I n).card : ℝ) * σ n ^ 2 ≤ S) (hε : ∀ n s, MemLp (ε n s) 2 (μ n))
    (hadapt : ∀ n s, StronglyMeasurable[ℱ n s] (ε n s))
    (hmds : ∀ n s, (μ n)[ε n s | ℱ n (s - 1)] =ᵐ[μ n] 0)
    (hvar : ∀ n s, ∫ ω, ‖ε n s ω‖ ^ 2 ∂μ n ≤ σ n ^ 2)
    (hUI : ∀ η > 0, ∃ K, ∀ᶠ n in l, ∀ s,
      ((I n).card : ℝ) * ∫ ω in {ω | K * σ n < ‖ε n s ω‖}, ‖ε n s ω‖ ^ 2 ∂μ n ≤ η)
    (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n))
    (hlim : ∀ n, ∀ t ∈ I n, Tendsto (fun M : ℕ =>
      ∫ ω, ‖X n t ω - ∑ j ∈ Finset.Icc (-M : ℤ) M, A j (ε n (t - j) ω)‖ ^ 2 ∂μ n) atTop (𝓝 0)) :
    ∃ C, 1 ≤ C ∧ ShortRangeWith l μ ℱ I (fun n _ => C * σ n) X := by
  set δ : ℤ → ℝ := fun j => ‖A (-j)‖ with hδdef
  have hδ : Summable δ := (Equiv.neg ℤ).summable_iff.2 hA
  obtain ⟨ρ, hρ0, s, hρs, -⟩ := NNReal.exists_pos_sum_of_countable (one_ne_zero (α := NNReal)) ℤ
  set e : ℤ → ℝ := fun j => δ j + ρ j with he
  have hδe : ∀ j, δ j ≤ e j := fun j => le_add_of_nonneg_right (ρ j).2
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => norm_nonneg _
  have he0 : ∀ j, 0 < e j := fun j => add_pos_of_nonneg_of_pos (hδ0 j) (by exact_mod_cast hρ0 j)
  have hes : Summable e := hδ.add (NNReal.summable_coe.2 hρs.summable)
  set T := ∑' j, e j
  have hT : ∀ j, e j ≤ T := fun j => hes.le_tsum j fun i _ => (he0 i).le
  have hT0 : 0 < T := (he0 0).trans_le (hT 0)
  have hD : ∀ n t j ω, ‖A (-j) (ε n (t + j) ω)‖ ≤ δ j * ‖ε n (t + j) ω‖ := fun n t j ω =>
    (A (-j)).le_opNorm _
  have hD2 : ∀ n t j, ∫ ω, ‖A (-j) (ε n (t + j) ω)‖ ^ 2 ∂μ n ≤ δ j ^ 2 * σ n ^ 2 := fun n t j => by
    refine (integral_mono (((A (-j)).comp_memLp' (hε n (t + j))).norm.integrable_sq)
      ((hε n (t + j)).norm.integrable_sq.const_mul (δ j ^ 2)) fun ω => ?_).trans ?_
    · beta_reduce
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hD n t j ω) 2
    · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hvar _ _) (sq_nonneg _)
  refine ⟨T + 1, by linarith, fun j => T / e j, (T + 1) ^ 2 * S, fun n t j ω => A (-j) (ε n (t + j) ω),
    fun j => (one_le_div (he0 j)).2 (hT j), ?_, fun n t => mul_nonneg (by linarith) (hσ n), fun n => ?_,
    fun n => ⟨hX n, fun j => ⟨fun t _ => (A (-j)).comp_memLp' (hε n (t + j)), fun t _ =>
      (A (-j)).continuous.comp_stronglyMeasurable (hadapt n (t + j)), fun t _ => ?_⟩, fun t _ J => ?_,
      fun t ht => ?_⟩, fun j η hη => ?_⟩
  · simp_rw [inv_div]; exact hes.div_const T
  · rw [Finset.sum_const, nsmul_eq_mul, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hS n) (sq_nonneg _)
  · have h1 := (A (-j)).comp_condExp_comm ((hε n (t + j)).integrable one_le_two) (m := ℱ n (t + j - 1))
    filter_upwards [h1, hmds n (t + j)] with ω h2 h3
    refine h2.symm.trans ?_
    simp [h3]
  · calc _ ≤ ∑ j ∈ J, T * σ n ^ 2 * e j := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (mul_le_mul_of_nonneg_left (hD2 n t j) (div_nonneg hT0.le (he0 j).le)).trans ?_
          rw [div_mul_eq_mul_div, div_le_iff₀ (he0 j)]
          have h1 : δ j ^ 2 ≤ e j ^ 2 := pow_le_pow_left₀ (hδ0 j) (hδe j) 2
          nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hT0.le (sq_nonneg (σ n)))]
      _ ≤ T * σ n ^ 2 * T := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hes.sum_le_tsum J fun i _ => (he0 i).le) (by positivity)
      _ ≤ _ := by
          rw [mul_pow]
          nlinarith [sq_nonneg (σ n), mul_nonneg hT0.le (sq_nonneg (σ n))]
  · refine (hlim n t ht).congr fun M => ?_
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    congr 3
    refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_ <;> intro j hj
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · rw [Finset.mem_Icc] at hj ⊢; omega
    · simp
    · simp
    · simp [sub_eq_add_neg]
  · obtain ⟨K, hK⟩ := hUI (η / T ^ 2) (by positivity)
    refine ⟨|K| * T, hK.mono fun n hn => ?_⟩
    have h1 : ∀ t ∈ I n, ∫ ω in {ω | |K| * T * ((T + 1) * σ n) < ‖A (-j) (ε n (t + j) ω)‖},
        ‖A (-j) (ε n (t + j) ω)‖ ^ 2 ∂μ n ≤
        T ^ 2 * ∫ ω in {ω | K * σ n < ‖ε n (t + j) ω‖}, ‖ε n (t + j) ω‖ ^ 2 ∂μ n := fun t _ => by
      have hj : ∀ ω, ‖A (-j) (ε n (t + j) ω)‖ ≤ T * ‖ε n (t + j) ω‖ := fun ω =>
        (hD n t j ω).trans (mul_le_mul_of_nonneg_right ((hδe j).trans (hT j)) (norm_nonneg _))
      have i1 := (hε n (t + j)).norm.integrable_sq.const_mul (T ^ 2)
      rw [← integral_const_mul]
      refine (setIntegral_mono (((A (-j)).comp_memLp' (hε n (t + j))).norm.integrable_sq.integrableOn)
        i1.integrableOn fun ω => ?_).trans (setIntegral_mono_set i1.integrableOn
          (.of_forall fun _ => by positivity) (.of_forall fun ω hω => ?_))
      · beta_reduce
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hj ω) 2
      · have h2 : |K| * T * ((T + 1) * σ n) < T * ‖ε n (t + j) ω‖ := lt_of_lt_of_le hω (hj ω)
        have h3 : |K| * ((T + 1) * σ n) < ‖ε n (t + j) ω‖ :=
          lt_of_mul_lt_mul_left (by linarith) hT0.le
        have h4 : K * σ n ≤ |K| * ((T + 1) * σ n) :=
          mul_le_mul (le_abs_self K) (by nlinarith [hσ n]) (hσ n) (abs_nonneg K)
        exact h4.trans_lt h3
    rcases (I n).eq_empty_or_nonempty with h0 | h0
    · simp [h0, hη.le]
    have hc : (0 : ℝ) < (I n).card := by exact_mod_cast Finset.card_pos.2 h0
    calc _ ≤ ∑ t ∈ I n, T ^ 2 * (η / T ^ 2 / (I n).card) := by
          refine Finset.sum_le_sum fun t ht => (h1 t ht).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          rw [le_div_iff₀ hc, mul_comm]; exact hn _
      _ = η := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

end LongRunVariance
