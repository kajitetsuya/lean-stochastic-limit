/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit

/-!
# Variances of partial sums

Elementary facts used by the examples: a bounded perturbation does not change the limit of `E A_n² / n`, and
the limit of `E S_n² / n` gives the variances of the normalized partial sums up to `⌊n t⌋`.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped ENNReal NNReal

namespace FunctionalLimitExamples

section Var
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A bounded perturbation does not change the limit of `E A_n² / n`. -/
theorem tendsto_integral_add_sq_div {A B : ℕ → Ω → ℝ} (hA : ∀ n, MemLp (A n) 2 P) (hB : ∀ n, MemLp (B n) 2 P)
    {v C : ℝ} (hAv : ∀ n : ℕ, ∫ ω, A n ω ^ 2 ∂P = n * v) (hBv : ∀ n, ∫ ω, B n ω ^ 2 ∂P ≤ C) :
    Tendsto (fun n : ℕ => (∫ ω, (A n ω + B n ω) ^ 2 ∂P) / n) atTop (𝓝 v) := by
  have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hb : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹ * (v + C) + C * ((√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹)) atTop (𝓝 0) := by
    simpa using (hsq.mul_const (v + C)).add ((hsq.mul hsq).const_mul C)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s, s = √(n : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hn0
  have hss : (n : ℝ) = s * s := by rw [hs, Real.mul_self_sqrt hn0.le]
  have iA := (hA n).integrable_sq
  have iB := (hB n).integrable_sq
  have iAB : Integrable (fun ω => A n ω * B n ω) P := (hA n).integrable_mul (hB n)
  have e : ∫ ω, (A n ω + B n ω) ^ 2 ∂P = n * v + 2 * ∫ ω, A n ω * B n ω ∂P + ∫ ω, B n ω ^ 2 ∂P := by
    rw [← hAv n, ← integral_const_mul, ← integral_add iA (iAB.const_mul 2)]
    refine Eq.trans ?_ (integral_add (iA.add (iAB.const_mul 2)) iB)
    exact integral_congr_ae (.of_forall fun ω => by ring)
  have h1 : |2 * ∫ ω, A n ω * B n ω ∂P| ≤ s⁻¹ * (n * v) + s * ∫ ω, B n ω ^ 2 ∂P := by
    rw [← hAv n, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (iA.const_mul _) (iB.const_mul _)]
    refine abs_integral_le_integral_abs.trans (integral_mono (iAB.const_mul 2).abs
      ((iA.const_mul _).add (iB.const_mul _)) fun ω => ?_)
    beta_reduce
    have h2 : s⁻¹ * A n ω ^ 2 + s * B n ω ^ 2 - 2 * (A n ω * B n ω) = s⁻¹ * (A n ω - s * B n ω) ^ 2 := by
      field_simp; ring
    have h3 : s⁻¹ * A n ω ^ 2 + s * B n ω ^ 2 + 2 * (A n ω * B n ω) = s⁻¹ * (A n ω + s * B n ω) ^ 2 := by
      field_simp; ring
    have h4 : 0 ≤ s⁻¹ * (A n ω - s * B n ω) ^ 2 := by positivity
    have h5 : 0 ≤ s⁻¹ * (A n ω + s * B n ω) ^ 2 := by positivity
    rw [abs_le]; constructor <;> linarith
  have hB0 : 0 ≤ ∫ ω, B n ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have e2 : (∫ ω, (A n ω + B n ω) ^ 2 ∂P) / n - v =
      (2 * ∫ ω, A n ω * B n ω ∂P + ∫ ω, B n ω ^ 2 ∂P) / n := by rw [e]; field_simp; ring
  rw [e2, Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_le_iff₀ hn0, ← hs]
  have h6 : s * ∫ ω, B n ω ^ 2 ∂P ≤ s * C := mul_le_mul_of_nonneg_left (hBv n) hs0.le
  have h7 : (s⁻¹ * (v + C) + C * (s⁻¹ * s⁻¹)) * n = s⁻¹ * (n * v) + s * C + C := by
    rw [hss]; field_simp
  rw [h7]
  calc _ ≤ |2 * ∫ ω, A n ω * B n ω ∂P| + |∫ ω, B n ω ^ 2 ∂P| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg hB0]; linarith [hBv n]

omit [IsProbabilityMeasure P] in
/-- From `E S_n² / n → v` to the variances of the normalized partial sums up to `⌊n t⌋`. -/
theorem tendsto_integral_sq_sum_floor {X : ℤ → Ω → ℝ} {v : ℝ}
    (hσ : Tendsto (fun n : ℕ => (∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), X t ω) ^ 2 ∂P) / n) atTop (𝓝 v))
    (t : unitInterval) : Tendsto (fun n : ℕ => ∫ ω, (∑ s ∈ Finset.Ico 0 (⌊linearClock n t⌋₊ : ℤ),
      normalizedRow X n s ω) ^ 2 ∂P) atTop (𝓝 (v * t)) := by
  have hlim := tendsto_floor_linearClock_div t
  set m : ℕ → ℕ := fun n => ⌊linearClock n t⌋₊ with hm
  set a : ℕ → ℝ := fun k => (∫ ω, (∑ t ∈ Finset.Ico 0 (k : ℤ), X t ω) ^ 2 ∂P) / k with ha
  have e : ∀ n : ℕ, ∫ ω, (∑ s ∈ Finset.Ico 0 (m n : ℤ), normalizedRow X n s ω) ^ 2 ∂P =
      a (m n) * ((m n : ℝ) / n) := fun n => by
    have h1 : ∀ ω, (∑ s ∈ Finset.Ico 0 (m n : ℤ), normalizedRow X n s ω) ^ 2 =
        (n : ℝ)⁻¹ * (∑ s ∈ Finset.Ico 0 (m n : ℤ), X s ω) ^ 2 := fun ω => by
      simp only [normalizedRow, smul_eq_mul]
      rw [← Finset.mul_sum, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [h1]
    rw [integral_const_mul, ha]
    rcases Nat.eq_zero_or_pos (m n) with h2 | h2
    · simp [h2]
    · have : (m n : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
      beta_reduce
      field_simp
  change Tendsto (fun n : ℕ => ∫ ω, (∑ s ∈ Finset.Ico 0 (m n : ℤ), normalizedRow X n s ω) ^ 2 ∂P) atTop _
  simp_rw [e]
  rcases t.2.1.eq_or_lt with h0 | h0
  · have h1 : ∀ n, m n = 0 := fun n => by
      have : linearClock n t = t * n := mul_comm _ _
      simp only [hm]; rw [this, ← h0]; simp
    simp [h1, ← h0]
  · refine (hσ.comp ?_).mul hlim
    have h2 : Tendsto (fun n : ℕ => (t : ℝ) * n) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop h0
    refine (tendsto_nat_floor_atTop.comp h2).congr fun n => ?_
    have : linearClock n t = t * n := mul_comm _ _
    simp only [hm, Function.comp]; rw [this]

/-- The variance of a sum of independent centered variables. -/
theorem integral_sq_sum_of_iIndepFun {ε : ℤ → Ω → ℝ} (hm : ∀ t, MemLp (ε t) 2 P) (hi : iIndepFun ε P)
    (hz : ∀ t, ∫ ω, ε t ω ∂P = 0) {v : ℝ} (hv : ∀ t, ∫ ω, ε t ω ^ 2 ∂P = v) (n : ℕ) :
    ∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), ε t ω) ^ 2 ∂P = n * v := by
  have h2 := IndepFun.variance_sum (s := Finset.Ico 0 (n : ℤ)) (fun t _ => hm t)
    fun s _ t _ hst => hi.indepFun hst
  have h3 : ∀ t, Var[ε t; P] = v := fun t => by
    rw [variance_of_integral_eq_zero (hm t).aestronglyMeasurable.aemeasurable (hz t), hv]
  have h4 : ∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), ε t) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun t _ => (hm t).integrable one_le_two]
    exact Finset.sum_eq_zero fun t _ => hz t
  rw [variance_of_integral_eq_zero (Finset.aemeasurable_sum _ fun t _ =>
    (hm t).aestronglyMeasurable.aemeasurable) h4] at h2
  simpa [h3] using h2

/-- Telescoping. -/
theorem sum_Ico_sub_one (x : ℤ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Ico 0 (n : ℤ), x (t - 1) = ∑ t ∈ Finset.Ico 0 (n : ℤ), x t + x (-1) - x (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Finset.Ico 0 ((n + 1 : ℕ) : ℤ) = insert (n : ℤ) (Finset.Ico 0 (n : ℤ)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    push_cast; rw [add_sub_cancel_right]; ring
end Var

end FunctionalLimitExamples
