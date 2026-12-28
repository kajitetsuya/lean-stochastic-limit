/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.EdgeworthCharFun

/-!
# An integrable envelope for the error of the Edgeworth expansion

`exists_gaussianEnvelope` puts the bounds of `NormalApproximation.EdgeworthCharFun` in the form in which the
expansions of distribution functions, densities, and lattice probabilities use them.
-/

open MeasureTheory Finset Filter
open scoped Topology Nat

namespace NormalApproximation

/-- The envelope: a polynomial in `|t|` times a normal factor. -/
noncomputable def gaussianEnvelope (L : ℕ) (t : ℝ) : ℝ := (1 + |t|) ^ L * Real.exp (-(t ^ 2 / 8))

theorem gaussianEnvelope_nonneg (L : ℕ) (t : ℝ) : 0 ≤ gaussianEnvelope L t := by unfold gaussianEnvelope; positivity

theorem continuous_gaussianEnvelope (L : ℕ) : Continuous (gaussianEnvelope L) := by unfold gaussianEnvelope; fun_prop

theorem abs_mul_gaussianEnvelope_le (L : ℕ) (t : ℝ) : |t| * gaussianEnvelope L t ≤ gaussianEnvelope (L + 1) t := by
  have h : 0 ≤ (1 + |t|) ^ L * Real.exp (-(t ^ 2 / 8)) := by positivity
  unfold gaussianEnvelope
  rw [pow_succ' (1 + |t|)]
  nlinarith

theorem integrable_gaussianEnvelope (L : ℕ) : Integrable (gaussianEnvelope L) := by
  have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 16 by norm_num)).const_mul
    (L ! * Real.exp 5)
  refine h.mono' (continuous_gaussianEnvelope L).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (gaussianEnvelope_nonneg L t), gaussianEnvelope]
  have h1 := Real.pow_div_factorial_le_exp (1 + |t|) (by positivity) L
  have hn : (0 : ℝ) < L ! := by exact_mod_cast L.factorial_pos
  rw [div_le_iff₀ hn] at h1
  calc _ ≤ Real.exp (1 + |t|) * L ! * Real.exp (-(t ^ 2 / 8)) := by gcongr
    _ = L ! * Real.exp (1 + |t| - t ^ 2 / 8) := by
      rw [sub_eq_add_neg, Real.exp_add (1 + |t|)]; ring
    _ ≤ L ! * Real.exp (5 + -(1 / 16) * t ^ 2) := by
      gcongr
      rw [← sq_abs]; nlinarith [sq_nonneg (|t| - 8)]
    _ = _ := by rw [Real.exp_add]; ring

theorem exists_norm_edgeworthSum_le (μ : Measure ℝ) (J : ℕ) :
    ∃ L : ℕ, ∃ K, 0 ≤ K ∧ ∀ s t : ℝ, |s| ≤ 1 → ‖edgeworthSum μ J s t‖ ≤ K * (1 + |t|) ^ L := by
  set d : ℕ → ℕ := fun j => (edgeworthPoly μ j).natDegree
  set a : ℕ → ℝ := fun j => ∑ i ∈ range (d j + 1), |(edgeworthPoly μ j).coeff i|
  have ha : ∀ j, 0 ≤ a j := fun j => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨∑ j ∈ range (J + 1), d j, ∑ j ∈ range (J + 1), a j, sum_nonneg fun j _ => ha j,
    fun s t hs => ?_⟩
  have ht : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  rw [edgeworthSum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg s) hs)).trans ?_
  rw [Polynomial.aeval_eq_sum_range, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
  rw [norm_smul, Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : i ≤ ∑ j ∈ range (J + 1), d j :=
    (Nat.lt_succ_iff.1 (mem_range.1 hi)).trans (single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hj)
  exact (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans (pow_le_pow_right₀ ht h1)

/-- Bounds with an integrable envelope for the error of the expansion in the range `|t| ≤ δ √n`, and
for the expansion itself outside that range. -/
theorem exists_gaussianEnvelope {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ} (hJ : MemLp id (J + 2 : ℕ) μ) :
    ∃ L : ℕ, ∀ η : ℝ, 0 < η → ∀ δ₀ : ℝ, 0 < δ₀ → ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ C, 0 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ,
      (|t| ≤ δ * √n →
        ‖charFun μ ((√n)⁻¹ * t) ^ n - Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J (√n)⁻¹ t‖ ≤
          (√n)⁻¹ ^ J * (η + C * (√n)⁻¹) * (|t| * gaussianEnvelope L t)) ∧
      (δ * √n ≤ |t| → ‖(Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J (√n)⁻¹ t : ℂ)‖ ≤
        C * Real.exp (-(δ ^ 2 / 8)) ^ n * gaussianEnvelope L t) := by
  obtain ⟨L₀, K, hK, hE⟩ := exists_norm_edgeworthSum_le μ J
  set L := max L₀ ((J + 2) * (J + 1)) with hL
  have hL1 : L₀ ≤ L := le_max_left _ _
  have hL2 : (J + 2) * (J + 1) ≤ L := le_max_right _ _
  have hL3 : J + 1 ≤ L := le_trans (by nlinarith) hL2
  refine ⟨L, fun η hη δ₀ hδ₀ => ?_⟩
  obtain ⟨δ₁, hδ₁, -, C, hC, hb⟩ := norm_charFun_pow_sub_le h0 h1 hJ hη
  set δ := min δ₁ δ₀
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  refine ⟨δ, hδ, min_le_right _ _, max C K, le_max_of_le_left hC, fun n hn t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    refine (hb n hn t (ht.trans (by gcongr; exact min_le_left _ _))).trans ?_
    have hW : |t| ^ (J + 2) * Real.exp (-(t ^ 2 / 8)) ≤ |t| * gaussianEnvelope L t := by
      rw [gaussianEnvelope, pow_succ' |t|, mul_assoc]
      gcongr
      exact (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans (pow_le_pow_right₀ ht1 hL3)
    have hW2 : |t| * (1 + |t|) ^ ((J + 2) * (J + 1)) * Real.exp (-(t ^ 2 / 3)) ≤
        |t| * gaussianEnvelope L t := by
      rw [gaussianEnvelope, mul_assoc |t|]
      gcongr
      norm_num
    have hW0 : 0 ≤ |t| * gaussianEnvelope L t := mul_nonneg (abs_nonneg t) (gaussianEnvelope_nonneg L t)
    calc _ ≤ (√(n : ℝ))⁻¹ ^ J * (η * (|t| * gaussianEnvelope L t) +
          max C K * (√(n : ℝ))⁻¹ * (|t| * gaussianEnvelope L t)) := by
          gcongr
          exact le_max_left _ _
      _ = _ := by ring
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hs1 : |(√(n : ℝ))⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hn1)
    have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
    have ht2 : δ ^ 2 * n ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) ht 2
      rwa [mul_pow, Real.sq_sqrt hn0.le, sq_abs] at this
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, gaussianEnvelope]
    have h3 : Real.exp (-(t ^ 2 / 2)) ≤ Real.exp (-(δ ^ 2 / 8)) ^ n * Real.exp (-(t ^ 2 / 8)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [sq_nonneg t]
    calc _ ≤ (Real.exp (-(δ ^ 2 / 8)) ^ n * Real.exp (-(t ^ 2 / 8))) * (K * (1 + |t|) ^ L) := by
          refine mul_le_mul h3 ((hE _ t hs1).trans ?_) (norm_nonneg _) (by positivity)
          gcongr
      _ ≤ (Real.exp (-(δ ^ 2 / 8)) ^ n * Real.exp (-(t ^ 2 / 8))) * (max C K * (1 + |t|) ^ L) := by
          gcongr; exact le_max_right _ _
      _ = _ := by ring

end NormalApproximation
