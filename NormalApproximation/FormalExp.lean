/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential of a formal power series and of its truncations

For a power series `B` without constant term, `coeff_exp_subst` computes the coefficients of
`exp B`, and `norm_exp_sub_sum_coeff_le` bounds the distance between the exponential of a
truncation of `B` at a complex number and the truncation of the formal exponential. This single
estimate serves both steps of an Edgeworth expansion: the passage from moments to cumulants, and the
expansion of the characteristic function of a normalized sum.
-/

open Finset PowerSeries
open scoped Nat Polynomial

namespace NormalApproximation

section Algebra

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
theorem coeff_pow_of_lt {B : A⟦X⟧} (hB : constantCoeff B = 0) {j r : ℕ} (h : j < r) :
    coeff j (B ^ r) = 0 :=
  X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd (X_dvd_iff.2 hB) r) j h

/-- The coefficients of the exponential of a power series without constant term. -/
theorem coeff_exp_subst {B : A⟦X⟧} (hB : constantCoeff B = 0) {j N : ℕ} (h : j < N) :
    coeff j ((exp A).subst B) = ∑ r ∈ range N, algebraMap ℚ A (1 / r !) * coeff j (B ^ r) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hB), finsum_eq_sum_of_support_subset]
  · exact sum_congr rfl fun r _ => by rw [coeff_exp, smul_eq_mul]
  · intro r hr
    by_contra hn
    refine hr ?_
    have : j < r := by simp at hn; omega
    simp only [coeff_pow_of_lt hB this, smul_zero]

theorem map_coeff_exp_subst {A' : Type*} [CommRing A'] [Algebra ℚ A'] (f : A →+* A') {B : A⟦X⟧}
    (hB : constantCoeff B = 0) (j : ℕ) :
    f (coeff j ((exp A).subst B)) = coeff j ((exp A').subst (B.map f)) := by
  have hB' : constantCoeff (B.map f) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hB,
      map_zero]
  rw [coeff_exp_subst hB j.lt_succ_self, coeff_exp_subst hB' j.lt_succ_self, map_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [map_mul, ← map_pow, coeff_map, ← RingHom.comp_apply, Subsingleton.elim (f.comp _)]

/-- The recursion for the coefficients of a formal exponential. -/
theorem coeff_succ_exp_subst {B : A⟦X⟧} (hB : constantCoeff B = 0) (n : ℕ) :
    (n + 1) * coeff (n + 1) ((exp A).subst B) =
      ∑ i ∈ range (n + 1), (i + 1) * coeff (i + 1) B * coeff (n - i) ((exp A).subst B) := by
  have h := congrArg (coeff n) (derivative_subst (f := exp A) (HasSubst.of_constantCoeff_zero' hB))
  rw [coeff_derivative, derivative_exp, mul_comm ((exp A).subst B), coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [mul_comm, h]
  exact sum_congr rfl fun i _ => by rw [coeff_derivative]; ring

theorem coeff_zero_exp_subst {B : A⟦X⟧} (hB : constantCoeff B = 0) :
    coeff 0 ((exp A).subst B) = 1 := by
  rw [coeff_exp_subst hB zero_lt_one]; simp

/-- The formal logarithm inverts the formal exponential. -/
theorem exp_subst_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    (exp A).subst (logOf f) = f := by
  have h : constantCoeff (f - 1) = 0 := by rw [map_sub, hf, map_one, sub_self]
  have hs := HasSubst.of_constantCoeff_zero' h
  rw [logOf_eq, ← subst_comp_subst_apply HasSubst.log hs, subst_exp_log, subst_add hs,
    subst_X hs, ← coe_substAlgHom hs, map_one]
  ring

end Algebra

/-! ### The norm of the coefficients -/

/-- The sum of the absolute values of the coefficients of a polynomial. -/
noncomputable def coeffNorm (p : ℂ[X]) : ℝ := ∑ l ∈ p.support, ‖p.coeff l‖

theorem coeffNorm_nonneg (p : ℂ[X]) : 0 ≤ coeffNorm p := sum_nonneg fun _ _ => norm_nonneg _

theorem coeffNorm_eq {p : ℂ[X]} {s : Finset ℕ} (h : p.support ⊆ s) :
    coeffNorm p = ∑ l ∈ s, ‖p.coeff l‖ :=
  sum_subset h fun l _ hl => by rw [Polynomial.notMem_support_iff.1 hl, norm_zero]

theorem coeffNorm_add_le (p q : ℂ[X]) : coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  rw [coeffNorm_eq (Polynomial.support_add (p := p) (q := q)),
    coeffNorm_eq (p := p) (subset_union_left (s₂ := q.support)),
    coeffNorm_eq (p := q) (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun l _ => by rw [Polynomial.coeff_add]; exact norm_add_le _ _

theorem coeffNorm_monomial_mul (n : ℕ) (a : ℂ) (q : ℂ[X]) :
    coeffNorm (Polynomial.monomial n a * q) ≤ ‖a‖ * coeffNorm q := by
  have h : (Polynomial.monomial n a * q).support ⊆ q.support.map (addRightEmbedding n) := by
    intro l hl
    rw [Polynomial.mem_support_iff, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul'] at hl
    split_ifs at hl with hn
    · exact Finset.mem_map.2 ⟨l - n, Polynomial.mem_support_iff.2 fun h0 => hl (by rw [h0, mul_zero]),
        by simp [Nat.sub_add_cancel hn]⟩
    · simp at hl
  rw [coeffNorm_eq h, sum_map, coeffNorm, mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [addRightEmbedding_apply, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, norm_mul]

theorem coeffNorm_mul_le (p q : ℂ[X]) : coeffNorm (p * q) ≤ coeffNorm p * coeffNorm q := by
  have hs : ∀ s : Finset ℕ, coeffNorm ((∑ l ∈ s, Polynomial.monomial l (p.coeff l)) * q) ≤
      (∑ l ∈ s, ‖p.coeff l‖) * coeffNorm q := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coeffNorm]
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha, add_mul, add_mul]
      exact (coeffNorm_add_le _ _).trans (add_le_add (coeffNorm_monomial_mul _ _ _) ih)
  have h := hs p.support
  rwa [← Polynomial.as_sum_support p] at h

theorem coeffNorm_pow_le (p : ℂ[X]) (r : ℕ) : coeffNorm (p ^ r) ≤ coeffNorm p ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, coeffNorm_eq (s := {0}) (by
      intro l hl
      by_contra h0
      exact Polynomial.mem_support_iff.1 hl (by rw [Polynomial.coeff_one, ite_eq_right (by simpa using h0)]))]
    simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact (coeffNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffNorm_nonneg p))

/-- The error of dropping the coefficients of a polynomial beyond a given order. -/
theorem norm_eval_sub_sum_coeff_le (p : ℂ[X]) (J : ℕ) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ‖p.eval s - ∑ l ∈ range (J + 1), p.coeff l * s ^ l‖ ≤ ‖s‖ ^ (J + 1) * coeffNorm p := by
  set N := max (J + 1) (p.natDegree + 1)
  have hN : range (J + 1) ⊆ range N := range_subset_range.2 (le_max_left _ _)
  rw [Polynomial.eval_eq_sum_range' (n := N) (by simp [N]) s, ← sum_sdiff hN, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  rw [coeffNorm_eq (s := range N) (fun l hl => mem_range.2 ((Polynomial.le_natDegree_of_mem_supp l hl).trans_lt
    (by simp [N]))), mul_sum]
  refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
    fun l _ _ => by positivity)
  rw [norm_mul, norm_pow, mul_comm]
  have hl' : J + 1 ≤ l := by simp at hl; omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg s) hs hl') (norm_nonneg _)

/-! ### The estimate -/

/-- The exponential of the truncation of a power series `B` without constant term is the truncation
of the formal exponential up to an error of the next order. -/
theorem norm_exp_sub_sum_coeff_le {B : ℂ⟦X⟧} (hB : constantCoeff B = 0) (J : ℕ) {s : ℂ}
    (hs : ‖s‖ ≤ 1) {M : ℝ} (hM : ∑ v ∈ range (J + 1), ‖coeff v B‖ ≤ M) :
    ‖Complex.exp (∑ v ∈ range (J + 1), coeff v B * s ^ v) -
        ∑ j ∈ range (J + 1), coeff j ((exp ℂ).subst B) * s ^ j‖ ≤
      (J + 2) * ‖s‖ ^ (J + 1) * (M * (1 + M) ^ J) *
        Real.exp ‖∑ v ∈ range (J + 1), coeff v B * s ^ v‖ := by
  set b : ℂ[X] := trunc (J + 1) B with hb
  have hbc : ∀ v, b.coeff v = if v < J + 1 then coeff v B else 0 := fun v => coeff_trunc _ _ _
  have hbs : b.support ⊆ range (J + 1) := fun v hv => by
    by_contra h
    exact Polynomial.mem_support_iff.1 hv (by rw [hbc, ite_eq_right (by simpa using h)])
  have hM0 : 0 ≤ M := (sum_nonneg fun _ _ => norm_nonneg _).trans hM
  have hbM : coeffNorm b ≤ M := by
    rw [coeffNorm_eq hbs]
    refine le_trans (le_of_eq (sum_congr rfl fun v hv => ?_)) hM
    rw [hbc, ite_eq_left (mem_range.1 hv)]
  have hbe : b.eval s = ∑ v ∈ range (J + 1), coeff v B * s ^ v := by
    rw [Polynomial.eval_eq_sum_range' (n := J + 1) (by
      have := natDegree_trunc_lt B J; simpa [hb] using this)]
    exact sum_congr rfl fun v hv => by rw [hbc, ite_eq_left (mem_range.1 hv)]
  have hb0 : b.coeff 0 = 0 := by rw [hbc]; simp [hB]
  have hbsn : ‖b.eval s‖ ≤ ‖s‖ * M := by
    have h := norm_eval_sub_sum_coeff_le b 0 hs
    simp only [zero_add, sum_range_one, hb0, zero_mul, sub_zero, pow_one] at h
    exact h.trans (by gcongr)
  rw [← hbe]
  set q : ℕ → ℂ[X] := fun r => b ^ r
  have hq : ∀ j ∈ range (J + 1), coeff j ((exp ℂ).subst B) =
      ∑ r ∈ range (J + 1), (1 / (r ! : ℂ)) * (b ^ r).coeff j := fun j hj => by
    rw [coeff_exp_subst hB (mem_range.1 hj)]
    refine sum_congr rfl fun r _ => ?_
    have h1 : (b ^ r).coeff j = coeff j (B ^ r) := by
      rw [← Polynomial.coeff_coe, Polynomial.coe_pow, ← coeff_coe_trunc_of_lt (mem_range.1 hj),
        ← coeff_coe_trunc_of_lt (f := B ^ r) (mem_range.1 hj), hb, trunc_trunc_pow]
    rw [h1]; simp
  have hsum : ∑ j ∈ range (J + 1), coeff j ((exp ℂ).subst B) * s ^ j =
      ∑ r ∈ range (J + 1), (1 / (r ! : ℂ)) * ∑ j ∈ range (J + 1), (b ^ r).coeff j * s ^ j := by
    rw [sum_congr rfl fun j hj => by rw [hq j hj, sum_mul], sum_comm]
    exact sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have h1 : ‖Complex.exp (b.eval s) - ∑ r ∈ range (J + 1), b.eval s ^ r / (r ! : ℂ)‖ ≤
      ‖s‖ ^ (J + 1) * (M * (1 + M) ^ J) * Real.exp ‖b.eval s‖ := by
    refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
    gcongr
    calc ‖b.eval s‖ ^ (J + 1) ≤ (‖s‖ * M) ^ (J + 1) := by gcongr
      _ = ‖s‖ ^ (J + 1) * (M * M ^ J) := by rw [mul_pow, pow_succ' M]
      _ ≤ _ := by gcongr; linarith
  have h2 : ∀ r ∈ range (J + 1), ‖b.eval s ^ r / (r ! : ℂ) -
      (1 / (r ! : ℂ)) * ∑ j ∈ range (J + 1), (b ^ r).coeff j * s ^ j‖ ≤
        ‖s‖ ^ (J + 1) * (M * (1 + M) ^ J) := fun r hr => by
    rw [div_eq_mul_one_div, mul_comm, ← mul_sub, norm_mul, ← Polynomial.eval_pow]
    have h3 : ‖(1 / (r ! : ℂ))‖ ≤ 1 := by
      rw [norm_div, norm_one, Complex.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast r.factorial_pos) (by positivity)
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have : ∑ j ∈ range (J + 1), ((1 : ℂ[X]).coeff j) * s ^ j = 1 := by
        rw [sum_range_succ', sum_eq_zero fun j _ => by simp [Polynomial.coeff_one]]; simp
      simp only [pow_zero, this, Polynomial.eval_one, sub_self, norm_zero, mul_zero]
      positivity
    · calc _ ≤ 1 * (‖s‖ ^ (J + 1) * coeffNorm (b ^ r)) := by
            gcongr; exact norm_eval_sub_sum_coeff_le _ _ hs
        _ ≤ 1 * (‖s‖ ^ (J + 1) * M ^ r) := by
            gcongr; exact (coeffNorm_pow_le b r).trans (by have := coeffNorm_nonneg b; gcongr)
        _ ≤ _ := by
            rw [one_mul]
            gcongr
            obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
            rw [pow_succ']
            gcongr
            have : m ≤ J := by have := mem_range.1 hr; omega
            calc M ^ m ≤ (1 + M) ^ m := by gcongr; linarith
              _ ≤ _ := pow_le_pow_right₀ (by linarith) this
  have hE : 1 ≤ Real.exp ‖b.eval s‖ := Real.one_le_exp (norm_nonneg _)
  set K := ‖s‖ ^ (J + 1) * (M * (1 + M) ^ J)
  have hK : 0 ≤ K := by positivity
  rw [hsum, ← sub_add_sub_cancel _ (∑ r ∈ range (J + 1), b.eval s ^ r / (r ! : ℂ)), ← sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add h1 ((norm_sum_le _ _).trans (sum_le_sum h2))).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  calc K * Real.exp ‖b.eval s‖ + (J + 1) * K ≤
      K * Real.exp ‖b.eval s‖ + (J + 1) * K * Real.exp ‖b.eval s‖ := by
        refine add_le_add le_rfl ?_
        exact le_mul_of_one_le_right (mul_nonneg (by positivity) hK) hE
    _ = _ := by simp only [K]; ring

end NormalApproximation
