/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.Cumulant

/-!
# The expansion of the characteristic function of a normalized sum

`edgeworthPoly μ j` is the polynomial that multiplies `n ^ (-j / 2)` in the Edgeworth expansion. For
a standardized law with a finite moment of order `J + 2`, `norm_charFun_pow_sub_le` bounds the
difference of the characteristic function of the normalized sum and its expansion of order `J`, in
the range `|t| ≤ δ √n`.
-/

open MeasureTheory Finset PowerSeries Filter Asymptotics
open scoped Topology Nat

namespace NormalApproximation

variable {μ : Measure ℝ}

/-- The generating series, in powers of `n ^ (-1 / 2)`, of the exponent of the characteristic
function of a normalized sum, without the normal term. -/
noncomputable def edgeworthSeries (μ : Measure ℝ) : (Polynomial ℝ)⟦X⟧ :=
  PowerSeries.mk fun v => if v = 0 then 0 else
    Polynomial.C (cumulant μ (v + 2) / (v + 2)!) * Polynomial.X ^ (v + 2)

/-- The polynomial that multiplies `n ^ (-j / 2)` in the Edgeworth expansion. -/
noncomputable def edgeworthPoly (μ : Measure ℝ) (j : ℕ) : Polynomial ℝ :=
  coeff j ((exp (Polynomial ℝ)).subst (edgeworthSeries μ))

theorem constantCoeff_edgeworthSeries (μ : Measure ℝ) : constantCoeff (edgeworthSeries μ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, edgeworthSeries, coeff_mk, ite_eq_left rfl]

@[simp]
theorem edgeworthPoly_zero (μ : Measure ℝ) : edgeworthPoly μ 0 = 1 :=
  coeff_zero_exp_subst (constantCoeff_edgeworthSeries μ)

/-- The first Edgeworth polynomial is `κ₃ z³ / 6`. -/
theorem edgeworthPoly_one (μ : Measure ℝ) :
    edgeworthPoly μ 1 = Polynomial.C (cumulant μ 3 / 6) * Polynomial.X ^ 3 := by
  rw [edgeworthPoly, coeff_exp_subst (constantCoeff_edgeworthSeries μ) one_lt_two]
  rw [show range 2 = range (1 + 1) from rfl, sum_range_succ, sum_range_one]
  simp [edgeworthSeries, coeff_one, Nat.factorial]
  norm_num

/-- The second Edgeworth polynomial is `κ₄ z⁴ / 24 + κ₃² z⁶ / 72`. -/
theorem edgeworthPoly_two (μ : Measure ℝ) :
    edgeworthPoly μ 2 = Polynomial.C (cumulant μ 4 / 24) * Polynomial.X ^ 4 +
      Polynomial.C (cumulant μ 3 ^ 2 / 72) * Polynomial.X ^ 6 := by
  have h := coeff_succ_exp_subst (constantCoeff_edgeworthSeries μ) 1
  have h1 := edgeworthPoly_one μ
  rw [edgeworthPoly] at h1
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, Nat.sub_zero, h1,
    Nat.sub_self, coeff_zero_exp_subst (constantCoeff_edgeworthSeries μ)] at h
  have s1 : coeff 1 (edgeworthSeries μ) =
      Polynomial.C (cumulant μ 3 / 6) * Polynomial.X ^ 3 := by
    simp [edgeworthSeries, Nat.factorial]; norm_num
  have s2 : coeff 2 (edgeworthSeries μ) =
      Polynomial.C (cumulant μ 4 / 24) * Polynomial.X ^ 4 := by
    simp [edgeworthSeries, Nat.factorial]; norm_num
  rw [s1, s2] at h
  norm_num at h
  have h2 : (2 : Polynomial ℝ) * edgeworthPoly μ 2 = 2 * (Polynomial.C (cumulant μ 4 / 24) *
      Polynomial.X ^ 4 + Polynomial.C (cumulant μ 3 ^ 2 / 72) * Polynomial.X ^ 6) := by
    rw [edgeworthPoly]
    rw [h, show (6 : ℕ) = 3 + 3 from rfl, pow_add,
      show cumulant μ 3 ^ 2 / 72 = 1 / 2 * (cumulant μ 3 / 6 * (cumulant μ 3 / 6)) by ring,
      Polynomial.C_mul, Polynomial.C_mul (a := cumulant μ 3 / 6)]
    have h3 : (2 : Polynomial ℝ) * Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
    linear_combination (-(Polynomial.C (cumulant μ 3 / 6) * Polynomial.X ^ 3 *
      (Polynomial.C (cumulant μ 3 / 6) * Polynomial.X ^ 3))) * h3
  exact mul_left_cancel₀ two_ne_zero h2

/-- The sum of the first terms of the expansion of the characteristic function. -/
noncomputable def edgeworthSum (μ : Measure ℝ) (J : ℕ) (s t : ℝ) : ℂ :=
  ∑ j ∈ range (J + 1), Polynomial.aeval (t * Complex.I) (edgeworthPoly μ j) * (s : ℂ) ^ j

/-- The expansion of the exponential of the cumulant polynomial. -/
theorem norm_exp_sub_edgeworthSum_le (μ : Measure ℝ) (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ s t : ℝ, |s| ≤ 1 →
      ‖Complex.exp (∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) *
          (t * Complex.I) ^ (v + 3) * s ^ (v + 1)) - edgeworthSum μ J s t‖ ≤
        C * |s| ^ (J + 1) * (|t| * (1 + |t|) ^ ((J + 2) * (J + 1))) *
          Real.exp ‖∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) *
            (t * Complex.I) ^ (v + 3) * s ^ (v + 1)‖ := by
  set K := ∑ v ∈ range J, |cumulant μ (v + 3) / (v + 3)!|
  have hK : 0 ≤ K := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(J + 2) * (K * (1 + K) ^ J), by positivity, fun s t hs => ?_⟩
  set B : ℂ⟦X⟧ := (edgeworthSeries μ).map
    (Polynomial.aeval (R := ℝ) (t * Complex.I : ℂ) : Polynomial ℝ →+* ℂ) with hBdef
  have hB : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hBdef, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_edgeworthSeries, map_zero]
  have hBs : ∀ v, coeff (v + 1) B =
      ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) * (t * Complex.I) ^ (v + 3) := fun v => by
    rw [hBdef, coeff_map, edgeworthSeries, coeff_mk, ite_eq_right v.succ_ne_zero]
    simp [Polynomial.aeval_C]
  have hB0 : coeff 0 B = 0 := by rw [coeff_zero_eq_constantCoeff_apply, hB]
  have ht1 : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hM : ∑ v ∈ range (J + 1), ‖coeff v B‖ ≤ K * (|t| * (1 + |t|) ^ (J + 1)) := by
    rw [sum_range_succ', hB0, norm_zero, add_zero, sum_mul]
    refine sum_le_sum fun v hv => ?_
    rw [hBs, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [pow_succ']
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
    have : v + 2 ≤ J + 1 := by have := mem_range.1 hv; omega
    exact (pow_le_pow_left₀ (abs_nonneg t) (by linarith) _).trans (pow_le_pow_right₀ ht1 this)
  have h := norm_exp_sub_sum_coeff_le hB J (s := s) (by simpa using hs) hM
  have e1 : ∑ v ∈ range (J + 1), coeff v B * (s : ℂ) ^ v = ∑ v ∈ range J,
      ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) * (t * Complex.I) ^ (v + 3) * s ^ (v + 1) := by
    rw [sum_range_succ', hB0, zero_mul, add_zero]
    exact sum_congr rfl fun v _ => by rw [hBs]
  have e2 : ∑ j ∈ range (J + 1), coeff j ((exp ℂ).subst B) * (s : ℂ) ^ j = edgeworthSum μ J s t :=
    sum_congr rfl fun j _ => by
      rw [hBdef, ← map_coeff_exp_subst _ (constantCoeff_edgeworthSeries μ)]; rfl
  rw [e1, e2] at h
  refine h.trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h3 : 1 + K * (|t| * (1 + |t|) ^ (J + 1)) ≤ (1 + K) * (1 + |t|) ^ (J + 2) := by
    have h4 : |t| * (1 + |t|) ^ (J + 1) ≤ (1 + |t|) ^ (J + 2) := by
      rw [pow_succ' _ (J + 1)]; gcongr; linarith
    have h5 : 1 ≤ (1 + |t|) ^ (J + 2) := one_le_pow₀ ht1
    nlinarith
  calc _ ≤ (J + 2) * |s| ^ (J + 1) * (K * (|t| * (1 + |t|) ^ (J + 1)) *
        ((1 + K) * (1 + |t|) ^ (J + 2)) ^ J) := by gcongr
    _ = (J + 2) * (K * (1 + K) ^ J) * |s| ^ (J + 1) *
        (|t| * (1 + |t|) ^ (J + 1 + (J + 2) * J)) := by
      rw [mul_pow, ← pow_mul, pow_add]; ring
    _ ≤ _ := by
      gcongr
      nlinarith

section Near

variable [IsProbabilityMeasure μ]

/-- Bounds near zero for the characteristic function and the exponential of the cumulant
polynomial. -/
theorem exists_near_zero (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ}
    (hJ : MemLp id (J + 2 : ℕ) μ) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u : ℝ, |u| ≤ δ →
      ‖charFun μ u - Complex.exp (cumulantPoly μ (J + 2) u)‖ ≤ η * |u| ^ (J + 2) ∧
      ‖charFun μ u‖ ≤ Real.exp (-(u ^ 2 / 4)) ∧
      ‖Complex.exp (cumulantPoly μ (J + 2) u)‖ ≤ Real.exp (-(u ^ 2 / 4)) ∧
      ‖∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) * (u * Complex.I) ^ (v + 3)‖ ≤
        u ^ 2 / 6 := by
  have h2 : MemLp id (0 + 2 : ℕ) μ := hJ.mono_exponent (by exact_mod_cast (by omega))
  have a1 := (charFun_sub_exp_cumulant_isLittleO hJ).bound hη
  have a2 := (charFun_sub_exp_cumulant_isLittleO h2).bound (show (0 : ℝ) < 1 / 6 by norm_num)
  set q : ℝ → ℂ := fun u =>
    ∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) * (u * Complex.I) ^ (v + 1)
  have hq : Continuous q := by fun_prop
  have hq0 : ‖q 0‖ < 1 / 6 := by simp [q]
  have a3 : ∀ᶠ u in 𝓝 (0 : ℝ), ‖q u‖ < 1 / 6 := hq.norm.continuousAt.eventually_lt continuousAt_const hq0
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (a1.and (a2.and a3))
  refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans (by norm_num), fun u hu => ?_⟩
  obtain ⟨b1, b2, b3⟩ := hb u (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (hu.trans (min_le_left _ _)).trans_lt (by linarith))
  have hu1 : |u| ≤ 1 / 2 := hu.trans (min_le_right _ _)
  have hu2 : u ^ 2 ≤ 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg u]
  have c4 : ‖∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) *
      (u * Complex.I) ^ (v + 3)‖ ≤ u ^ 2 / 6 := by
    have : ∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) * (u * Complex.I) ^ (v + 3) =
        (u * Complex.I) ^ 2 * q u := by
      rw [mul_sum]; exact sum_congr rfl fun v _ => by ring
    rw [this, norm_mul, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg u]
  refine ⟨by simpa [abs_pow] using b1, ?_, ?_, c4⟩
  · rw [show (0 + 2 : ℕ) = 0 + 2 from rfl, cumulantPoly_eq h0 h1 0 u] at b2
    simp only [range_zero, sum_empty, add_zero, zero_add, norm_pow, Real.norm_eq_abs, sq_abs] at b2
    have h3 := norm_le_norm_sub_add (charFun μ u) (Complex.exp (-(u ^ 2 / 2 : ℝ)))
    have h4 : ‖Complex.exp (-(u ^ 2 / 2 : ℝ))‖ = Real.exp (-(u ^ 2 / 2)) := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    rw [h4] at h3
    refine (h3.trans (add_le_add b2 le_rfl)).trans ?_
    have h6 : Real.exp (-(u ^ 2 / 4)) = Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 4) := by
      rw [← Real.exp_add]; ring_nf
    have h7 := Real.add_one_le_exp (u ^ 2 / 4)
    have h8 := Real.add_one_le_exp (-(u ^ 2 / 2))
    have h9 : (2 / 3 : ℝ) ≤ Real.exp (-(u ^ 2 / 2)) := by linarith
    rw [h6]
    nlinarith [sq_nonneg u]
  · rw [Complex.norm_exp, cumulantPoly_eq h0 h1]
    refine Real.exp_le_exp.2 ?_
    have h3 := (Complex.re_le_norm _).trans c4
    rw [Complex.add_re, ← Complex.ofReal_neg, Complex.ofReal_re]
    nlinarith [sq_nonneg u]

/-- The expansion of the characteristic function of a normalized sum, with an explicit error, in the
range `|t| ≤ δ √n`. -/
theorem norm_charFun_pow_sub_le (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ}
    (hJ : MemLp id (J + 2 : ℕ) μ) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ∃ C, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → ∀ t : ℝ, |t| ≤ δ * √n →
      ‖charFun μ ((√n)⁻¹ * t) ^ n - Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J (√n)⁻¹ t‖ ≤
        (√n)⁻¹ ^ J * (η * (|t| ^ (J + 2) * Real.exp (-(t ^ 2 / 8))) +
          C * (√n)⁻¹ * (|t| * (1 + |t|) ^ ((J + 2) * (J + 1)) * Real.exp (-(t ^ 2 / 3)))) := by
  obtain ⟨δ, hδ, hδ1, hb⟩ := exists_near_zero h0 h1 hJ hη
  obtain ⟨C, hC, hE⟩ := norm_exp_sub_edgeworthSum_le μ J
  refine ⟨δ, hδ, hδ1, C, hC, fun n hn t ht => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set s := (√n)⁻¹
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  have hs : 0 < s := inv_pos.2 hsn
  have hs2 : n * s ^ 2 = 1 := by
    simp only [s]; rw [inv_pow, Real.sq_sqrt hn0.le, mul_inv_cancel₀ hn0.ne']
  have hs1 : |s| ≤ 1 := by
    rw [abs_of_pos hs]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by linarith))
  set u := s * t
  have hu : |u| ≤ δ := by
    rw [abs_mul, abs_of_pos hs]
    calc s * |t| ≤ s * (δ * √n) := by gcongr
      _ = δ := by simp only [s]; field_simp
  have hu2 : n * u ^ 2 = t ^ 2 := by simp only [u]; rw [mul_pow, ← mul_assoc, hs2, one_mul]
  obtain ⟨b1, b2, b3, b4⟩ := hb u hu
  set f := charFun μ u
  set h := Complex.exp (cumulantPoly μ (J + 2) u)
  -- the first step: replace the characteristic function by the exponential
  have k1 : ‖f ^ n - h ^ n‖ ≤ s ^ J * (η * (|t| ^ (J + 2) * Real.exp (-(t ^ 2 / 8)))) := by
    have h3 := norm_prod_sub_prod_le (range n) (a := fun _ => f) (b := fun _ => h)
      (c := fun _ => Real.exp (-(u ^ 2 / 4))) (fun _ _ => Real.exp_pos _) (fun _ _ => b2) fun _ _ => b3
    simp only [prod_const, card_range, sum_const, nsmul_eq_mul] at h3
    refine h3.trans ?_
    have h4 : Real.exp (-(u ^ 2 / 4)) ^ n / Real.exp (-(u ^ 2 / 4)) ≤ Real.exp (-(t ^ 2 / 8)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_sub]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_nonneg (sub_nonneg.2 hn2) (sq_nonneg u)]
    calc _ ≤ n * (η * |u| ^ (J + 2) * Real.exp (-(t ^ 2 / 8))) := by gcongr
      _ = (n * s ^ 2) * (s ^ J * (η * (|t| ^ (J + 2) * Real.exp (-(t ^ 2 / 8))))) := by
        simp only [u]; rw [abs_mul, abs_of_pos hs]; ring
      _ = _ := by rw [hs2, one_mul]
  -- the second step: expand the exponential
  set S := ∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) *
    (t * Complex.I) ^ (v + 3) * s ^ (v + 1)
  have hs2' : (n : ℂ) * (s : ℂ) ^ 2 = 1 := by exact_mod_cast congrArg Complex.ofReal hs2
  have hS : (n : ℂ) * ∑ v ∈ range J, ((cumulant μ (v + 3) / (v + 3)! : ℝ) : ℂ) *
      (u * Complex.I) ^ (v + 3) = S := by
    rw [mul_sum]
    refine sum_congr rfl fun v _ => ?_
    simp only [u]; push_cast
    linear_combination ((cumulant μ (v + 3) / (v + 3)! : ℂ)) *
      (t * Complex.I) ^ (v + 3) * s ^ (v + 1) * hs2'
  have hSn : ‖S‖ ≤ t ^ 2 / 6 := by
    rw [← hS, norm_mul, Complex.norm_natCast, ← hu2]
    calc _ ≤ n * (u ^ 2 / 6) := by gcongr
      _ = _ := by ring
  have hh : h ^ n = Real.exp (-(t ^ 2 / 2)) * Complex.exp S := by
    simp only [h]
    rw [← Complex.exp_natCast_mul, cumulantPoly_eq h0 h1, mul_add, hS, Complex.exp_add, ← hu2]
    congr 1
    push_cast; congr 1; ring
  have k2 : ‖h ^ n - Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J s t‖ ≤
      s ^ J * (C * s * (|t| * (1 + |t|) ^ ((J + 2) * (J + 1)) * Real.exp (-(t ^ 2 / 3)))) := by
    rw [hh, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h5 := hE s t hs1
    rw [abs_of_pos hs] at h5
    have h6 : Real.exp (-(t ^ 2 / 3)) = Real.exp (-(t ^ 2 / 2)) * Real.exp (t ^ 2 / 6) := by
      rw [← Real.exp_add]; ring_nf
    rw [h6]
    calc _ ≤ Real.exp (-(t ^ 2 / 2)) * (C * s ^ (J + 1) *
          (|t| * (1 + |t|) ^ ((J + 2) * (J + 1))) * Real.exp (t ^ 2 / 6)) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) (Real.exp_pos _).le
          gcongr
      _ = _ := by ring
  calc _ = ‖(f ^ n - h ^ n) + (h ^ n - Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J s t)‖ := by
        congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add k1 k2).trans_eq (by ring))

end Near

end NormalApproximation
