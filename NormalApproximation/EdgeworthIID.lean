/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.EdgeworthLocal

/-!
# Edgeworth expansion for random variables, and the first terms

`edgeworth_iid` states the expansion for sums of independent and identically distributed random
variables with any mean and variance. `edgeworth_one` writes out the expansion of the first order,
which holds for every nonlattice law with a finite third moment (Esseen).
-/

open MeasureTheory ProbabilityTheory Finset Filter InfinitelyDivisible
open scoped Topology Nat

namespace NormalApproximation

/-! ### The first terms -/

theorem toHermite_eq {p : Polynomial ℝ} {N : ℕ} (h : p.natDegree < N) :
    toHermite p = ∑ m ∈ range N, Polynomial.C (p.coeff m) * hermiteReal m := by
  refine sum_subset (range_subset_range.2 h) fun m _ hm => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hm; omega), map_zero, zero_mul]

theorem toHermite_add (p q : Polynomial ℝ) : toHermite (p + q) = toHermite p + toHermite q := by
  set N := max p.natDegree q.natDegree + 1
  rw [toHermite_eq (N := N) ((Polynomial.natDegree_add_le p q).trans_lt (Nat.lt_succ_self _)),
    toHermite_eq (p := p) (N := N) (by omega), toHermite_eq (p := q) (N := N) (by omega),
    ← sum_add_distrib]
  exact sum_congr rfl fun m _ => by rw [Polynomial.coeff_add, map_add, add_mul]

theorem toHermite_C_mul_X_pow (a : ℝ) (n : ℕ) :
    toHermite (Polynomial.C a * Polynomial.X ^ n) = Polynomial.C a * hermiteReal n := by
  rw [toHermite_eq (N := n + 1) ((Polynomial.natDegree_C_mul_X_pow_le a n).trans_lt n.lt_succ_self),
    sum_eq_single n]
  · simp
  · intro m _ hm; simp [Polynomial.coeff_X_pow, hm]
  · intro h; simp at h

@[simp]
theorem toHermite_one : toHermite 1 = 1 := by
  simpa using toHermite_C_mul_X_pow 1 0

theorem eval_hermiteReal_two (x : ℝ) : (hermiteReal 2).eval x = x ^ 2 - 1 := by
  simp [hermiteReal_succ]; ring

theorem eval_hermiteReal_three (x : ℝ) : (hermiteReal 3).eval x = x ^ 3 - 3 * x := by
  simp [hermiteReal_succ]; ring

/-- The Edgeworth density of the first order. -/
theorem edgeworthDensity_one (μ : Measure ℝ) (s x : ℝ) :
    edgeworthDensity μ 1 s x =
      (1 + s * (cumulant μ 3 / 6 * (x ^ 3 - 3 * x))) * gaussianPDFReal 0 1 x := by
  rw [edgeworthDensity_eq_sum, sum_range_succ, sum_range_one, edgeworthPoly_zero, edgeworthPoly_one,
    toHermite_one, toHermite_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    eval_hermiteReal_three]
  simp; ring

theorem gaussianReal_real_Iic (x : ℝ) :
    (gaussianReal 0 1).real (Set.Iic x) = ∫ y in Set.Iic x, gaussianPDFReal 0 1 y := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (integral_nonneg fun z => gaussianPDFReal_nonneg 0 1 z)]

/-- The distribution function of the Edgeworth expansion of the first order. -/
theorem integral_Iic_edgeworthDensity_one (μ : Measure ℝ) (s x : ℝ) :
    ∫ y in Set.Iic x, edgeworthDensity μ 1 s y = (gaussianReal 0 1).real (Set.Iic x) -
      s * (cumulant μ 3 / 6 * ((x ^ 2 - 1) * gaussianPDFReal 0 1 x)) := by
  have h : ∀ y, edgeworthDensity μ 1 s y = gaussianPDFReal 0 1 y +
      s * (cumulant μ 3 / 6) * ((hermiteReal (2 + 1)).eval y * gaussianPDFReal 0 1 y) := fun y => by
    rw [edgeworthDensity_one, eval_hermiteReal_three]; ring
  simp only [h]
  rw [integral_add (integrable_gaussianPDFReal 0 1).integrableOn
    ((integrable_eval_mul_gaussian _).const_mul _).integrableOn, integral_const_mul,
    integral_Iic_hermite_succ, eval_hermiteReal_two, gaussianReal_real_Iic]
  ring

/-- **Edgeworth expansion of the first order** (Esseen), for every nonlattice law with a finite
third moment. -/
theorem edgeworth_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) (h3 : MemLp id 3 μ) (hl : ∀ u : ℝ, u ≠ 0 → ‖charFun μ u‖ < 1) :
    TendstoUniformly (fun (n : ℕ) x => √n * ((affineLaw (convPow μ n) (√n)⁻¹ 0).real (Set.Iic x) -
      (gaussianReal 0 1).real (Set.Iic x) +
        (√n)⁻¹ * ((∫ x, x ^ 3 ∂μ) / 6 * ((x ^ 2 - 1) * gaussianPDFReal 0 1 x)))) 0 atTop := by
  have h := edgeworth h0 h1 (J := 1) (by exact_mod_cast h3) (edgeworthCondition_one hl)
  convert! h using 1
  funext n x
  rw [integral_Iic_edgeworthDensity_one, cumulant_three h0, pow_one]
  ring

/-! ### Random variables -/

section RandomVariables

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]

/-- The law of the standardized random variable `(X - E X) / √(Var X)`. -/
noncomputable def standardizedLaw (X : Ω → ℝ) (ρ : Measure Ω) : Measure ℝ :=
  ρ.map fun ω => (X ω - ρ[X]) / √Var[X; ρ]

variable {X : Ω → ℝ}

omit [IsProbabilityMeasure ρ] in
theorem aemeasurable_standardize (hX : AEMeasurable X ρ) :
    AEMeasurable (fun ω => (X ω - ρ[X]) / √Var[X; ρ]) ρ := (hX.sub_const _).div_const _

theorem isProbabilityMeasure_standardizedLaw (hX : AEMeasurable X ρ) :
    IsProbabilityMeasure (standardizedLaw X ρ) :=
  (Measure.isProbabilityMeasure_map_iff (aemeasurable_standardize hX)).2 inferInstance

theorem integral_standardizedLaw (hX : Integrable X ρ) : ∫ x, x ∂(standardizedLaw X ρ) = 0 := by
  rw [standardizedLaw, integral_map (aemeasurable_standardize hX.1.aemeasurable) (by fun_prop),
    integral_div, integral_sub hX (integrable_const _)]
  simp

omit [IsProbabilityMeasure ρ] in
theorem integral_sq_standardizedLaw (hX : AEMeasurable X ρ) (hv : 0 < Var[X; ρ]) :
    ∫ x, x ^ 2 ∂(standardizedLaw X ρ) = 1 := by
  rw [standardizedLaw, integral_map (aemeasurable_standardize hX) (by fun_prop)]
  simp only [div_pow, Real.sq_sqrt hv.le]
  rw [integral_div, ← variance_eq_integral hX, div_self hv.ne']

theorem memLp_standardizedLaw {p : ENNReal} (hX : MemLp X p ρ) :
    MemLp id p (standardizedLaw X ρ) := by
  have hm := MemLp.aestronglyMeasurable hX
  rw [standardizedLaw, memLp_map_measure_iff aestronglyMeasurable_id
    (aemeasurable_standardize hm.aemeasurable)]
  have h := (hX.sub (memLp_const (ρ[X]))).mul_const (√Var[X; ρ])⁻¹
  exact h.ae_eq (ae_of_all _ fun ω => by simp [div_eq_mul_inv])

theorem norm_charFun_standardizedLaw (hX : AEMeasurable X ρ) (t : ℝ) :
    ‖charFun (standardizedLaw X ρ) t‖ = ‖charFun (ρ.map X) ((√Var[X; ρ])⁻¹ * t)‖ := by
  have h : standardizedLaw X ρ =
      affineLaw (ρ.map X) (√Var[X; ρ])⁻¹ (-((√Var[X; ρ])⁻¹ * ρ[X])) := by
    rw [affineLaw, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX, standardizedLaw]
    congr 1; funext ω; simp [div_eq_mul_inv]; ring
  have := (Measure.isProbabilityMeasure_map_iff hX).2 (inferInstanceAs (IsProbabilityMeasure ρ))
  rw [h, norm_charFun_affineLaw, smul_eq_mul]

/-- Cramér's condition does not change under standardization. -/
theorem CramerCondition.standardizedLaw (hX : AEMeasurable X ρ) (hv : 0 < Var[X; ρ])
    (h : CramerCondition (ρ.map X)) : CramerCondition (standardizedLaw X ρ) := by
  obtain ⟨κ, h1, h2⟩ := h
  have hs : (√Var[X; ρ])⁻¹ ≠ 0 := (inv_pos.2 (Real.sqrt_pos.2 hv)).ne'
  refine ⟨κ, h1, ?_⟩
  have h3 := (Homeomorph.mulLeft₀ _ hs).isClosedEmbedding.tendsto_cocompact.eventually h2
  filter_upwards [h3] with t ht
  rw [norm_charFun_standardizedLaw hX]
  exact ht

/-- The law of a sum of independent and identically distributed random variables. -/
theorem map_sum_range {Z : ℕ → Ω → ℝ} (hZ : iIndepFun Z ρ) (hZm : ∀ i, AEMeasurable (Z i) ρ)
    (hid : ∀ i, ρ.map (Z i) = ρ.map (Z 0)) (n : ℕ) :
    ρ.map (fun ω => ∑ i ∈ range n, Z i ω) = convPow (ρ.map (Z 0)) n := by
  have : IsProbabilityMeasure (ρ.map (Z 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hZm 0)).2 inferInstance
  have hSm : AEMeasurable (fun ω => ∑ i ∈ range n, Z i ω) ρ :=
    Finset.aemeasurable_fun_sum _ fun i _ => hZm i
  have : IsProbabilityMeasure (ρ.map fun ω => ∑ i ∈ range n, Z i ω) :=
    (Measure.isProbabilityMeasure_map_iff hSm).2 inferInstance
  have hZn : iIndepFun (fun i : Fin n => Z i) ρ := hZ.precomp Fin.val_injective
  have e2 : (fun ω => ∑ i ∈ range n, Z i ω) = fun ω => ∑ i : Fin n, Z i ω := by
    funext ω; exact Finset.sum_range fun i => Z i ω
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_convPow, e2, iIndepFun.charFun_map_fun_sum_eq_prod (X := fun i : Fin n => Z i)
    (fun i => hZm i) hZn]
  simp [hid]

/-- The law of the normalized sum of independent copies of a random variable. -/
theorem map_normalizedSum {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y ρ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) ρ ρ) (n : ℕ) :
    ρ.map (fun ω => (∑ i ∈ range n, (Y i ω - ρ[Y 0])) / (√Var[Y 0; ρ] * √n)) =
      affineLaw (convPow (standardizedLaw (Y 0) ρ) n) (√n)⁻¹ 0 := by
  have key : ∀ a σ : ℝ, ρ.map (fun ω => (∑ i ∈ range n, (Y i ω - a)) / (σ * √n)) =
      affineLaw (convPow (ρ.map fun ω => (Y 0 ω - a) / σ) n) (√n)⁻¹ 0 := fun a σ => by
    have hZm : ∀ i, AEMeasurable (fun ω => (Y i ω - a) / σ) ρ := fun i =>
      ((hid i).aemeasurable_fst.sub_const _).div_const _
    rw [← map_sum_range (Z := fun i ω => (Y i ω - a) / σ) (iIndepFun_standardize hY (fun _ => a) σ) hZm
      (fun i => ((hid i).comp (u := fun y : ℝ => (y - a) / σ) (by fun_prop)).map_eq) n, affineLaw,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (Finset.aemeasurable_fun_sum _ fun i _ => hZm i)]
    congr 1
    funext ω
    simp only [Function.comp_apply, ← sum_div, smul_eq_mul, add_zero]
    rw [← div_div, div_eq_inv_mul _ (√(n : ℝ))]
  exact key _ _

/-- **Edgeworth expansion** for sums of independent and identically distributed random variables:
with a finite moment of order `J + 2`, the error of the expansion of order `J` is `o (n ^ (-J / 2))`
uniformly. -/
theorem edgeworth_iid {Y : ℕ → Ω → ℝ} (hY : iIndepFun Y ρ)
    (hid : ∀ i, IdentDistrib (Y i) (Y 0) ρ ρ) {J : ℕ} (hJ : MemLp (Y 0) (J + 2 : ℕ) ρ)
    (hv : 0 < Var[Y 0; ρ]) (hc : EdgeworthCondition (standardizedLaw (Y 0) ρ) J) :
    TendstoUniformly (fun (n : ℕ) x => √n ^ J *
      (ρ.real {ω | (∑ i ∈ range n, (Y i ω - ρ[Y 0])) / (√Var[Y 0; ρ] * √n) ≤ x} -
        ∫ y in Set.Iic x, edgeworthDensity (standardizedLaw (Y 0) ρ) J (√n)⁻¹ y)) 0 atTop := by
  have hm : ∀ i, AEMeasurable (Y i) ρ := fun i => (hid i).aemeasurable_fst
  have := isProbabilityMeasure_standardizedLaw (hm 0)
  have hi : Integrable (Y 0) ρ := hJ.integrable (by exact_mod_cast (by omega : 1 ≤ J + 2))
  have h := edgeworth (integral_standardizedLaw hi) (integral_sq_standardizedLaw (hm 0) hv)
    (memLp_standardizedLaw hJ) hc
  convert! h using 1
  funext n x
  rw [← map_normalizedSum hY hid n, map_measureReal_apply_of_aemeasurable
    ((Finset.aemeasurable_fun_sum _ fun i _ => (hm i).sub_const _).div_const _) measurableSet_Iic]
  rfl

end RandomVariables

end NormalApproximation
