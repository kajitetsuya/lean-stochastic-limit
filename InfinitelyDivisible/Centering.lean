/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Exponent

/-!
# Truncated moments under a change of center

For a probability measure `ρ` on a finite-dimensional inner product space, `clippedMean ρ` is the mean of
the truncation and `centralMass ρ = ∫ min(1, ‖x‖²) dρ + ‖clippedMean ρ‖`, which is small if and only if
`ρ` is concentrated near the origin and well centered. This file compares truncated moments of `ρ` with
those of its translates, and constructs good centers

* from the truncated mean (`centralMass_le_of_clippedMean`), and
* from the symmetrized law, without any prior information on the location
  (`exists_center_centralMass_le`).
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mean of the truncation. -/
noncomputable def clippedMean (ρ : Measure E) : E := ∫ x, radialClip x ∂ρ

/-- The truncated second moment plus the norm of the truncated mean. -/
noncomputable def centralMass (ρ : Measure E) : ℝ := ∫ x, levyWeight x ∂ρ + ‖clippedMean ρ‖

/-- The error of `radialClip (x + c) ≈ radialClip x + c`. -/
noncomputable def clipShiftError (c x : E) : E := radialClip (x + c) - radialClip x - c

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
@[fun_prop]
theorem continuous_clipShiftError (c : E) : Continuous (clipShiftError c) := by
  unfold clipShiftError; fun_prop

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem norm_clipShiftError_le (c x : E) : ‖clipShiftError c x‖ ≤ 3 * ‖c‖ := by
  have := norm_radialClip_sub_le (x + c) x
  rw [add_sub_cancel_left] at this
  refine (norm_sub_le _ _).trans ?_
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem norm_clipShiftError_le_mul {c : E} (hc : ‖c‖ ≤ 1 / 2) (x : E) :
    ‖clipShiftError c x‖ ≤ 12 * ‖c‖ * levyWeight x := by
  rcases le_total ‖x‖ (1 / 2) with hx | hx
  · have h1 : ‖x + c‖ ≤ 1 := (norm_add_le _ _).trans (by linarith)
    have : clipShiftError c x = 0 := by
      rw [clipShiftError, radialClip_of_norm_le h1, radialClip_of_norm_le (by linarith)]; abel
    rw [this, norm_zero]
    exact mul_nonneg (by positivity) (levyWeight_nonneg x)
  · have h1 : 1 / 4 ≤ levyWeight x := le_min (by norm_num) (by nlinarith)
    have := norm_clipShiftError_le c x
    nlinarith [norm_nonneg c]

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem levyWeight_add_le (x y : E) : levyWeight (x + y) ≤ 2 * levyWeight x + 2 * levyWeight y := by
  have hx := levyWeight_nonneg x
  have hy := levyWeight_nonneg y
  have h1 := levyWeight_le_one (x + y)
  rcases le_total 1 ‖x‖ with h | h
  · have := levyWeight_of_one_le h; linarith
  rcases le_total 1 ‖y‖ with h' | h'
  · have := levyWeight_of_one_le h'; linarith
  rw [levyWeight_of_norm_le h, levyWeight_of_norm_le h']
  refine (levyWeight_le_sq _).trans ?_
  have h2 := norm_add_le x y
  have h3 := norm_nonneg (x + y)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem levyWeight_neg (x : E) : levyWeight (-x) = levyWeight x := by simp [levyWeight]

variable (ρ : Measure E) [IsProbabilityMeasure ρ]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integrable_levyWeight : Integrable levyWeight ρ := levyIntegrable_of_isFiniteMeasure ρ

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem integral_levyWeight_nonneg (ρ : Measure E) : 0 ≤ ∫ x, levyWeight x ∂ρ :=
  integral_nonneg levyWeight_nonneg

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem centralMass_nonneg (ρ : Measure E) : 0 ≤ centralMass ρ :=
  add_nonneg (integral_levyWeight_nonneg ρ) (norm_nonneg _)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integrable_of_continuous_bounded {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] {f : E → F} (hf : Continuous f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
    Integrable f ρ := by
  borelize F
  exact Integrable.of_bound hf.aestronglyMeasurable c (ae_of_all _ hc)

theorem integrable_radialClip' : Integrable (radialClip : E → E) ρ :=
  integrable_of_continuous_bounded ρ continuous_radialClip norm_radialClip_le_one

theorem inner_clippedMean (t : E) : ⟪clippedMean ρ, t⟫ = ∫ x, ⟪radialClip x, t⟫ ∂ρ := by
  rw [clippedMean, real_inner_comm, ← integral_inner (integrable_radialClip' ρ)]
  exact integral_congr_ae (ae_of_all _ fun x => real_inner_comm _ _)

theorem memLp_inner_radialClip (t : E) : MemLp (fun x : E => ⟪radialClip x, t⟫) 2 ρ :=
  MemLp.of_bound (by fun_prop) ‖t‖ (ae_of_all _ fun x => abs_inner_radialClip_le t x)

theorem norm_clippedMean_sq_le : ‖clippedMean ρ‖ ^ 2 ≤ ∫ x, levyWeight x ∂ρ := by
  have h1 : MemLp (fun x : E => ‖radialClip x‖) 2 ρ :=
    MemLp.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by simpa using norm_radialClip_le_one x)
  have h2 := variance_nonneg (fun x : E => ‖radialClip x‖) ρ
  rw [variance_eq_sub h1] at h2
  simp only [Pi.pow_apply, norm_radialClip_sq] at h2
  have h3 : ‖clippedMean ρ‖ ≤ ∫ x, ‖radialClip x‖ ∂ρ := norm_integral_le_integral_norm _
  have h4 : ‖clippedMean ρ‖ ^ 2 ≤ (∫ x, ‖radialClip x‖ ∂ρ) ^ 2 := by gcongr
  linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem norm_clippedMean_le_one : ‖clippedMean ρ‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (μ := ρ) (ae_of_all _ (norm_radialClip_le_one (E := E)))
  simpa [clippedMean] using this

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integral_levyWeight_le_one : ∫ x, levyWeight x ∂ρ ≤ 1 := by
  have := integral_mono (integrable_levyWeight ρ) (integrable_const (1 : ℝ)) levyWeight_le_one
  simpa using this

theorem integral_levyWeight_eq_sum : ∫ x, levyWeight x ∂ρ =
    ∑ i, ∫ x, ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫ ^ 2 ∂ρ := by
  have h1 : ∀ x : E, levyWeight x = ∑ i, ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫ ^ 2 := fun x => by
    rw [← norm_radialClip_sq, ← (stdOrthonormalBasis ℝ E).sum_sq_inner_left (radialClip x)]
  simp_rw [h1]
  exact integral_finsetSum _ fun i _ => (memLp_inner_radialClip ρ _).integrable_sq

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem measurable_add_const' (c : E) : Measurable fun x : E => x + c := measurable_id.add_const c

instance isProbabilityMeasure_shift (c : E) : IsProbabilityMeasure (ρ.map (· + c)) := inferInstance

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integral_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : Measure E) (c : E)
    {f : E → F} (hf : Continuous f) [SecondCountableTopology F] :
    ∫ x, f x ∂(ρ.map (· + c)) = ∫ x, f (x + c) ∂ρ := by
  borelize F
  exact integral_map (measurable_add_const' c).aemeasurable hf.aestronglyMeasurable

omit [FiniteDimensional ℝ E] in
theorem integral_norm_clipShiftError_le {c : E} (hc : ‖c‖ ≤ 1 / 2) :
    ∫ x, ‖clipShiftError c x‖ ∂ρ ≤ 12 * ‖c‖ * ∫ x, levyWeight x ∂ρ := by
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
    ((integrable_levyWeight ρ).const_mul _) (ae_of_all _ (norm_clipShiftError_le_mul hc))

/-- The truncated mean of a translate. -/
theorem norm_clippedMean_shift_sub_le {c : E} (hc : ‖c‖ ≤ 1 / 2) :
    ‖clippedMean (ρ.map (· + c)) - c - clippedMean ρ‖ ≤ 12 * ‖c‖ * ∫ x, levyWeight x ∂ρ := by
  have h1 : clippedMean (ρ.map (· + c)) - c - clippedMean ρ = ∫ x, clipShiftError c x ∂ρ := by
    have i1 : Integrable (fun x : E => radialClip (x + c)) ρ :=
      integrable_of_continuous_bounded ρ (by fun_prop) fun x => norm_radialClip_le_one (x + c)
    have h2 : ∫ x, clipShiftError c x ∂ρ = ∫ x, radialClip (x + c) ∂ρ - ∫ x, radialClip x ∂ρ - c := by
      unfold clipShiftError
      rw [integral_sub (integrable_fun_sub i1 (integrable_radialClip' ρ)) (integrable_const c),
        integral_sub i1 (integrable_radialClip' ρ)]
      simp
    rw [h2, clippedMean, clippedMean, integral_shift ρ c continuous_radialClip]
    abel
  rw [h1]
  exact (norm_integral_le_integral_norm _).trans (integral_norm_clipShiftError_le ρ hc)

/-- The truncated variance of a translate, compared with the truncated second moment. -/
theorem abs_variance_shift_sub_le {c : E} (hc : ‖c‖ ≤ 1 / 2) (t : E) :
    |Var[fun x => ⟪radialClip x, t⟫; ρ.map (· + c)] - ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂ρ| ≤
      ‖t‖ ^ 2 * (186 * (‖c‖ * ∫ x, levyWeight x ∂ρ) + 2 * ‖clippedMean ρ‖ ^ 2) := by
  set q := ∫ x, levyWeight x ∂ρ
  have hq0 : 0 ≤ q := integral_levyWeight_nonneg ρ
  have hq1 : q ≤ 1 := integral_levyWeight_le_one ρ
  set U : E → ℝ := fun x => ⟪radialClip x, t⟫
  set R : E → ℝ := fun x => ⟪clipShiftError c x, t⟫
  have hRc : Continuous R := by fun_prop
  have hUc : Continuous U := by fun_prop
  have hU1 : ∀ x, |U x| ≤ ‖t‖ := abs_inner_radialClip_le t
  have hRr : ∀ x, |R x| ≤ ‖t‖ * ‖clipShiftError c x‖ := fun x =>
    (abs_real_inner_le_norm _ _).trans (by rw [mul_comm])
  have hR1 : ∀ x, |R x| ≤ ‖t‖ * (3 * ‖c‖) := fun x =>
    (hRr x).trans (by gcongr; exact norm_clipShiftError_le c x)
  have hRL : MemLp R 2 ρ := MemLp.of_bound hRc.aestronglyMeasurable _ (ae_of_all _ hR1)
  have hUL : MemLp U 2 ρ := memLp_inner_radialClip ρ t
  have iU2 : Integrable (fun x => U x ^ 2) ρ := hUL.integrable_sq
  have iR2 : Integrable (fun x => R x ^ 2) ρ := hRL.integrable_sq
  have iUR : Integrable (fun x => U x * R x) ρ := hUL.integrable_mul hRL
  have iU : Integrable U ρ := hUL.integrable (by norm_num)
  have iR : Integrable R ρ := hRL.integrable (by norm_num)
  have ir : Integrable (fun x => ‖clipShiftError c x‖) ρ :=
    integrable_of_continuous_bounded ρ (by fun_prop) fun x => by
      simpa using norm_clipShiftError_le c x
  have her : ∫ x, ‖clipShiftError c x‖ ∂ρ ≤ 12 * ‖c‖ * q := integral_norm_clipShiftError_le ρ hc
  have hvar : Var[fun x => ⟪radialClip x, t⟫; ρ.map (· + c)] =
      ∫ x, U x ^ 2 ∂ρ + 2 * ∫ x, U x * R x ∂ρ + ∫ x, R x ^ 2 ∂ρ -
        (∫ x, U x ∂ρ + ∫ x, R x ∂ρ) ^ 2 := by
    rw [variance_map (by fun_prop) (measurable_add_const' c).aemeasurable]
    have h1 : (fun x : E => ⟪radialClip x, t⟫) ∘ (· + c) = fun x => (U + R) x + ⟪c, t⟫ := by
      funext x
      simp only [Function.comp_apply, Pi.add_apply, U, R, clipShiftError, inner_sub_left]
      ring
    rw [h1, variance_add_const (hUL.add hRL).aestronglyMeasurable, variance_eq_sub (hUL.add hRL)]
    have h2 : ∫ x, ((U + R) ^ 2) x ∂ρ =
        ∫ x, U x ^ 2 ∂ρ + 2 * ∫ x, U x * R x ∂ρ + ∫ x, R x ^ 2 ∂ρ := by
      rw [← integral_const_mul, ← integral_add iU2 (iUR.const_mul 2),
        ← integral_add (iU2.fun_add (iUR.const_mul 2)) iR2]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [Pi.pow_apply, Pi.add_apply]; ring)
    have h3 : ∫ x, (U + R) x ∂ρ = ∫ x, U x ∂ρ + ∫ x, R x ∂ρ := integral_add iU iR
    rw [h2, h3]
  have ht := norm_nonneg t
  have hc0 := norm_nonneg c
  have hcq : 0 ≤ ‖c‖ * q := mul_nonneg hc0 hq0
  have b1 : |∫ x, U x * R x ∂ρ| ≤ ‖t‖ ^ 2 * (12 * ‖c‖ * q) := by
    have : ∀ x, ‖U x * R x‖ ≤ ‖t‖ ^ 2 * ‖clipShiftError c x‖ := fun x => by
      rw [norm_mul, pow_two, mul_assoc]
      exact mul_le_mul (hU1 x) (hRr x) (abs_nonneg _) ht
    refine (norm_integral_le_of_norm_le (ir.const_mul (‖t‖ ^ 2)) (ae_of_all _ this)).trans ?_
    rw [integral_const_mul]; gcongr
  have b2 : ∫ x, R x ^ 2 ∂ρ ≤ ‖t‖ ^ 2 * (18 * ‖c‖ * q) := by
    have : ∀ x, R x ^ 2 ≤ ‖t‖ ^ 2 * (3 * ‖c‖) * ‖clipShiftError c x‖ := fun x => by
      rw [← sq_abs, pow_two]
      calc |R x| * |R x| ≤ (‖t‖ * (3 * ‖c‖)) * (‖t‖ * ‖clipShiftError c x‖) :=
            mul_le_mul (hR1 x) (hRr x) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    refine (integral_mono iR2 (ir.const_mul _) this).trans ?_
    rw [integral_const_mul]
    calc ‖t‖ ^ 2 * (3 * ‖c‖) * ∫ x, ‖clipShiftError c x‖ ∂ρ
        ≤ ‖t‖ ^ 2 * (3 * (1 / 2)) * (12 * ‖c‖ * q) := by gcongr
      _ = _ := by ring
  have b3 : 0 ≤ ∫ x, R x ^ 2 ∂ρ := integral_nonneg fun x => sq_nonneg _
  have b4 : |∫ x, U x ∂ρ| ≤ ‖t‖ * ‖clippedMean ρ‖ := by
    rw [show ∫ x, U x ∂ρ = ⟪clippedMean ρ, t⟫ from (inner_clippedMean ρ t).symm, mul_comm]
    exact abs_real_inner_le_norm _ _
  have b5 : |∫ x, R x ∂ρ| ≤ ‖t‖ * (12 * ‖c‖ * q) := by
    refine (norm_integral_le_of_norm_le (f := R) (ir.const_mul ‖t‖)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hRr x)).trans ?_
    rw [integral_const_mul]; gcongr
  have b6 : (∫ x, U x ∂ρ + ∫ x, R x ∂ρ) ^ 2 ≤
      ‖t‖ ^ 2 * (2 * ‖clippedMean ρ‖ ^ 2 + 144 * (‖c‖ * q)) := by
    have h1 : (∫ x, U x ∂ρ) ^ 2 ≤ (‖t‖ * ‖clippedMean ρ‖) ^ 2 := by
      rw [← sq_abs]; gcongr
    have h2 : (∫ x, R x ∂ρ) ^ 2 ≤ (‖t‖ * (12 * ‖c‖ * q)) ^ 2 := by
      rw [← sq_abs]; gcongr
    have h3 : (12 * ‖c‖ * q) ^ 2 ≤ 72 * (‖c‖ * q) := by
      have : ‖c‖ * q ≤ 1 / 2 := by nlinarith
      nlinarith
    have h4 : (‖t‖ * (12 * ‖c‖ * q)) ^ 2 ≤ ‖t‖ ^ 2 * (72 * (‖c‖ * q)) := by
      rw [mul_pow]; gcongr
    nlinarith [sq_nonneg (∫ x, U x ∂ρ - ∫ x, R x ∂ρ)]
  have b7 := sq_nonneg (∫ x, U x ∂ρ + ∫ x, R x ∂ρ)
  rw [hvar]
  change |_ - ∫ x, U x ^ 2 ∂ρ| ≤ _
  have b8 := abs_le.1 b1
  have b9 : 0 ≤ ‖t‖ ^ 2 * (‖c‖ * q) := by positivity
  have b10 : 0 ≤ ‖t‖ ^ 2 * ‖clippedMean ρ‖ ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- Centering at the truncated mean. If the truncated mean is small, then the centered law has small
central mass, bounded by the truncated variances. -/
theorem centralMass_le_of_clippedMean (μ : Measure E) [IsProbabilityMeasure μ]
    (hc : 660 * (Module.finrank ℝ E + 1) * ‖clippedMean μ‖ ≤ 1) :
    centralMass (μ.map (· + -clippedMean μ)) ≤
      14 * ∑ i, Var[fun x => ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫; μ] := by
  set c := clippedMean μ with hcdef
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hc0 := norm_nonneg c
  have hc12 : ‖c‖ ≤ 1 / 2 := by nlinarith [mul_nonneg hd hc0]
  set ρ := μ.map (· + -c) with hρdef
  have hμ : ρ.map (· + c) = μ := by
    rw [hρdef, Measure.map_map (measurable_add_const' c) (measurable_add_const' (-c))]
    have : ((· + c) ∘ (· + -c) : E → E) = id := by funext x; simp
    rw [this, Measure.map_id]
  set q := ∫ x, levyWeight x ∂ρ with hq
  have hq0 : 0 ≤ q := integral_levyWeight_nonneg ρ
  have hq1 : q ≤ 1 := integral_levyWeight_le_one ρ
  have hm : ‖clippedMean ρ‖ ≤ 12 * ‖c‖ * q := by
    have := norm_clippedMean_shift_sub_le ρ hc12
    rw [hμ, ← hcdef, sub_self, zero_sub, norm_neg] at this
    exact this
  have hcq : ‖c‖ * q ≤ 1 / 2 := by nlinarith
  have hm2 : ‖clippedMean ρ‖ ^ 2 ≤ 72 * (‖c‖ * q) := by
    have : ‖clippedMean ρ‖ ^ 2 ≤ (12 * ‖c‖ * q) ^ 2 := by gcongr
    nlinarith [mul_nonneg hc0 hq0]
  have hvi : ∀ i, ∫ x, ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫ ^ 2 ∂ρ ≤
      Var[fun x => ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫; μ] + 330 * (‖c‖ * q) := by
    intro i
    have := abs_variance_shift_sub_le ρ hc12 (stdOrthonormalBasis ℝ E i)
    rw [hμ, (stdOrthonormalBasis ℝ E).norm_eq_one, one_pow, one_mul] at this
    linarith [(abs_le.1 this).1]
  have hsum : q ≤ ∑ i, Var[fun x => ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫; μ] +
      d * (330 * (‖c‖ * q)) := by
    rw [hq, integral_levyWeight_eq_sum]
    refine (Finset.sum_le_sum fun i _ => hvi i).trans (le_of_eq ?_)
    rw [← integral_levyWeight_eq_sum, ← hq, Finset.sum_add_distrib]; simp [d]
  set V := ∑ i, Var[fun x => ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫; μ]
  have h1 : d * (330 * (‖c‖ * q)) ≤ q / 2 := by
    have : 660 * (d * ‖c‖) ≤ 1 := by nlinarith
    nlinarith
  have h2 : q ≤ 2 * V := by linarith
  have h3 : 12 * ‖c‖ * q ≤ 6 * q := by nlinarith
  change q + ‖clippedMean ρ‖ ≤ 14 * V
  linarith

theorem sum_variance_le (μ : Measure E) [IsProbabilityMeasure μ] :
    ∑ i, Var[fun x => ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫; μ] ≤ ∫ x, levyWeight x ∂μ := by
  rw [integral_levyWeight_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [variance_eq_sub (memLp_inner_radialClip μ _)]
  exact sub_le_self _ (sq_nonneg _)

/-- **A good center from the symmetrized law.** -/
theorem exists_center_centralMass_le (μ : Measure E) [IsProbabilityMeasure μ]
    (h : ∫ y, ∫ x, levyWeight (x - y) ∂μ ∂μ ≤ 1 / 4) :
    ∃ c : E, centralMass (μ.map (· + -c)) ≤ 10 * ∫ y, ∫ x, levyWeight (x - y) ∂μ ∂μ := by
  have hprod : Integrable (fun p : E × E => levyWeight (p.2 - p.1)) (μ.prod μ) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _)
  obtain ⟨y, hy⟩ := exists_le_integral hprod.integral_prod_left
  set Q := ∫ y, ∫ x, levyWeight (x - y) ∂μ ∂μ
  set ρ := μ.map (· + -y) with hρ
  have hq : ∫ x, levyWeight x ∂ρ ≤ Q := by
    rw [hρ, integral_shift μ (-y) continuous_levyWeight]
    simpa only [sub_eq_add_neg] using hy
  set m := clippedMean ρ
  have hm2 : ‖m‖ ^ 2 ≤ ∫ x, levyWeight x ∂ρ := norm_clippedMean_sq_le ρ
  have hm : ‖-m‖ ≤ 1 / 2 := by rw [norm_neg]; nlinarith [norm_nonneg m]
  refine ⟨y + m, ?_⟩
  have hcomp : μ.map (· + -(y + m)) = ρ.map (· + -m) := by
    rw [hρ, Measure.map_map (measurable_add_const' _) (measurable_add_const' _)]
    congr 1; funext x; simp only [Function.comp_apply]; abel
  rw [hcomp]
  have h1 := norm_clippedMean_shift_sub_le ρ hm
  rw [sub_neg_eq_add, add_sub_assoc, sub_self, add_zero, norm_neg] at h1
  have h2 : ∫ x, levyWeight x ∂(ρ.map (· + -m)) ≤ 2 * ∫ x, levyWeight x ∂ρ + 2 * ‖m‖ ^ 2 := by
    rw [integral_shift ρ (-m) continuous_levyWeight]
    have : ∀ x, levyWeight (x + -m) ≤ 2 * levyWeight x + 2 * ‖m‖ ^ 2 := fun x => by
      refine (levyWeight_add_le x (-m)).trans ?_
      rw [levyWeight_neg]
      linarith [levyWeight_le_sq m]
    refine (integral_mono (integrable_of_continuous_bounded ρ (c := 1) (by fun_prop) fun x => ?_)
      (((integrable_levyWeight ρ).const_mul 2).fun_add (integrable_const _)) this).trans
      (le_of_eq ?_)
    · rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _
    · rw [integral_add ((integrable_levyWeight ρ).const_mul 2) (integrable_const _),
        integral_const_mul]
      simp
  have h3 := integral_levyWeight_nonneg ρ
  rw [norm_neg] at hm
  have h4 : 12 * ‖m‖ * ∫ x, levyWeight x ∂ρ ≤ 6 * ∫ x, levyWeight x ∂ρ := by nlinarith
  rw [centralMass]
  linarith

end InfinitelyDivisible
