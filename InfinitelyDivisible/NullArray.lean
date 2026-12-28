/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Centering
import InfinitelyDivisible.Triplet

/-!
# Sums of independent variables in a null array

Let `μ n j`, `j ∈ s n`, be the laws of the independent variables in row `n`. This file proves the
analytic form of the general limit theorem.

* `IsNullArray`: the variables are uniformly asymptotically negligible.
* `ArrayLimitConditions`: the truncated means (minus the centering `a n`) converge to the drift, the truncated
  variances converge to the modified covariance, and the sums of the laws converge to the Lévy measure
  away from the origin.
* `tendsto_prod_charFun_iff`: for null arrays, these conditions are necessary and sufficient for the
  characteristic functions of the row sums to converge to that of the law with the given triplet.
* `exists_hasLevyTriplet_of_tendsto_prod`: every limit has a triplet. Here it is enough that the
  symmetrized variables are negligible.

The statements for random variables are in `InfinitelyDivisible.LimitTheorem`.

## References

* Gnedenko and Kolmogorov (1968), *Limit Distributions for Sums of Independent Random Variables*,
  revised edition, §25, Theorems 1 and 4.
* Jacod and Shiryaev (2003), *Limit Theorems for Stochastic Processes*, Theorem VII.2.35.
* Kallenberg (2021), *Foundations of Modern Probability*, third edition, Theorem 7.14.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {ι J : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The variables of the array are uniformly asymptotically negligible. -/
def IsNullArray (μ : ι → J → Measure E) (s : ι → Finset J) (l : Filter ι) : Prop :=
  ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, (μ n j).real {x | ε ≤ ‖x‖} ≤ ε

/-- The conditions of the general limit theorem for null arrays, with centering `a`. -/
structure ArrayLimitConditions (μ : ι → J → Measure E) (s : ι → Finset J) (a : ι → E) (l : Filter ι)
    (b : E) (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) : Prop where
  drift : Tendsto (fun n => ∑ j ∈ s n, clippedMean (μ n j) - a n) l (𝓝 b)
  cov : ∀ t, Tendsto (fun n => ∑ j ∈ s n, Var[fun x => ⟪radialClip x, t⟫; μ n j]) l
    (𝓝 (modifiedCovariance C ν t t))
  away : TendstoAwayFromZero (fun n => ∑ j ∈ s n, μ n j) l ν

/-- An array of well centered laws: central masses are uniformly small and have bounded sums. -/
structure IsCenteredArray (ρ : ι → J → Measure E) (s : ι → Finset J) (l : Filter ι) : Prop where
  small : ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, centralMass (ρ n j) ≤ ε
  bounded : ∃ B, 0 ≤ B ∧ ∀ᶠ n in l, ∑ j ∈ s n, centralMass (ρ n j) ≤ B

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem integral_levyWeight_le_centralMass (ρ : Measure E) :
    ∫ x, levyWeight x ∂ρ ≤ centralMass ρ := le_add_of_nonneg_right (norm_nonneg _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem norm_clippedMean_le_centralMass (ρ : Measure E) : ‖clippedMean ρ‖ ≤ centralMass ρ :=
  le_add_of_nonneg_left (integral_levyWeight_nonneg ρ)

instance isFiniteMeasure_rowSum (ρ : J → Measure E) [∀ j, IsProbabilityMeasure (ρ j)]
    (s : Finset J) : IsFiniteMeasure (∑ j ∈ s, ρ j) := by
  refine ⟨?_⟩
  rw [sum_apply]
  exact ENNReal.sum_lt_top.2 fun j _ => measure_lt_top _ _

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integral_rowSum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] (ρ : J → Measure E) [∀ j, IsProbabilityMeasure (ρ j)] (s : Finset J)
    {f : E → F} (hf : Continuous f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
    ∫ x, f x ∂(∑ j ∈ s, ρ j) = ∑ j ∈ s, ∫ x, f x ∂(ρ j) :=
  integral_finsetSum_measure fun j _ => integrable_of_continuous_bounded (ρ j) hf hc

/-! ### Poissonization -/

theorem charFun_sub_one (ρ : Measure E) [IsProbabilityMeasure ρ] (t : E) :
    charFun ρ t - 1 = ∫ x, levyKernel t x ∂ρ + ⟪clippedMean ρ, t⟫ * I := by
  have h : ∫ x, (exp (⟪x, t⟫ * I) - 1) ∂ρ = charFun ρ t - 1 := by
    rw [integral_sub (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by simp))
      (integrable_const _), charFun_apply]
    simp
  rw [integral_levyKernel_of_isFiniteMeasure, h, clippedMean]
  ring

theorem norm_charFun_sub_one_le (ρ : Measure E) [IsProbabilityMeasure ρ] (t : E) :
    ‖charFun ρ t - 1‖ ≤ (3 + 3 * ‖t‖ ^ 2 + ‖t‖) * centralMass ρ := by
  rw [charFun_sub_one]
  have h1 := norm_integral_levyKernel_le (integrable_levyWeight ρ) t
  have h2 : ‖(⟪clippedMean ρ, t⟫ : ℂ) * I‖ ≤ ‖clippedMean ρ‖ * ‖t‖ := by
    simpa using abs_real_inner_le_norm (clippedMean ρ) t
  have h3 := integral_levyWeight_le_centralMass ρ
  have h4 := norm_clippedMean_le_centralMass ρ
  have h5 := norm_nonneg t
  calc _ ≤ (3 + 3 * ‖t‖ ^ 2) * ∫ x, levyWeight x ∂ρ + ‖clippedMean ρ‖ * ‖t‖ :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ (3 + 3 * ‖t‖ ^ 2) * centralMass ρ + centralMass ρ * ‖t‖ := by gcongr
    _ = _ := by ring

theorem norm_sub_exp_sub_one_le {z : ℂ} (hz : ‖z - 1‖ ≤ 1) : ‖z - exp (z - 1)‖ ≤ ‖z - 1‖ ^ 2 := by
  have := Complex.norm_exp_sub_one_sub_id_le hz
  rw [← norm_neg]
  convert this using 2; ring

theorem norm_prod_sub_prod_le {s : Finset J} {f g : J → ℂ} (hf : ∀ j ∈ s, ‖f j‖ ≤ 1)
    (hg : ∀ j ∈ s, ‖g j‖ ≤ 1) :
    ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ ≤ ∑ j ∈ s, ‖f j - g j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hg' : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h1 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h2 : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i := by ring
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, add_comm]
    refine add_le_add (mul_le_of_le_one_right (norm_nonneg _) hg') ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf j (Finset.mem_insert_self j s))).trans h1

/-- Products of characteristic functions of well centered laws are close to exponentials. -/
theorem IsCenteredArray.tendsto_prod_sub_exp {ρ : ι → J → Measure E}
    [∀ n j, IsProbabilityMeasure (ρ n j)] {s : ι → Finset J} (h : IsCenteredArray ρ s l) (t : E) :
    Tendsto (fun n => ∏ j ∈ s n, charFun (ρ n j) t - exp (∑ j ∈ s n, (charFun (ρ n j) t - 1))) l
      (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := h.bounded
  set K := 3 + 3 * ‖t‖ ^ 2 + ‖t‖
  have hK : 0 < K := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := min (1 / K) (ε / (2 * K ^ 2 * (B + 1)))
  have hη : 0 < η := by positivity
  filter_upwards [hB, h.small η hη] with n h1 h2
  rw [dist_zero_right, Complex.exp_sum]
  have hz : ∀ j ∈ s n, ‖charFun (ρ n j) t - 1‖ ≤ K * centralMass (ρ n j) := fun j _ =>
    norm_charFun_sub_one_le (ρ n j) t
  have hz1 : ∀ j ∈ s n, ‖charFun (ρ n j) t - 1‖ ≤ 1 := fun j hj => by
    refine (hz j hj).trans ?_
    calc K * centralMass (ρ n j) ≤ K * (1 / K) := by
          gcongr; exact (h2 j hj).trans (min_le_left _ _)
      _ = 1 := by field_simp
  refine (norm_prod_sub_prod_le (fun j _ => norm_charFun_le_one t) fun j _ => ?_).trans_lt ?_
  · rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, Complex.one_re, sub_nonpos]
    exact (Complex.re_le_norm _).trans (norm_charFun_le_one t)
  calc ∑ j ∈ s n, ‖charFun (ρ n j) t - exp (charFun (ρ n j) t - 1)‖
      ≤ ∑ j ∈ s n, K ^ 2 * η * centralMass (ρ n j) := by
        refine Finset.sum_le_sum fun j hj => (norm_sub_exp_sub_one_le (hz1 j hj)).trans ?_
        have h3 := centralMass_nonneg (ρ n j)
        calc ‖charFun (ρ n j) t - 1‖ ^ 2 ≤ (K * centralMass (ρ n j)) ^ 2 := by
              gcongr; exact hz j hj
          _ = K ^ 2 * centralMass (ρ n j) * centralMass (ρ n j) := by ring
          _ ≤ K ^ 2 * η * centralMass (ρ n j) := by gcongr; exact h2 j hj
    _ = K ^ 2 * η * ∑ j ∈ s n, centralMass (ρ n j) := by rw [Finset.mul_sum]
    _ ≤ K ^ 2 * (ε / (2 * K ^ 2 * (B + 1))) * (B + 1) := by
        have h3 : η ≤ ε / (2 * K ^ 2 * (B + 1)) := min_le_right _ _
        have h4 : ∑ j ∈ s n, centralMass (ρ n j) ≤ B + 1 := by linarith
        have h5 : 0 ≤ ∑ j ∈ s n, centralMass (ρ n j) :=
          Finset.sum_nonneg fun j _ => centralMass_nonneg _
        gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- The drift of the approximating compound Poisson law, for the centers `c n j`. -/
noncomputable def arrayDrift (μ : ι → J → Measure E) (c : ι → J → E) (s : ι → Finset J) (a : ι → E)
    (n : ι) : E :=
  ∑ j ∈ s n, (c n j + clippedMean ((μ n j).map (· + -c n j))) - a n

omit [FiniteDimensional ℝ E] in
theorem charFun_shift (μ : Measure E) (c t : E) :
    charFun (μ.map (· + -c)) t = charFun μ t * exp (-(⟪c, t⟫ * I)) := by
  rw [charFun_map_add_const, inner_neg_left]
  push_cast; ring_nf

theorem levyExponent_rowSum (ρ : J → Measure E) [∀ j, IsProbabilityMeasure (ρ j)] (s : Finset J)
    (β t : E) :
    levyExponent (β + ∑ j ∈ s, clippedMean (ρ j)) 0 (∑ j ∈ s, ρ j) t =
      ⟪β, t⟫ * I + ∑ j ∈ s, (charFun (ρ j) t - 1) := by
  have h1 : ∫ x, levyKernel t x ∂(∑ j ∈ s, ρ j) = ∑ j ∈ s, ∫ x, levyKernel t x ∂(ρ j) :=
    integral_finsetSum_measure fun j _ =>
      (levyIntegrable_of_isFiniteMeasure (ρ j)).levyKernel t
  simp only [levyExponent, h1, charFun_sub_one, inner_add_left, sum_inner, Finset.sum_add_distrib,
    zero_apply, ← Finset.sum_mul]
  push_cast
  ring

variable {μ : ι → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)] {s : ι → Finset J}
  {a : ι → E} {c : ι → J → E}

/-- The characteristic functions of the row sums are close to those of infinitely divisible laws. -/
theorem IsCenteredArray.tendsto_sub_exp_levyExponent
    (h : IsCenteredArray (fun n j => (μ n j).map (· + -c n j)) s l) (t : E) :
    Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I)) -
      exp (levyExponent (arrayDrift μ c s a n) 0 (∑ j ∈ s n, (μ n j).map (· + -c n j)) t)) l
      (𝓝 0) := by
  have h1 := h.tendsto_prod_sub_exp t
  rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
  refine h1.congr fun n => ?_
  set β := ∑ j ∈ s n, c n j - a n with hβ
  have h2 : arrayDrift μ c s a n = β + ∑ j ∈ s n, clippedMean ((μ n j).map (· + -c n j)) := by
    rw [arrayDrift, Finset.sum_add_distrib, hβ]; abel
  have h3 : ∏ j ∈ s n, charFun ((μ n j).map (· + -c n j)) t =
      (∏ j ∈ s n, charFun (μ n j) t) * exp (-((∑ j ∈ s n, ⟪c n j, t⟫ : ℝ) * I)) := by
    simp only [charFun_shift, Finset.prod_mul_distrib, ← Complex.exp_sum, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    push_cast; rfl
  have h4 : (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I)) =
      exp (⟪β, t⟫ * I) * ∏ j ∈ s n, charFun ((μ n j).map (· + -c n j)) t := by
    rw [h3, hβ, inner_sub_left, sum_inner, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h2, levyExponent_rowSum, h4, Complex.exp_add, ← mul_sub, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ### Changing the centers -/

theorem tendsto_zero_of_abs_le {f : ι → ℝ} {g : ι → ℝ → ℝ}
    (hg : ∀ ε > 0, ∃ η > 0, ∀ᶠ n in l, g n η ≤ ε) (h : ∀ η > 0, ∀ᶠ n in l, |f n| ≤ g n η) :
    Tendsto f l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, h1⟩ := hg (ε / 2) (by positivity)
  filter_upwards [h1, h η hη] with n h2 h3
  rw [dist_zero_right, Real.norm_eq_abs]
  linarith

/-- Uniformly small translations do not change the limit away from the origin. -/
theorem TendstoAwayFromZero.shift {κ : ι → J → Measure E} [∀ n j, IsProbabilityMeasure (κ n j)]
    {ν : Measure E} (hν : LevyIntegrable ν) (h : TendstoAwayFromZero (fun n => ∑ j ∈ s n, κ n j) l ν)
    (hc : ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, ‖c n j‖ ≤ ε) :
    TendstoAwayFromZero (fun n => ∑ j ∈ s n, (κ n j).map (· + c n j)) l ν := by
  rintro f hf ⟨M, hM⟩ ⟨ε, hε, h0⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hcb : ∀ δ : ℝ, ∀ x : E, ‖cutoff δ x‖ ≤ 1 := fun δ x => by
    rw [Real.norm_of_nonneg (cutoff_nonneg δ x)]; exact cutoff_le_one δ x
  have hcut : ∀ δ > 0, Tendsto (fun n => ∑ j ∈ s n, ∫ x, cutoff δ x ∂(κ n j)) l
      (𝓝 (∫ x, cutoff δ x ∂ν)) := fun δ hδ => by
    refine (h (cutoff δ) (by fun_prop) ⟨1, hcb δ⟩
      ⟨δ, hδ, fun x hx => cutoff_eq_zero hδ hx.le⟩).congr fun n => ?_
    exact integral_rowSum (κ n) (s n) (by fun_prop) (hcb δ)
  have hR : Tendsto (fun R : ℕ => ∫ x : E, cutoff ((R : ℝ) + 1) x ∂ν) atTop (𝓝 0) := by
    have h1 : ∀ x : E, Tendsto (fun R : ℕ => cutoff ((R : ℝ) + 1) x) atTop (𝓝 0) := by
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with R hR
      exact (cutoff_eq_zero (by positivity) (by linarith)).symm
    have h2 := tendsto_integral_of_dominated_convergence (μ := ν) (fun x : E => levyWeight x)
      (F := fun (R : ℕ) x => cutoff ((R : ℝ) + 1) x) (f := fun _ => 0)
      (fun R => (continuous_cutoff _).aestronglyMeasurable) hν (fun R => ae_of_all _ fun x => ?_)
      (ae_of_all _ h1)
    · simpa using h2
    · rcases le_total ‖x‖ 1 with hx | hx
      · rw [cutoff_eq_zero (by positivity) (hx.trans (by simp)), norm_zero]
        exact levyWeight_nonneg x
      · rw [levyWeight_of_one_le hx]; exact hcb _ x
  have hdiff : Tendsto (fun n => ∑ j ∈ s n, ∫ x, (f (x + c n j) - f x) ∂(κ n j)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set A := ∫ x : E, cutoff (ε / 4) x ∂ν + 1
    have hA : 0 < A := add_pos_of_nonneg_of_pos (integral_nonneg fun x => cutoff_nonneg _ x) one_pos
    obtain ⟨R, hRη⟩ := (hR.eventually (gt_mem_nhds
      (show (0 : ℝ) < η / (8 * (M + 1)) by positivity))).exists
    set r : ℝ := (R : ℝ) + 1
    have hr : 0 < r := by positivity
    have huc := (isCompact_closedBall (0 : E) (2 * r + 1)).uniformContinuousOn_of_continuous
      hf.continuousOn
    rw [Metric.uniformContinuousOn_iff_le] at huc
    obtain ⟨δ, hδ, huc⟩ := huc (η / (4 * A)) (by positivity)
    have hpt : ∀ c x : E, ‖c‖ ≤ min δ (min 1 (ε / 2)) → ‖f (x + c) - f x‖ ≤
        η / (4 * A) * cutoff (ε / 4) x + 2 * M * cutoff r x := by
      intro c x hcδ
      have hc1 : ‖c‖ ≤ δ := hcδ.trans (min_le_left _ _)
      have hc2 : ‖c‖ ≤ 1 := hcδ.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hc3 : ‖c‖ ≤ ε / 2 := hcδ.trans ((min_le_right _ _).trans (min_le_right _ _))
      have n1 := cutoff_nonneg (ε / 4) x
      have n2 := cutoff_nonneg r x
      have n3 : 0 ≤ η / (4 * A) := by positivity
      have hxc := norm_add_le x c
      rcases le_total (2 * r) ‖x‖ with hx | hx
      · rw [cutoff_eq_one hr hx]
        have h1 := hM (x + c)
        have h2 := hM x
        refine (norm_sub_le _ _).trans ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        nlinarith [mul_nonneg n3 n1]
      · rcases lt_or_ge ‖x‖ (ε / 2) with hx2 | hx2
        · rw [h0 x (by linarith), h0 (x + c) (by linarith), sub_zero, norm_zero]
          positivity
        · rw [cutoff_eq_one (by positivity) (by linarith : 2 * (ε / 4) ≤ ‖x‖)]
          have h1 := huc (x + c) (by simp; linarith) x (by simp; linarith) (by simpa using hc1)
          rw [dist_eq_norm] at h1
          nlinarith [mul_nonneg (mul_nonneg zero_le_two hM0) n2]
    filter_upwards [hc (min δ (min 1 (ε / 2))) (by positivity),
      (hcut (ε / 4) (by positivity)).eventually (ge_mem_nhds (lt_add_one _)),
      (hcut r hr).eventually (gt_mem_nhds hRη)] with n h1 h2 h3
    rw [dist_zero_right]
    have h4 : ∀ j ∈ s n, ‖∫ x, (f (x + c n j) - f x) ∂(κ n j)‖ ≤
        η / (4 * A) * ∫ x, cutoff (ε / 4) x ∂(κ n j) + 2 * M * ∫ x, cutoff r x ∂(κ n j) := by
      intro j hj
      have i1 : Integrable (cutoff (ε / 4)) (κ n j) :=
        integrable_of_continuous_bounded _ (by fun_prop) (hcb _)
      have i2 : Integrable (cutoff r) (κ n j) :=
        integrable_of_continuous_bounded _ (by fun_prop) (hcb _)
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul _)
        (i2.const_mul _)]
      exact norm_integral_le_of_norm_le ((i1.const_mul _).fun_add (i2.const_mul _))
        (ae_of_all _ fun x => hpt _ x (h1 j hj))
    calc _ ≤ ∑ j ∈ s n, (η / (4 * A) * ∫ x, cutoff (ε / 4) x ∂(κ n j) +
          2 * M * ∫ x, cutoff r x ∂(κ n j)) := (norm_sum_le _ _).trans (Finset.sum_le_sum h4)
      _ = η / (4 * A) * ∑ j ∈ s n, ∫ x, cutoff (ε / 4) x ∂(κ n j) +
          2 * M * ∑ j ∈ s n, ∫ x, cutoff r x ∂(κ n j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ η / (4 * A) * A + 2 * M * (η / (8 * (M + 1))) := by gcongr
      _ < η := by
        have e1 : η / (4 * A) * A = η / 4 := by field_simp
        have e2 : 2 * M * (η / (8 * (M + 1))) ≤ η / 4 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        linarith
  have hsum := (h f hf ⟨M, hM⟩ ⟨ε, hε, h0⟩).add hdiff
  rw [add_zero] at hsum
  refine hsum.congr fun n => ?_
  have hM' : ∀ x, ‖f x‖ ≤ M := hM
  rw [integral_rowSum (κ n) (s n) hf hM',
    integral_rowSum (fun j => (κ n j).map (· + c n j)) (s n) hf hM', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have i1 : Integrable f (κ n j) := integrable_of_continuous_bounded _ hf hM'
  have i2 : Integrable (fun x => f (x + c n j)) (κ n j) :=
    integrable_of_continuous_bounded _ (by fun_prop) fun x => hM' (x + c n j)
  rw [integral_shift (κ n j) (c n j) hf, integral_sub i2 i1]
  ring

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem map_shift_neg_shift (μ : Measure E) (c : E) : (μ.map (· + -c)).map (· + c) = μ := by
  rw [Measure.map_map (measurable_add_const' c) (measurable_add_const' (-c))]
  have : ((· + c) ∘ (· + -c) : E → E) = id := by funext x; simp
  rw [this, Measure.map_id]

/-- For small good centers, the conditions of the limit theorem do not depend on the centers. -/
theorem IsCenteredArray.tendstoLevyTriplet_iff
    (h : IsCenteredArray (fun n j => (μ n j).map (· + -c n j)) s l)
    (hc : ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, ‖c n j‖ ≤ ε) {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ}
    {ν : Measure E} (hν : LevyIntegrable ν) :
    TendstoLevyTriplet (arrayDrift μ c s a) (fun _ => 0) (fun n => ∑ j ∈ s n, (μ n j).map (· + -c n j)) l
      b C ν ↔ ArrayLimitConditions μ s a l b C ν := by
  obtain ⟨B, hB0, hB⟩ := h.bounded
  have hback : ∀ n j, ((μ n j).map (· + -c n j)).map (· + c n j) = μ n j := fun n j =>
    map_shift_neg_shift (μ n j) (c n j)
  -- drifts
  have hdrift : Tendsto (fun n => arrayDrift μ c s a n - (∑ j ∈ s n, clippedMean (μ n j) - a n)) l
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_zero_of_abs_le (g := fun _ η => 12 * η * B) (fun ε hε =>
      ⟨ε / (12 * (B + 1)), by positivity, Eventually.of_forall fun n => ?_⟩) fun η hη => ?_
    · rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    · filter_upwards [hB, hc (min η (1 / 2)) (by positivity)] with n h1 h2
      rw [abs_of_nonneg (norm_nonneg _), arrayDrift, sub_sub_sub_cancel_right,
        ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ j ∈ s n, 12 * η * centralMass ((μ n j).map (· + -c n j)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            have h3 := norm_clippedMean_shift_sub_le ((μ n j).map (· + -c n j))
              ((h2 j hj).trans (min_le_right _ _))
            rw [hback, sub_sub, norm_sub_rev] at h3
            refine h3.trans ?_
            have := integral_levyWeight_le_centralMass ((μ n j).map (· + -c n j))
            have := integral_levyWeight_nonneg ((μ n j).map (· + -c n j))
            have := (h2 j hj).trans (min_le_left _ _)
            gcongr
        _ = 12 * η * ∑ j ∈ s n, centralMass ((μ n j).map (· + -c n j)) := by rw [Finset.mul_sum]
        _ ≤ _ := by gcongr
  -- covariances
  have hmod : ∀ n t, modifiedCovariance 0 (∑ j ∈ s n, (μ n j).map (· + -c n j)) t t =
      ∑ j ∈ s n, ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂((μ n j).map (· + -c n j)) := by
    intro n t
    rw [modifiedCovariance, integral_rowSum (fun j => (μ n j).map (· + -c n j)) (s n) (by fun_prop)
      (c := ‖t‖ * ‖t‖) fun x => ?_]
    · simp [pow_two]
    · rw [norm_mul]
      exact mul_le_mul (abs_inner_radialClip_le t x) (abs_inner_radialClip_le t x) (abs_nonneg _)
        (norm_nonneg _)
  have hcov : ∀ t, Tendsto (fun n => ∑ j ∈ s n, Var[fun x => ⟪radialClip x, t⟫; μ n j] -
      modifiedCovariance 0 (∑ j ∈ s n, (μ n j).map (· + -c n j)) t t) l (𝓝 0) := by
    intro t
    refine tendsto_zero_of_abs_le (g := fun _ η => ‖t‖ ^ 2 * (188 * η) * B) (fun ε hε =>
      ⟨ε / (188 * (‖t‖ ^ 2 + 1) * (B + 1)), by positivity, Eventually.of_forall fun n => ?_⟩)
      fun η hη => ?_
    · have h1 : ‖t‖ ^ 2 * (188 * (ε / (188 * (‖t‖ ^ 2 + 1) * (B + 1)))) * B =
          ε * (‖t‖ ^ 2 / (‖t‖ ^ 2 + 1)) * (B / (B + 1)) := by field_simp
      rw [h1]
      have h2 : ‖t‖ ^ 2 / (‖t‖ ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      have h3 : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      calc _ ≤ ε * 1 * 1 := by gcongr
        _ = ε := by ring
    · filter_upwards [hB, hc (min η (1 / 2)) (by positivity), h.small η hη] with n h1 h2 h3
      rw [hmod, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ j ∈ s n, ‖t‖ ^ 2 * (188 * η) * centralMass ((μ n j).map (· + -c n j)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
            have h4 := abs_variance_shift_sub_le ((μ n j).map (· + -c n j))
              ((h2 j hj).trans (min_le_right _ _)) t
            rw [hback] at h4
            refine h4.trans ?_
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            set m := centralMass ((μ n j).map (· + -c n j))
            have h5 := integral_levyWeight_le_centralMass ((μ n j).map (· + -c n j))
            have h6 := integral_levyWeight_nonneg ((μ n j).map (· + -c n j))
            have h7 := norm_clippedMean_le_centralMass ((μ n j).map (· + -c n j))
            have h8 := norm_nonneg (clippedMean ((μ n j).map (· + -c n j)))
            have h9 : ‖c n j‖ * ∫ x, levyWeight x ∂((μ n j).map (· + -c n j)) ≤ η * m := by
              have := (h2 j hj).trans (min_le_left _ _)
              gcongr
            have h10 : ‖clippedMean ((μ n j).map (· + -c n j))‖ ^ 2 ≤ η * m := by
              rw [pow_two]
              exact mul_le_mul (h7.trans (h3 j hj)) h7 h8 hη.le
            linarith
        _ = ‖t‖ ^ 2 * (188 * η) * ∑ j ∈ s n, centralMass ((μ n j).map (· + -c n j)) := by
            rw [Finset.mul_sum]
        _ ≤ _ := by gcongr
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun t => ?_, ?_⟩
    · have := h1.sub hdrift
      rw [sub_zero] at this
      exact this.congr fun n => by abel
    · have := (h2 t).add (hcov t)
      rw [add_zero] at this
      exact this.congr fun n => by ring
    · have := h3.shift (κ := fun n j => (μ n j).map (· + -c n j)) hν hc
      simpa only [hback] using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, fun t => ?_, ?_⟩
    · have := h1.add hdrift
      rw [add_zero] at this
      exact this.congr fun n => by abel
    · have := (h2 t).sub (hcov t)
      rw [sub_zero] at this
      exact this.congr fun n => by ring
    · exact h3.shift (c := fun n j => -c n j) hν (by simpa using hc)

/-! ### Centering null arrays -/

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- In a null array the expected Lévy weights are uniformly small. -/
theorem IsNullArray.integral_levyWeight_le (h : IsNullArray μ s l) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, ∫ x, levyWeight x ∂(μ n j) ≤ ε := by
  intro ε hε
  set δ := min 1 (ε / 2)
  have hδ : 0 < δ := by positivity
  filter_upwards [h δ hδ] with n hn j hj
  have hms : MeasurableSet {x : E | δ ≤ ‖x‖} := (isClosed_le continuous_const continuous_norm).measurableSet
  have hpt : ∀ x : E, levyWeight x ≤ δ + {x : E | δ ≤ ‖x‖}.indicator (fun _ => 1) x := by
    intro x
    by_cases hx : δ ≤ ‖x‖
    · rw [indicator_of_mem (by exact hx)]
      linarith [levyWeight_le_one x]
    · rw [indicator_of_notMem (by exact hx), add_zero]
      push Not at hx
      have h1 : δ ≤ 1 := min_le_left _ _
      refine (levyWeight_le_sq x).trans ?_
      nlinarith [norm_nonneg x]
  have hi : Integrable ({x : E | δ ≤ ‖x‖}.indicator (fun _ => (1 : ℝ))) (μ n j) :=
    (integrable_const _).indicator hms
  refine (integral_mono (integrable_levyWeight _) ((integrable_const _).fun_add hi) hpt).trans ?_
  rw [integral_add (integrable_const _) hi, integral_indicator_const _ hms]
  have h1 : δ ≤ ε / 2 := min_le_right _ _
  have h2 := hn j hj
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  linarith

/-- In a null array the truncated means are uniformly small. -/
theorem IsNullArray.norm_clippedMean_le (h : IsNullArray μ s l) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, ‖clippedMean (μ n j)‖ ≤ ε := by
  intro ε hε
  filter_upwards [h.integral_levyWeight_le (ε ^ 2) (by positivity)] with n hn j hj
  exact le_of_sq_le_sq ((norm_clippedMean_sq_le (μ n j)).trans (hn j hj)) hε.le

/-- In a null array with convergent truncated variances, truncated means are good centers. -/
theorem IsNullArray.isCenteredArray_clippedMean (h : IsNullArray μ s l) {V : E → ℝ}
    (hV : ∀ t, Tendsto (fun n => ∑ j ∈ s n, Var[fun x => ⟪radialClip x, t⟫; μ n j]) l (𝓝 (V t))) :
    IsCenteredArray (fun n j => (μ n j).map (· + -clippedMean (μ n j))) s l := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hη : 0 < 1 / (660 * (d + 1)) := by positivity
  have key : ∀ᶠ n in l, ∀ j ∈ s n, centralMass ((μ n j).map (· + -clippedMean (μ n j))) ≤
      14 * ∑ i, Var[fun x => ⟪radialClip x, stdOrthonormalBasis ℝ E i⟫; μ n j] := by
    filter_upwards [h.norm_clippedMean_le _ hη] with n hn j hj
    refine centralMass_le_of_clippedMean (μ n j) ?_
    have := hn j hj
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  refine ⟨fun ε hε => ?_, ?_⟩
  · filter_upwards [key, h.integral_levyWeight_le (ε / 14) (by positivity)] with n h1 h2 j hj
    refine (h1 j hj).trans ?_
    linarith [sum_variance_le (μ n j), h2 j hj]
  · have h1 := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
      hV (stdOrthonormalBasis ℝ E i)
    refine ⟨max 0 (14 * (∑ i, V (stdOrthonormalBasis ℝ E i) + 1)), le_max_left _ _, ?_⟩
    filter_upwards [key, h1.eventually (ge_mem_nhds (lt_add_one _))] with n h2 h3
    refine le_trans ((Finset.sum_le_sum h2).trans ?_) (le_max_right _ _)
    rw [← Finset.mul_sum, Finset.sum_comm]
    gcongr

/-! ### Necessity -/

/-- The symmetrized variables of the array are uniformly asymptotically negligible. -/
def IsSymmetrizedNullArray (μ : ι → J → Measure E) (s : ι → Finset J) (l : Filter ι) : Prop :=
  ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, ∫ y, ∫ x, levyWeight (x - y) ∂(μ n j) ∂(μ n j) ≤ ε

theorem integrable_levyWeight_sub (μ : Measure E) [IsProbabilityMeasure μ] :
    Integrable (fun p : E × E => levyWeight (p.2 - p.1)) (μ.prod μ) :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun p => by
    rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _)

theorem IsNullArray.isSymmetrizedNullArray (h : IsNullArray μ s l) : IsSymmetrizedNullArray μ s l := by
  intro ε hε
  filter_upwards [h.integral_levyWeight_le (ε / 4) (by positivity)] with n hn j hj
  have h1 : ∀ y, ∫ x, levyWeight (x - y) ∂(μ n j) ≤
      2 * ∫ x, levyWeight x ∂(μ n j) + 2 * levyWeight y := by
    intro y
    have hi : Integrable (fun x : E => levyWeight (x - y)) (μ n j) :=
      integrable_of_continuous_bounded (μ n j) (c := 1) (by fun_prop) fun x => by
        rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _
    refine (integral_mono hi (((integrable_levyWeight (μ n j)).const_mul 2).fun_add
      (integrable_const (2 * levyWeight y))) fun x => ?_).trans (le_of_eq ?_)
    · have := levyWeight_add_le x (-y)
      rwa [levyWeight_neg, ← sub_eq_add_neg] at this
    · rw [integral_add ((integrable_levyWeight (μ n j)).const_mul 2) (integrable_const _),
        integral_const_mul]
      simp
  refine (integral_mono (integrable_levyWeight_sub (μ n j)).integral_prod_left
    ((integrable_const _).fun_add ((integrable_levyWeight (μ n j)).const_mul 2)) h1).trans ?_
  rw [integral_add (integrable_const _) ((integrable_levyWeight (μ n j)).const_mul 2),
    integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  linarith [hn j hj]

/-- The law of the difference of two independent variables with law `μ`. -/
noncomputable def symmetrizedLaw (μ : Measure E) : Measure E := (μ.prod μ).map fun p => p.2 - p.1

instance isProbabilityMeasure_symmetrizedLaw (μ : Measure E) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmetrizedLaw μ) := by unfold symmetrizedLaw; infer_instance

theorem integral_symmetrizedLaw {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] (μ : Measure E) [IsProbabilityMeasure μ] {f : E → F}
    (hf : Continuous f) {c : ℝ} (hc : ∀ x, ‖f x‖ ≤ c) :
    ∫ x, f x ∂(symmetrizedLaw μ) = ∫ y, ∫ x, f (x - y) ∂μ ∂μ := by
  borelize F
  rw [symmetrizedLaw, integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod]
  exact Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) c
    (ae_of_all _ fun p => hc _)

theorem integral_one_sub_cos_symmetrizedLaw (μ : Measure E) [IsProbabilityMeasure μ] (t : E) :
    ∫ x, (1 - Real.cos ⟪x, t⟫) ∂(symmetrizedLaw μ) = 1 - ‖charFun μ t‖ ^ 2 := by
  have h1 : charFun (symmetrizedLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
    rw [charFun_apply, integral_symmetrizedLaw μ (c := 1) (by fun_prop) fun x => by simp]
    have h2 : ∀ y x : E, exp (⟪x - y, t⟫ * I) = exp (⟪x, t⟫ * I) * exp (⟪y, -t⟫ * I) := by
      intro y x
      rw [← Complex.exp_add, inner_sub_left, inner_neg_right]; push_cast; ring_nf
    simp_rw [h2, integral_mul_const]
    rw [integral_const_mul, ← charFun_apply, ← charFun_apply, charFun_neg, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  have h3 : Integrable (fun x : E => exp (⟪x, t⟫ * I)) (symmetrizedLaw μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by simp)
  have h4 : ∫ x, Real.cos ⟪x, t⟫ ∂(symmetrizedLaw μ) = ‖charFun μ t‖ ^ 2 := by
    have h5 := integral_re (𝕜 := ℂ) h3
    simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at h5
    rw [h5, ← charFun_apply, h1, Complex.ofReal_re]
  have h6 : Integrable (fun x : E => Real.cos ⟪x, t⟫) (symmetrizedLaw μ) :=
    integrable_of_continuous_bounded _ (c := 1) (by fun_prop) fun x => Real.abs_cos_le_one _
  rw [integral_sub (integrable_const _) h6, h4]
  simp

/-- Convergent row sums have bounded symmetrized masses. -/
theorem exists_bound_symmetrizedLaw {μ : ℕ → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)]
    {s : ℕ → Finset J} {a : ℕ → E} {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : ∀ n t, charFun (P n : Measure E) t =
      (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I)))
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop
      (𝓝 (charFun (Q : Measure E) t))) :
    ∃ W, 0 ≤ W ∧ ∀ᶠ n in atTop,
      ∑ j ∈ s n, ∫ y, ∫ x, levyWeight (x - y) ∂(μ n j) ∂(μ n j) ≤ W := by
  have hcQ : Continuous (charFun (Q : Measure E)) := continuous_charFun
  have h1 : charFun (Q : Measure E) 0 = 1 := by simp
  obtain ⟨δ, hδ, hδQ⟩ : ∃ δ > 0, ∀ t, ‖t‖ ≤ δ → 3 / 4 ≤ ‖charFun (Q : Measure E) t‖ := by
    have := (hcQ.norm.tendsto 0).eventually (lt_mem_nhds (a := 3 / 4) (by rw [h1]; norm_num))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 this
    exact ⟨δ / 2, by positivity, fun t ht => (h2 t (by simp; linarith)).le⟩
  have hu := tendstoUniformlyOn_charFun h (isCompact_closedBall (0 : E) δ)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  set A := Real.log 4 with hA
  have hA0 : 0 ≤ A := Real.log_nonneg (by norm_num)
  set K₀ := A + 4 * A / δ ^ 2
  have hG : 0 ≤ ∫ s : E, ‖s‖ ^ 2 ∂(stdGaussian E) := integral_nonneg fun s => sq_nonneg _
  refine ⟨3 * (K₀ * (1 + ∫ s : E, ‖s‖ ^ 2 ∂(stdGaussian E))), by positivity, ?_⟩
  filter_upwards [hu (1 / 4) (by norm_num)] with n hn
  set σ : Measure E := ∑ j ∈ s n, symmetrizedLaw (μ n j) with hσ
  have hw1 : ∀ x : E, ‖levyWeight x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _
  have hσw : ∫ x, levyWeight x ∂σ = ∑ j ∈ s n, ∫ y, ∫ x, levyWeight (x - y) ∂(μ n j) ∂(μ n j) := by
    rw [hσ, integral_rowSum (fun j => symmetrizedLaw (μ n j)) (s n) continuous_levyWeight hw1]
    exact Finset.sum_congr rfl fun j _ => integral_symmetrizedLaw (μ n j) continuous_levyWeight hw1
  have hσi : LevyIntegrable σ := levyIntegrable_of_isFiniteMeasure σ
  have hre : ∀ t, -(levyExponent 0 0 σ t).re = ∑ j ∈ s n, (1 - ‖charFun (μ n j) t‖ ^ 2) := by
    intro t
    rw [levyExponent_re hσi, neg_neg, hσ,
      integral_rowSum (fun j => symmetrizedLaw (μ n j)) (s n) (c := 2) (by fun_prop) fun x => ?_]
    · simp only [integral_one_sub_cos_symmetrizedLaw]
      simp
    · rw [Real.norm_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos ⟪x, t⟫]
  rw [← hσw]
  refine integral_levyWeight_le_of_re (b := 0) (C := 0) hσi (fun t => le_rfl)
    (neg_levyExponent_re_le hσi hA0 hδ fun t ht => ?_)
  rw [hre]
  have h4 := hn t (by simpa using ht)
  rw [dist_eq_norm] at h4
  have h5 : 1 / 2 ≤ ‖charFun (P n : Measure E) t‖ := by
    have := norm_sub_norm_le (charFun (Q : Measure E) t) (charFun (P n : Measure E) t)
    linarith [hδQ t ht]
  have h6 : ‖charFun (P n : Measure E) t‖ = ∏ j ∈ s n, ‖charFun (μ n j) t‖ := by
    have h7 : ‖exp (-((⟪a n, t⟫ : ℂ) * I))‖ = 1 := by
      have : -((⟪a n, t⟫ : ℂ) * I) = ((-⟪a n, t⟫ : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hP, norm_mul, h7, mul_one, norm_prod]
  have h8 : 1 / 4 ≤ ∏ j ∈ s n, ‖charFun (μ n j) t‖ ^ 2 := by
    rw [Finset.prod_pow, ← h6]; nlinarith
  have h9 : ∏ j ∈ s n, ‖charFun (μ n j) t‖ ^ 2 ≤
      Real.exp (-∑ j ∈ s n, (1 - ‖charFun (μ n j) t‖ ^ 2)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
    have := Real.add_one_le_exp (-(1 - ‖charFun (μ n j) t‖ ^ 2))
    linarith
  have h10 := Real.log_le_log (by norm_num) (h8.trans h9)
  rw [Real.log_exp, one_div, Real.log_inv] at h10
  linarith

/-- Symmetrically negligible arrays with convergent sums can be well centered. -/
theorem exists_isCenteredArray {μ : ℕ → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)]
    {s : ℕ → Finset J} {a : ℕ → E} (hnull : IsSymmetrizedNullArray μ s atTop)
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : ∀ n t, charFun (P n : Measure E) t =
      (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I)))
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop
      (𝓝 (charFun (Q : Measure E) t))) :
    ∃ c : ℕ → J → E, IsCenteredArray (fun n j => (μ n j).map (· + -c n j)) s atTop := by
  classical
  obtain ⟨W, hW0, hW⟩ := exists_bound_symmetrizedLaw hP h
  have hex : ∀ n j, ∃ c : E, ∫ y, ∫ x, levyWeight (x - y) ∂(μ n j) ∂(μ n j) ≤ 1 / 4 →
      centralMass ((μ n j).map (· + -c)) ≤
        10 * ∫ y, ∫ x, levyWeight (x - y) ∂(μ n j) ∂(μ n j) := by
    intro n j
    by_cases hq : ∫ y, ∫ x, levyWeight (x - y) ∂(μ n j) ∂(μ n j) ≤ 1 / 4
    · obtain ⟨c, hc⟩ := exists_center_centralMass_le (μ n j) hq
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose c hc using hex
  refine ⟨c, fun ε hε => ?_, 10 * W, by positivity, ?_⟩
  · filter_upwards [hnull (min (1 / 4) (ε / 10)) (by positivity)] with n hn j hj
    refine (hc n j ((hn j hj).trans (min_le_left _ _))).trans ?_
    linarith [(hn j hj).trans (min_le_right _ _)]
  · filter_upwards [hnull (1 / 4) (by norm_num), hW] with n hn h2
    refine (Finset.sum_le_sum fun j hj => hc n j (hn j hj)).trans ?_
    rw [← Finset.mul_sum]
    linarith

/-- **Limits of row sums have a triplet**, and the triplets of the approximating laws converge. -/
theorem IsCenteredArray.exists_triplet {μ : ℕ → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)]
    {s : ℕ → Finset J} {a : ℕ → E} {c : ℕ → J → E}
    (hcen : IsCenteredArray (fun n j => (μ n j).map (· + -c n j)) s atTop) {Q : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I))) atTop
      (𝓝 (charFun (Q : Measure E) t))) :
    ∃ b C ν, HasLevyTriplet (Q : Measure E) b C ν ∧
      TendstoLevyTriplet (arrayDrift μ c s a) (fun _ => 0)
        (fun n => ∑ j ∈ s n, (μ n j).map (· + -c n j)) atTop b C ν := by
  have hfin : ∀ n, IsFiniteMeasure (∑ j ∈ s n, (μ n j).map (· + -c n j)) := fun n =>
    isFiniteMeasure_rowSum (fun j => (μ n j).map (· + -c n j)) (s n)
  have hint : ∀ n, LevyIntegrable (∑ j ∈ s n, (μ n j).map (· + -c n j)) := fun n =>
    levyIntegrable_of_isFiniteMeasure _
  choose R hR using fun n => exists_charFun_eq_exp_levyExponent (arrayDrift μ c s a n) (C := 0)
    (fun _ => le_rfl) (hint n)
  have hRlim : ∀ t, Tendsto (fun n => charFun (R n : Measure E) t) atTop
      (𝓝 (charFun (Q : Measure E) t)) := by
    intro t
    have := (h t).sub (hcen.tendsto_sub_exp_levyExponent (a := a) t)
    rw [sub_zero] at this
    exact this.congr fun n => by rw [hR]; ring
  obtain ⟨b, C, ν, h1, h2, h3, h4, h5, h6⟩ := exists_triplet_of_tendsto hint
    (fun n t => le_rfl) (fun n s t => rfl) hR hRlim
  exact ⟨b, C, ν, ⟨⟨h3, h4, h1, h2⟩, inferInstance, h5⟩, h6⟩

/-- Row sums as laws. -/
theorem exists_law_rowSum (μ : J → Measure E) [∀ j, IsProbabilityMeasure (μ j)] (s : Finset J)
    (a : E) : ∃ P : ProbabilityMeasure E, ∀ t, charFun (P : Measure E) t =
      (∏ j ∈ s, charFun (μ j) t) * exp (-(⟪a, t⟫ * I)) := by
  classical
  have h1 : ∃ P : ProbabilityMeasure E, ∀ t, charFun (P : Measure E) t =
      ∏ j ∈ s, charFun (μ j) t := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨Measure.dirac 0, inferInstance⟩, fun t => by
        change charFun (Measure.dirac 0) t = _; simp⟩
    | insert j s hj ih =>
      obtain ⟨P, hP⟩ := ih
      obtain ⟨R, hR⟩ := exists_charFun_mul (P := ⟨μ j, inferInstance⟩) (Q := P)
      exact ⟨R, fun t => by rw [hR, hP, Finset.prod_insert hj]; rfl⟩
  obtain ⟨P, hP⟩ := h1
  refine ⟨⟨(P : Measure E).map (· + -a), inferInstance⟩, fun t => ?_⟩
  change charFun ((P : Measure E).map (· + -a)) t = _
  rw [charFun_shift, hP]

/-- **Every limit of sums over a symmetrically negligible array has a Lévy triplet.** -/
theorem exists_hasLevyTriplet_of_tendsto_prod [l.NeBot] [l.IsCountablyGenerated]
    (hnull : IsSymmetrizedNullArray μ s l) {Q : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I))) l
      (𝓝 (charFun (Q : Measure E) t))) :
    ∃ b C ν, HasLevyTriplet (Q : Measure E) b C ν := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hnull' : IsSymmetrizedNullArray (μ ∘ u) (s ∘ u) atTop := fun ε hε =>
    hu.eventually (hnull ε hε)
  have : ∀ n j, IsProbabilityMeasure ((μ ∘ u) n j) := fun n j =>
    inferInstanceAs (IsProbabilityMeasure (μ (u n) j))
  have h' : ∀ t, Tendsto (fun n => (∏ j ∈ (s ∘ u) n, charFun ((μ ∘ u) n j) t) *
      exp (-(⟪(a ∘ u) n, t⟫ * I))) atTop (𝓝 (charFun (Q : Measure E) t)) := fun t => (h t).comp hu
  choose P hP using fun n => exists_law_rowSum ((μ ∘ u) n) ((s ∘ u) n) ((a ∘ u) n)
  obtain ⟨c, hc⟩ := exists_isCenteredArray hnull' hP fun t => by simp_rw [hP]; exact h' t
  obtain ⟨b, C, ν, h1, -⟩ := hc.exists_triplet h'
  exact ⟨b, C, ν, h1⟩

/-- **The general limit theorem for null arrays**, in terms of characteristic functions. -/
theorem tendsto_prod_charFun_iff [l.IsCountablyGenerated] (hnull : IsNullArray μ s l)
    {Q : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E} (hQ : HasLevyTriplet Q b C ν) :
    (∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I))) l
      (𝓝 (charFun Q t))) ↔ ArrayLimitConditions μ s a l b C ν := by
  constructor
  · intro h
    -- it is enough to argue along sequences
    have key : ∀ u : ℕ → ι, Tendsto u atTop l →
        ArrayLimitConditions (μ ∘ u) (s ∘ u) (a ∘ u) atTop b C ν := by
      intro u hu
      have hnull' : IsNullArray (μ ∘ u) (s ∘ u) atTop := fun ε hε => hu.eventually (hnull ε hε)
      have : ∀ n j, IsProbabilityMeasure ((μ ∘ u) n j) := fun n j =>
        inferInstanceAs (IsProbabilityMeasure (μ (u n) j))
      have hQp := hQ.isProbabilityMeasure
      let Q' : ProbabilityMeasure E := ⟨Q, hQp⟩
      have h' : ∀ t, Tendsto (fun n => (∏ j ∈ (s ∘ u) n, charFun ((μ ∘ u) n j) t) *
          exp (-(⟪(a ∘ u) n, t⟫ * I))) atTop (𝓝 (charFun (Q' : Measure E) t)) :=
        fun t => (h t).comp hu
      choose P hP using fun n => exists_law_rowSum ((μ ∘ u) n) ((s ∘ u) n) ((a ∘ u) n)
      obtain ⟨c, hc⟩ := exists_isCenteredArray hnull'.isSymmetrizedNullArray hP fun t => by
        simp_rw [hP]; exact h' t
      obtain ⟨b₁, C₁, ν₁, h1, h2⟩ := hc.exists_triplet h'
      obtain ⟨rfl, rfl, rfl⟩ := hQ.unique h1
      refine (hc.tendstoLevyTriplet_iff (fun ε hε => ?_) hQ.levyIntegrable).1 h2
      -- the centers are small, since both the variables and the centered variables are
      set η := min (1 / 2) (ε ^ 2 / 4)
      have hη : 0 < η := by positivity
      filter_upwards [hnull'.integral_levyWeight_le (η / 8) (by positivity),
        hc.small (η / 8) (by positivity)] with n h3 h4 j hj
      have h5 : levyWeight (c n j) ≤ 2 * ∫ x, levyWeight x ∂((μ ∘ u) n j) +
          2 * ∫ x, levyWeight x ∂(((μ ∘ u) n j).map (· + -c n j)) := by
        rw [integral_shift _ _ continuous_levyWeight, ← integral_const_mul, ← integral_const_mul]
        have i1 := (integrable_levyWeight ((μ ∘ u) n j)).const_mul 2
        have i2 : Integrable (fun x : E => 2 * levyWeight (x + -c n j)) ((μ ∘ u) n j) :=
          (integrable_of_continuous_bounded ((μ ∘ u) n j) (c := 1) (by fun_prop) fun x => by
            rw [Real.norm_of_nonneg (levyWeight_nonneg _)]
            exact levyWeight_le_one _).const_mul 2
        rw [← integral_add i1 i2]
        have h6 := integral_mono (μ := (μ ∘ u) n j) (integrable_const (levyWeight (c n j)))
          (i1.fun_add i2) fun x => ?_
        · simpa using h6
        · have := levyWeight_add_le x (-(x + -c n j))
          rwa [levyWeight_neg, show x + -(x + -c n j) = c n j by abel] at this
      have h7 := h3 j hj
      have h8 := (integral_levyWeight_le_centralMass _).trans (h4 j hj)
      have h9 : levyWeight (c n j) ≤ η := by linarith
      have h10 : ‖c n j‖ ^ 2 ≤ η := by
        rcases le_total ‖c n j‖ 1 with h11 | h11
        · rwa [levyWeight_of_norm_le h11] at h9
        · rw [levyWeight_of_one_le h11] at h9
          linarith [min_le_left (1 / 2) (ε ^ 2 / 4)]
      refine le_of_sq_le_sq (h10.trans ((min_le_right _ _).trans ?_)) (le_of_lt hε)
      nlinarith [sq_nonneg ε]
    exact ⟨tendsto_of_seq_tendsto fun u hu => (key u hu).drift,
      fun t => tendsto_of_seq_tendsto fun u hu => (key u hu).cov t,
      fun f hf hc h0 => tendsto_of_seq_tendsto fun u hu => (key u hu).away f hf hc h0⟩
  · intro h t
    have hcen := hnull.isCenteredArray_clippedMean h.cov
    have htrip := (hcen.tendstoLevyTriplet_iff hnull.norm_clippedMean_le hQ.levyIntegrable).2 h
    have hfin : ∀ n, IsFiniteMeasure (∑ j ∈ s n, (μ n j).map (· + -clippedMean (μ n j))) := fun n =>
      isFiniteMeasure_rowSum (fun j => (μ n j).map (· + -clippedMean (μ n j))) (s n)
    have h1 := htrip.tendsto_levyExponent (fun n => levyIntegrable_of_isFiniteMeasure _)
      hQ.levyIntegrable (fun n t => le_rfl) t
    have h2 := (hcen.tendsto_sub_exp_levyExponent (a := a) t).add
      ((Complex.continuous_exp.tendsto _).comp h1)
    rw [zero_add, ← hQ.charFun_eq] at h2
    exact h2.congr fun n => by simp

end InfinitelyDivisible
