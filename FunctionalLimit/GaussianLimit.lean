/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.FunctionalBrownian

/-!
# Gaussian martingales built from independent Brownian motions

The limit in the functional central limit theorem for vectors is a Gaussian martingale. This file
constructs it from independent Brownian motions `W i` with continuous paths: for random clocks `C i` and
random vectors `a i`, the process `t ↦ ∑ᵢ W i (C i t) • a i` has, given the clocks and the vectors, the
variance process `Q t v = ∑ᵢ C i t * ⟪a i, v⟫ ^ 2`. With `C i t = t` and `a i` the columns of a square
root of a positive semidefinite matrix `Σ`, random or not, it is a Brownian motion with covariance
matrix `Σ`.

Mathlib defines Brownian motion and does not yet construct one, so the `W i` are arguments.

## Main definitions

* `timeChangedBrownianPath`: the path `t ↦ ∑ᵢ W i (C i t) • a i`.
* `timeChangedBrownianKernel`: the kernel `ω ↦ law of the path`, with the clocks and vectors at `ω`.
* `IsGaussianMartingaleLaw ν Q`: `ν` is the law of a continuous Gaussian martingale with the
  deterministic variance function `Q`.

## Main results

* `isGaussianMartingaleKernel_timeChangedBrownianKernel`: the variance process of `timeChangedBrownianKernel`.
* `isGaussianMartingaleLaw_map_timeChangedBrownianPath`: the case of deterministic clocks and vectors.
-/

open MeasureTheory ProbabilityTheory Filter Topology MartingaleLimit
open scoped NNReal InnerProductSpace

namespace FunctionalLimit

variable {Ω Ω' d E : Type*} [Fintype d] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'}
  {W : d → ℝ≥0 → Ω' → ℝ} {C : d → unitInterval → Ω → ℝ≥0} {a : d → Ω → E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit mΩ' [FiniteDimensional ℝ E] in
/-- The path `t ↦ ∑ᵢ W i (C i t ω) ω' • a i ω`. -/
noncomputable def timeChangedBrownianPath (hWc : ∀ i ω', Continuous fun t => W i t ω')
    (hCc : ∀ i ω, Continuous fun t => C i t ω) (a : d → Ω → E) (p : Ω × Ω') : C(unitInterval, E) :=
  ⟨fun t => ∑ i, W i (C i t p.1) p.2 • a i p.1, continuous_finsetSum _ fun i _ =>
    ((hWc i p.2).comp (hCc i p.1)).smul continuous_const⟩

omit mΩ' [FiniteDimensional ℝ E] in
@[simp]
theorem timeChangedBrownianPath_apply (hWc : ∀ i ω', Continuous fun t => W i t ω')
    (hCc : ∀ i ω, Continuous fun t => C i t ω) (p : Ω × Ω') (t : unitInterval) :
    timeChangedBrownianPath hWc hCc a p t = ∑ i, W i (C i t p.1) p.2 • a i p.1 := rfl

variable [MeasurableSpace E] [BorelSpace E]

section Kernel

variable {m₀ : MeasurableSpace Ω}

theorem measurable_timeChangedBrownianPath (hWm : ∀ i t, Measurable (W i t))
    (hWc : ∀ i ω', Continuous fun t => W i t ω') (hCm : ∀ i t, Measurable (C i t))
    (hCc : ∀ i ω, Continuous fun t => C i t ω) (ha : ∀ i, Measurable (a i)) :
    Measurable (timeChangedBrownianPath hWc hCc a) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  change Measurable fun p : Ω × Ω' => ∑ i, W i (C i t p.1) p.2 • a i p.1
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h1 : Measurable (Function.uncurry (W i)) :=
    measurable_uncurry_of_continuous_of_measurable (hWc i) (hWm i)
  exact (h1.comp (((hCm i t).comp measurable_fst).prodMk measurable_snd)).smul
    ((ha i).comp measurable_fst)

/-- The kernel `ω ↦ law of the path t ↦ ∑ᵢ W i (C i t ω) • a i ω`. -/
noncomputable def timeChangedBrownianKernel (P : Measure Ω') [IsProbabilityMeasure P]
    (hWm : ∀ i t, Measurable (W i t)) (hWc : ∀ i ω', Continuous fun t => W i t ω')
    (hCm : ∀ i t, Measurable (C i t)) (hCc : ∀ i ω, Continuous fun t => C i t ω)
    (ha : ∀ i, Measurable (a i)) : Kernel Ω C(unitInterval, E) where
  toFun ω := P.map fun ω' => timeChangedBrownianPath hWc hCc a (ω, ω')
  measurable' := by
    have h := measurable_timeChangedBrownianPath hWm hWc hCm hCc ha
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : ∀ ω, Measurable fun ω' => timeChangedBrownianPath hWc hCc a (ω, ω') := fun ω =>
      h.comp measurable_prodMk_left
    simp_rw [Measure.map_apply (h1 _) hs]
    exact measurable_measure_prodMk_left (h hs)

variable [IsProbabilityMeasure P]

theorem timeChangedBrownianKernel_apply (hWm : ∀ i t, Measurable (W i t))
    (hWc : ∀ i ω', Continuous fun t => W i t ω') (hCm : ∀ i t, Measurable (C i t))
    (hCc : ∀ i ω, Continuous fun t => C i t ω) (ha : ∀ i, Measurable (a i)) (ω : Ω) :
    timeChangedBrownianKernel P hWm hWc hCm hCc ha ω = P.map fun ω' => timeChangedBrownianPath hWc hCc a (ω, ω') := rfl

omit [IsProbabilityMeasure P] in
theorem measurable_timeChangedBrownianPath_mk (hWm : ∀ i t, Measurable (W i t))
    (hWc : ∀ i ω', Continuous fun t => W i t ω') (hCc : ∀ i ω, Continuous fun t => C i t ω) (ω : Ω) :
    Measurable fun ω' => timeChangedBrownianPath hWc hCc a (ω, ω') := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  change Measurable fun ω' => ∑ i, W i (C i t ω) ω' • a i ω
  exact Finset.measurable_fun_sum _ fun i _ => (hWm i _).smul_const _

instance (hWm : ∀ i t, Measurable (W i t)) (hWc : ∀ i ω', Continuous fun t => W i t ω')
    (hCm : ∀ i t, Measurable (C i t)) (hCc : ∀ i ω, Continuous fun t => C i t ω)
    (ha : ∀ i, Measurable (a i)) : IsMarkovKernel (timeChangedBrownianKernel P hWm hWc hCm hCc ha) :=
  ⟨fun ω => by
    rw [timeChangedBrownianKernel_apply]
    infer_instance⟩

end Kernel

/-- `ν` is the law of a continuous Gaussian martingale with variance function `Q`: its finite-dimensional
distributions are centered Gaussian, and the covariance of `⟪x s, v⟫` and `⟪x t, w⟫` is that of the
quadratic form `Q (min s t)`. -/
def IsGaussianMartingaleLaw (ν : Measure C(unitInterval, E)) (Q : unitInterval → E → ℝ) : Prop :=
  ∀ (N : Finset unitInterval) (v : N → E),
    ∫ x, Complex.exp ((∑ i : N, ⟪x i, v i⟫_ℝ : ℝ) * Complex.I) ∂ν =
      Complex.exp (-((∑ i : N, ∑ k : N,
        polarization (Q (min (i : unitInterval) k)) (v i) (v k) : ℝ) : ℂ) / 2)

variable [IsProbabilityMeasure P]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The characteristic function of the values of the path at finitely many times. -/
theorem integral_cexp_sum_timeChangedBrownianPath (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hWi : iIndepFun (fun i ω' t => W i t ω') P) (hWm : ∀ i t, Measurable (W i t))
    {N : Type*} [Fintype N] (s : d → N → ℝ≥0) (u : d → E) (v : N → E) :
    ∫ ω', Complex.exp ((∑ n, ⟪∑ i, W i (s i n) ω' • u i, v n⟫_ℝ : ℝ) * Complex.I) ∂P =
      Complex.exp (-((∑ n, ∑ k, ∑ i, ⟪u i, v n⟫_ℝ * ⟪u i, v k⟫_ℝ * min (s i n) (s i k) : ℝ) : ℂ) / 2) := by
  let g : d → (ℝ≥0 → ℝ) → ℂ := fun i x =>
    Complex.exp ((∑ n, ⟪u i, v n⟫_ℝ * x (s i n) : ℝ) * Complex.I)
  have hg : ∀ i, Measurable (g i) := fun i => by
    refine Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp ?_).mul_const _)
    exact Finset.measurable_fun_sum _ fun n _ => (measurable_pi_apply _).const_mul _
  have e1 : ∀ ω', Complex.exp ((∑ n, ⟪∑ i, W i (s i n) ω' • u i, v n⟫_ℝ : ℝ) * Complex.I) =
      ∏ i, g i fun t => W i t ω' := by
    intro ω'
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, Finset.sum_comm]
    simp only [sum_inner, real_inner_smul_left, mul_comm]
  have hWm' : ∀ i, Measurable fun ω' t => W i t ω' := fun i => Measurable.of_eval (hWm i)
  simp_rw [e1]
  have h1 := (hWi.comp g hg).integral_fun_prod_eq_prod_integral
    fun i => ((hg i).comp (hWm' i)).aestronglyMeasurable
  simp only [Function.comp_apply] at h1
  rw [h1]
  · simp only [g]
    simp_rw [integral_cexp_sum_brownian (hW _)]
    rw [← Complex.exp_sum]
    congr 1
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    congr 4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]

/-- For increasing deterministic clocks, the path is a Gaussian martingale with variance function
`∑ᵢ C i t * ⟪a i, v⟫ ^ 2`. -/
theorem isGaussianMartingaleLaw_map_timeChangedBrownianPath (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hWi : iIndepFun (fun i ω' t => W i t ω') P)
    (hWm : ∀ i t, Measurable (W i t)) (hWc : ∀ i ω', Continuous fun t => W i t ω')
    (hCc : ∀ i ω, Continuous fun t => C i t ω) {ω : Ω} (hω : ∀ i, Monotone fun t => C i t ω) :
    IsGaussianMartingaleLaw (P.map fun ω' => timeChangedBrownianPath hWc hCc a (ω, ω'))
      fun t v => ∑ i, C i t ω * ⟪a i ω, v⟫_ℝ ^ 2 := by
  intro N v
  rw [integral_map (measurable_timeChangedBrownianPath_mk hWm hWc hCc ω).aemeasurable]
  · have h := integral_cexp_sum_timeChangedBrownianPath hW hWi hWm (fun i (n : N) => C i n ω) (fun i => a i ω) v
    have e1 : ∀ n k : N, polarization (fun w => ∑ i, (C i (min (n : unitInterval) k) ω : ℝ) *
        ⟪a i ω, w⟫_ℝ ^ 2) (v n) (v k) =
        ∑ i, ⟪a i ω, v n⟫_ℝ * ⟪a i ω, v k⟫_ℝ * ((min (C i n ω) (C i k ω) : ℝ≥0) : ℝ) := by
      intro n k
      simp only [polarization, ← Finset.sum_sub_distrib, inner_add_right, inner_sub_right, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hω i).map_min]
      ring
    simp only [e1]
    exact h
  · have : Continuous fun x : C(unitInterval, E) =>
        Complex.exp ((∑ i : N, ⟪x i, v i⟫_ℝ : ℝ) * Complex.I) := by
      have h : ∀ i : N, Continuous fun x : C(unitInterval, E) => x i := fun i =>
        continuous_eval_const (i : unitInterval)
      fun_prop
    exact this.measurable.aestronglyMeasurable

/-- The kernel `timeChangedBrownianKernel` is that of the Gaussian martingale with the random variance process
`∑ᵢ C i t * ⟪a i, v⟫ ^ 2`. -/
theorem isGaussianMartingaleKernel_timeChangedBrownianKernel {m₀ mΩ : MeasurableSpace Ω} {μ : Measure[mΩ] Ω}
    (hW : ∀ i, IsPreBrownianReal (W i) P) (hWi : iIndepFun (fun i ω' t => W i t ω') P)
    (hWm : ∀ i t, Measurable (W i t)) (hWc : ∀ i ω', Continuous fun t => W i t ω')
    (hCm : ∀ i t, Measurable[m₀] (C i t)) (hCc : ∀ i ω, Continuous fun t => C i t ω)
    (ha : ∀ i, Measurable[m₀] (a i)) (hC : ∀ᵐ ω ∂μ, ∀ i, Monotone fun t => C i t ω) :
    IsGaussianMartingaleKernel μ (timeChangedBrownianKernel P hWm hWc hCm hCc ha)
      fun t v ω => ∑ i, C i t ω * ⟪a i ω, v⟫_ℝ ^ 2 := by
  intro N v
  filter_upwards [hC] with ω hω
  exact isGaussianMartingaleLaw_map_timeChangedBrownianPath hW hWi hWm hWc hCc hω N v

end FunctionalLimit
