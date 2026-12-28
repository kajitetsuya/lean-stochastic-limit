/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Strassen's ball and cluster sets of paths

Strassen's ball `K` consists of the functions `x t = ∫_0^t h` on `[0, 1]` with `∫ h ² ≤ 1`. It is
the unit ball of the Cameron–Martin space of Brownian motion, and it is the set of limit points in
the functional law of the iterated logarithm.

This file has no probability. For a polynomial `p`, the pairing `p(1) x(1) - ∫ p' x` is continuous
in `x` for the uniform norm, and equals `∫ p h` if `x t = ∫_0^t h`. It is used to recognize `K`: a
path with `x 0 = 0` is in `K` if and only if its pairing with `p` is at most `(∫ p²)^{1/2}` for
every `p`.

## Main statements

* `mem_strassenBall_iff_polyPairing_le`: the dual description of the ball.
* `isCompact_strassenBall`: the ball is compact.
* `exists_polynomial_near_of_mem_strassenBall`: the unit sphere is uniformly dense in the ball.
* `isCompact_closure_and_mapClusterPt_iff`: a sequence of paths is relatively compact with cluster
  set `K` if it is asymptotically equicontinuous and the limsup of its pairing with every rational
  polynomial `p` is `(∫ p²)^{1/2}`.

## References

* V. Strassen (1964), *An invariance principle for the law of the iterated logarithm*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 3.
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped unitInterval ENNReal

namespace MartingaleLimit

/-- **Strassen's ball**: the functions `x t = ∫_0^t h` on `[0, 1]` with `∫ h ² ≤ 1`. -/
def strassenBall : Set C(I, ℝ) :=
  {x | ∃ h : I → ℝ, MemLp h 2 ∧ ∫ s, h s ^ 2 ≤ 1 ∧ ∀ t, x t = ∫ s in Iic t, h s}

/-- The pairing `∫ p dx = p(1) x(1) - ∫ p' x` of a polynomial and a path with `x 0 = 0`. -/
noncomputable def polyPairing (p : ℝ[X]) (x : C(I, ℝ)) : ℝ :=
  p.eval 1 * x 1 - ∫ t : I, p.derivative.eval (t : ℝ) * x t

/-- The norm of `p` in `L²[0, 1]`. -/
noncomputable def polyL2Norm (p : ℝ[X]) : ℝ := √(∫ t : I, p.eval (t : ℝ) ^ 2)

theorem polyL2Norm_nonneg (p : ℝ[X]) : 0 ≤ polyL2Norm p := Real.sqrt_nonneg _

private theorem continuous_evalI (p : ℝ[X]) : Continuous fun t : I => p.eval (t : ℝ) :=
  p.continuous.comp continuous_subtypeVal

private instance : (volume : Measure I).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x, hx⟩ h0 => ?_⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
  have hx0 := x.2.1
  have hx1 := x.2.2
  let a : I := ⟨max 0 (x - ε / 2), le_max_left _ _, max_le zero_le_one (by linarith)⟩
  let b : I := ⟨min 1 (x + ε / 2), le_min zero_le_one (by linarith), min_le_left _ _⟩
  have hab : (0 : ℝ) < b - a := by
    simp only [a, b, sub_pos]
    rw [lt_min_iff, max_lt_iff, max_lt_iff]
    exact ⟨⟨one_pos, by linarith⟩, by linarith, by linarith⟩
  have hsub : Icc a b ⊆ U := fun t ⟨h1, h2⟩ => hεU (by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h3 : (x : ℝ) - ε / 2 ≤ t := (le_max_right _ _).trans (show (a : ℝ) ≤ t from h1)
    have h4 : (t : ℝ) ≤ x + ε / 2 := (show (t : ℝ) ≤ b from h2).trans (min_le_right _ _)
    constructor <;> linarith)
  have h1 := measure_mono_null hsub h0
  rw [unitInterval.volume_Icc, ENNReal.ofReal_eq_zero] at h1
  linarith

private theorem integrable_of_cont {f : I → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem memLp_of_cont {f : I → ℝ} (hf : Continuous f) : MemLp f 2 :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- `∫_s^1 p' = p 1 - p s`. -/
theorem setIntegral_derivative (p : ℝ[X]) (s : I) :
    ∫ t in Ici s, p.derivative.eval (t : ℝ) = p.eval 1 - p.eval (s : ℝ) := by
  have h1 : (Ici s : Set I) = Subtype.val ⁻¹' (Icc (s : ℝ) 1) := by
    ext t; simpa using fun _ => t.2.2
  rw [h1, unitInterval.measurePreserving_subtypeVal.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_subtypeVal (fun t => p.derivative.eval t),
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc_left s.2.1), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le s.2.2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Polynomial.hasDerivAt p x)
    (p.derivative.continuous.intervalIntegrable _ _)

/-- Integration by parts. -/
theorem polyPairing_eq_integral {x : C(I, ℝ)} {h : I → ℝ} (hh : Integrable h)
    (hx : ∀ t, x t = ∫ s in Iic t, h s) (p : ℝ[X]) :
    polyPairing p x = ∫ s : I, p.eval (s : ℝ) * h s := by
  have hx1 : x 1 = ∫ s, h s := by
    rw [hx, show (Iic (1 : I)) = univ from eq_univ_of_forall fun t => unitInterval.le_one', setIntegral_univ]
  have hp : Integrable fun t : I => p.derivative.eval (t : ℝ) :=
    integrable_of_cont (continuous_evalI _)
  set S : Set (I × I) := {z | z.2 ≤ z.1} with hS
  have hSm : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hi : Integrable (S.indicator fun z : I × I => p.derivative.eval (z.1 : ℝ) * h z.2)
      (volume.prod volume) := (hp.mul_prod hh).indicator hSm
  have h1 : ∫ t : I, p.derivative.eval (t : ℝ) * x t =
      ∫ s : I, (p.eval 1 - p.eval (s : ℝ)) * h s := by
    calc _ = ∫ t : I, ∫ s : I, S.indicator
          (fun z : I × I => p.derivative.eval (z.1 : ℝ) * h z.2) (t, s) := by
          refine integral_congr_ae (ae_of_all _ fun t => ?_)
          simp only
          rw [hx, ← integral_const_mul, ← integral_indicator measurableSet_Iic]
          rfl
      _ = ∫ s : I, ∫ t : I, S.indicator
          (fun z : I × I => p.derivative.eval (z.1 : ℝ) * h z.2) (t, s) := integral_integral_swap hi
      _ = _ := by
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          simp only
          rw [← setIntegral_derivative, ← integral_mul_const, ← integral_indicator measurableSet_Ici]
          rfl
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_evalI p).continuousOn
  have hph : Integrable fun s : I => p.eval (s : ℝ) * h s :=
    hh.bdd_mul (continuous_evalI p).aestronglyMeasurable (ae_of_all _ fun s => hC s (mem_univ s))
  rw [polyPairing, h1, hx1, ← integral_const_mul, ← integral_sub (hh.const_mul _)]
  · refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only; ring
  · simp_rw [sub_mul]
    exact (hh.const_mul _).sub hph

theorem continuous_polyPairing (p : ℝ[X]) : Continuous (polyPairing p) := by
  unfold polyPairing
  refine Continuous.sub (continuous_const.mul (continuous_eval_const (1 : I))) ?_
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_evalI p.derivative).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_univ _))
  refine continuousAt_of_dominated (bound := fun _ => C * (‖x‖ + 1)) (Eventually.of_forall fun y =>
    ((continuous_evalI _).mul y.continuous).aestronglyMeasurable) ?_ (integrable_const _)
    (ae_of_all _ fun t => (continuous_const.mul (continuous_eval_const t)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  refine ae_of_all _ fun t => ?_
  rw [norm_mul]
  refine mul_le_mul (hC t (mem_univ t)) ((y.norm_coe_le_norm t).trans ?_) (norm_nonneg _) hC0
  have := norm_le_norm_add_norm_sub' y x
  rw [mem_ball_iff_norm] at hy
  linarith

theorem polyPairing_sub (p : ℝ[X]) (x y : C(I, ℝ)) : polyPairing p (x - y) = polyPairing p x - polyPairing p y := by
  have h : ∀ z : C(I, ℝ), Integrable fun t : I => p.derivative.eval (t : ℝ) * z t := fun z =>
    integrable_of_cont ((continuous_evalI _).mul z.continuous)
  simp only [polyPairing, sub_apply, mul_sub]
  rw [integral_sub (h x) (h y)]
  ring

theorem abs_polyPairing_sub_le {p q : ℝ[X]} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t : I, |p.eval (t : ℝ) - q.eval (t : ℝ)| ≤ ε)
    (h' : ∀ t : I, |p.derivative.eval (t : ℝ) - q.derivative.eval (t : ℝ)| ≤ ε) (x : C(I, ℝ)) :
    |polyPairing p x - polyPairing q x| ≤ 2 * ε * ‖x‖ := by
  have hi : ∀ p : ℝ[X], Integrable fun t : I => p.derivative.eval (t : ℝ) * x t := fun p =>
    integrable_of_cont ((continuous_evalI _).mul x.continuous)
  have e : polyPairing p x - polyPairing q x = (p.eval 1 - q.eval 1) * x 1 -
      ∫ t : I, (p.derivative.eval (t : ℝ) - q.derivative.eval (t : ℝ)) * x t := by
    simp only [polyPairing, sub_mul]
    rw [integral_sub (hi p) (hi q)]
    ring
  have h1 : |(p.eval 1 - q.eval 1) * x 1| ≤ ε * ‖x‖ := by
    rw [abs_mul]
    exact mul_le_mul (h 1) (x.norm_coe_le_norm 1) (abs_nonneg _) hε
  have h2 : |∫ t : I, (p.derivative.eval (t : ℝ) - q.derivative.eval (t : ℝ)) * x t| ≤ ε * ‖x‖ := by
    refine (norm_integral_le_of_norm_le_const (μ := (volume : Measure I)) (f := fun t : I =>
      (p.derivative.eval (t : ℝ) - q.derivative.eval (t : ℝ)) * x t) (C := ε * ‖x‖)
      (ae_of_all _ fun t => ?_)).trans
      (le_of_eq (by rw [probReal_univ (μ := (volume : Measure I)), mul_one]))
    rw [norm_mul]
    exact mul_le_mul (h' t) (x.norm_coe_le_norm t) (norm_nonneg _) hε
  rw [e]
  linarith [abs_sub ((p.eval 1 - q.eval 1) * x 1)
    (∫ t : I, (p.derivative.eval (t : ℝ) - q.derivative.eval (t : ℝ)) * x t)]

/-! ### The Hilbert space `L²[0, 1]` -/

/-- Polynomials as elements of `L²[0, 1]`. -/
private noncomputable def polyLp : ℝ[X] →ₗ[ℝ] Lp ℝ 2 (volume : Measure I) :=
  (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure I) ℝ).toLinearMap ∘ₗ
    (Polynomial.toContinuousMapOnAlgHom I).toLinearMap

private theorem polyLp_ae (p : ℝ[X]) : polyLp p =ᵐ[volume] fun t : I => p.eval (t : ℝ) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) volume (Polynomial.toContinuousMapOnAlgHom I p)

private theorem denseRange_poly : DenseRange (Polynomial.toContinuousMapOnAlgHom (R := ℝ) I) := by
  have h := polynomialFunctions_closure_eq_top 0 1
  rw [denseRange_iff_closure_range]
  have h2 := congrArg (fun S : Subalgebra ℝ C(I, ℝ) => (S : Set C(I, ℝ))) h
  simpa [polynomialFunctions] using h2

private theorem denseRange_polyLp : DenseRange polyLp :=
  (ContinuousMap.toLp_denseRange ℝ (volume : Measure I) ℝ (by norm_num)).comp denseRange_poly
    (ContinuousMap.toLp (E := ℝ) 2 (volume : Measure I) ℝ).continuous

private theorem norm_sq_Lp (f : Lp ℝ 2 (volume : Measure I)) : ‖f‖ ^ 2 = ∫ t, f t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp [sq]

private theorem norm_polyLp (p : ℝ[X]) : ‖polyLp p‖ = polyL2Norm p := by
  rw [polyL2Norm, ← Real.sqrt_sq (norm_nonneg (polyLp p)), norm_sq_Lp]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [polyLp_ae p] with t ht
  rw [ht]

private theorem inner_polyLp (p : ℝ[X]) (f : Lp ℝ 2 (volume : Measure I)) :
    inner ℝ (polyLp p) f = ∫ t : I, p.eval (t : ℝ) * f t := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [polyLp_ae p] with t ht
  simp [ht, mul_comm]

/-- The path `t ↦ ∫_0^t h`. -/
noncomputable def primitivePath (h : I → ℝ) (hh : MemLp h 2) : C(I, ℝ) where
  toFun t := ∫ s in Iic t, h s
  continuous_toFun := by
    have hi : Integrable h := hh.integrable one_le_two
    have e : (fun t : I => ∫ s in Iic t, h s) = fun t => ∫ s, (Iic t).indicator h s :=
      funext fun t => (integral_indicator measurableSet_Iic).symm
    rw [e]
    refine continuous_iff_continuousAt.2 fun t => continuousAt_of_dominated
      (bound := fun s => ‖h s‖) (Eventually.of_forall fun u =>
        (hi.indicator measurableSet_Iic).aestronglyMeasurable)
      (Eventually.of_forall fun u => ae_of_all _ fun s => norm_indicator_le_norm_self _ _)
      hi.norm ?_
    have hne : ∀ᵐ s : I, s ≠ t := by simp [ae_iff]
    filter_upwards [hne] with s hs
    rcases lt_or_gt_of_ne hs with h1 | h1
    · refine (continuousAt_const (y := h s)).congr ?_
      filter_upwards [Ioi_mem_nhds h1] with u hu
      exact (indicator_of_mem (mem_Iic.2 (le_of_lt (mem_Ioi.1 hu))) h).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds h1] with u hu
      exact (indicator_of_notMem (fun h' => absurd (mem_Iic.1 h') (not_le_of_gt (mem_Iio.1 hu))) h).symm

theorem primitivePath_apply (h : I → ℝ) (hh : MemLp h 2) (t : I) :
    primitivePath h hh t = ∫ s in Iic t, h s := rfl

theorem setIntegral_Iic_zero (h : I → ℝ) : ∫ s in Iic (0 : I), h s = 0 := by
  have : (volume : Measure I) (Iic 0) = 0 := by simp [unitInterval.volume_Iic]
  rw [Measure.restrict_eq_zero.2 this, integral_zero_measure]

/-- The Cauchy–Schwarz inequality on an interval. -/
theorem abs_setIntegral_le {h : I → ℝ} (hh : MemLp h 2) {A : Set I} (hA : MeasurableSet A) :
    |∫ s in A, h s| ≤ √(volume.real A) * √(∫ s, h s ^ 2) := by
  have h1 : MemLp (A.indicator fun _ => (1 : ℝ)) 2 (volume : Measure I) :=
    (memLp_const 1).indicator hA.nullMeasurableSet
  have e : ∫ s in A, h s = inner ℝ (h1.toLp _) (hh.toLp _) := by
    rw [L2.inner_def, ← integral_indicator hA]
    refine integral_congr_ae ?_
    filter_upwards [h1.coeFn_toLp, hh.coeFn_toLp] with s h2 h3
    rw [h2, h3]
    by_cases hs : s ∈ A <;> simp [hs]
  rw [e]
  refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
  congr 1
  · rw [← Real.sqrt_sq (norm_nonneg (h1.toLp _)), norm_sq_Lp]
    congr 1
    have : ∀ᵐ s, (h1.toLp _ : I → ℝ) s ^ 2 = A.indicator (fun _ => (1 : ℝ)) s := by
      filter_upwards [h1.coeFn_toLp] with s h2
      rw [h2]
      by_cases hs : s ∈ A <;> simp [hs]
    rw [integral_congr_ae this, integral_indicator hA]
    simp [Measure.real]
  · rw [← Real.sqrt_sq (norm_nonneg (hh.toLp _)), norm_sq_Lp]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp] with s h2
    rw [h2]

/-- **The dual description of Strassen's ball.** -/
theorem mem_strassenBall_iff_polyPairing_le {x : C(I, ℝ)} :
    x ∈ strassenBall ↔ x 0 = 0 ∧ ∀ p : ℝ[X], polyPairing p x ≤ polyL2Norm p := by
  constructor
  · rintro ⟨h, hh, h1, hx⟩
    refine ⟨by rw [hx, setIntegral_Iic_zero], fun p => ?_⟩
    rw [polyPairing_eq_integral (hh.integrable one_le_two) hx]
    have e : ∫ s : I, p.eval (s : ℝ) * h s = inner ℝ (polyLp p) (hh.toLp h) := by
      rw [inner_polyLp]
      refine integral_congr_ae ?_
      filter_upwards [hh.coeFn_toLp] with s hs
      rw [hs]
    rw [e]
    have h2 : ‖hh.toLp h‖ ≤ 1 := by
      refine le_of_sq_le_sq ?_ zero_le_one
      rw [norm_sq_Lp, one_pow]
      refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
      filter_upwards [hh.coeFn_toLp] with s hs
      rw [hs]
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_polyLp]
    exact mul_le_of_le_one_right (polyL2Norm_nonneg p) h2
  · rintro ⟨hx0, hx⟩
    -- the pairing extends to a bounded functional on `L²`
    have hadd : ∀ p q : ℝ[X], polyPairing (p + q) x = polyPairing p x + polyPairing q x := fun p q => by
      have hi : ∀ p : ℝ[X], Integrable fun t : I => p.derivative.eval (t : ℝ) * x t := fun p =>
        integrable_of_cont ((continuous_evalI _).mul x.continuous)
      simp only [polyPairing, derivative_add, eval_add, add_mul]
      rw [integral_add (hi p) (hi q)]
      ring
    have hsmul : ∀ (c : ℝ) (p : ℝ[X]), polyPairing (c • p) x = c * polyPairing p x := fun c p => by
      simp only [polyPairing, derivative_smul, eval_smul, smul_eq_mul, mul_assoc]
      rw [integral_const_mul]
      ring
    let f : ℝ[X] →ₗ[ℝ] ℝ :=
      { toFun := fun p => polyPairing p x
        map_add' := hadd
        map_smul' := hsmul }
    have hf : ∀ p, ‖f p‖ ≤ 1 * ‖polyLp p‖ := fun p => by
      rw [one_mul, norm_polyLp, Real.norm_eq_abs]
      refine abs_le.2 ⟨?_, hx p⟩
      have h1 := hx ((-1 : ℝ) • p)
      rw [hsmul] at h1
      have h2 : polyL2Norm ((-1 : ℝ) • p) = polyL2Norm p := by simp [polyL2Norm]
      rw [h2] at h1
      change -polyL2Norm p ≤ polyPairing p x
      linarith
    set F := f.extendOfNorm polyLp with hF
    have hFp : ∀ p, F (polyLp p) = polyPairing p x := fun p =>
      LinearMap.extendOfNorm_eq denseRange_polyLp ⟨1, hf⟩ p
    have hFn : ‖F‖ ≤ 1 := F.opNorm_le_bound zero_le_one fun y =>
      LinearMap.norm_extendOfNorm_apply_le denseRange_polyLp 1 hf y
    set h := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure I))).symm F with hh
    have hinner : ∀ p, ∫ t : I, p.eval (t : ℝ) * h t = polyPairing p x := fun p => by
      rw [← inner_polyLp, real_inner_comm, hh, InnerProductSpace.toDual_symm_apply, hFp]
    have hm : MemLp h 2 (volume : Measure I) := Lp.memLp h
    refine ⟨h, hm, ?_, ?_⟩
    · rw [← norm_sq_Lp, hh, LinearIsometryEquiv.norm_map]
      exact pow_le_one₀ (norm_nonneg _) hFn
    · set z := x - primitivePath h hm with hz
      have hz1 : ∀ p, polyPairing p z = 0 := fun p => by
        rw [hz, polyPairing_sub, polyPairing_eq_integral (x := primitivePath h hm) (hm.integrable one_le_two)
          (fun _ => rfl), hinner, sub_self]
      have hz2 : z 1 = 0 := by simpa [polyPairing] using hz1 1
      have hz3 : ∀ p : ℝ[X], ∫ t : I, p.eval (t : ℝ) * z t = 0 := fun p => by
        obtain ⟨q, hq⟩ : ∃ q : ℝ[X], q.derivative = p := by
          induction p using Polynomial.induction_on' with
          | add p q hp hq =>
            obtain ⟨a, rfl⟩ := hp
            obtain ⟨b, rfl⟩ := hq
            exact ⟨a + b, derivative_add⟩
          | monomial n a =>
            refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
            rw [derivative_monomial, Nat.add_sub_cancel]
            congr 1
            push_cast
            field_simp
        have := hz1 q
        rwa [polyPairing, hz2, mul_zero, zero_sub, neg_eq_zero, hq] at this
      have hz4 : (memLp_of_cont z.continuous).toLp z = 0 := by
        refine denseRange_polyLp.eq_zero_of_inner_right ℝ ?_
        intro p
        rw [inner_polyLp, ← hz3 p]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_of_cont z.continuous).coeFn_toLp] with t ht
        rw [ht]
      have hz5 : (z : I → ℝ) =ᵐ[volume] fun _ => 0 := by
        rw [Lp.eq_zero_iff_ae_eq_zero] at hz4
        exact (memLp_of_cont z.continuous).coeFn_toLp.symm.trans hz4
      have hz6 := Continuous.ae_eq_iff_eq volume z.continuous continuous_const |>.1 hz5
      intro t
      have := congrFun hz6 t
      rw [hz, sub_apply, primitivePath_apply] at this
      linarith

/-- Paths in the ball are Hölder continuous of order `1/2`. -/
theorem abs_sub_le_of_mem_strassenBall {x : C(I, ℝ)} (hx : x ∈ strassenBall) (s t : I) :
    |x s - x t| ≤ √|(s : ℝ) - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm (x s), abs_sub_comm (s : ℝ)]
    exact this t s (le_of_not_ge hst)
  obtain ⟨h, hh, h1, hx⟩ := hx
  have hi : Integrable h := hh.integrable one_le_two
  have e : x s - x t = -∫ u in Ioc s t, h u := by
    rw [hx, hx, ← Iic_union_Ioc_eq_Iic hst, setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hi.integrableOn hi.integrableOn]
    ring
  have hst' : (s : ℝ) ≤ t := hst
  rw [e, abs_neg]
  refine (abs_setIntegral_le hh measurableSet_Ioc).trans ?_
  have h2 : √(∫ s, h s ^ 2) ≤ 1 := Real.sqrt_le_one.2 h1
  rw [Measure.real, unitInterval.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    abs_sub_comm, abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h2

theorem isClosed_strassenBall : IsClosed strassenBall := by
  have e : strassenBall = {x | x 0 = 0} ∩ ⋂ p : ℝ[X], {x | polyPairing p x ≤ polyL2Norm p} := by
    ext x
    simp [mem_strassenBall_iff_polyPairing_le]
  rw [e]
  exact (isClosed_eq (continuous_eval_const _) continuous_const).inter
    (isClosed_iInter fun p => isClosed_le (continuous_polyPairing p) continuous_const)

/-- A set of paths that start at zero and have a common modulus of continuity is relatively
compact. -/
theorem isCompact_closure_of_modulus {A : Set C(I, ℝ)} (h0 : ∀ x ∈ A, x 0 = 0)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, ∀ s t : I, |(s : ℝ) - t| ≤ δ → |x s - x t| ≤ ε) :
    IsCompact (closure A) := by
  obtain ⟨δ, hδ, h1⟩ := h 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : 0 < 1 / δ).trans hm
  have hb : ∀ x ∈ A, ∀ t : I, |x t| ≤ m := fun x hx t => by
    have h2 : ∀ i : ℕ, i ≤ m → ∀ hi : (i : ℝ) / m * t ∈ I, |x ⟨i / m * t, hi⟩| ≤ i := by
      intro i
      induction i with
      | zero =>
        intro _ hi
        have : (⟨((0 : ℕ) : ℝ) / m * t, hi⟩ : I) = 0 := by ext; simp
        rw [this, h0 x hx]; simp
      | succ i ih =>
        intro hi hi'
        have h3 : (i : ℝ) / m * t ∈ I := by
          refine ⟨mul_nonneg (by positivity) t.2.1, le_trans ?_ hi'.2⟩
          refine mul_le_mul_of_nonneg_right ?_ t.2.1
          gcongr
          simp
        have h4 := ih (by omega) h3
        have h5 := h1 x hx ⟨_, hi'⟩ ⟨_, h3⟩ (by
          simp only
          rw [← sub_mul, ← sub_div]
          push_cast
          rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by positivity) t.2.1)]
          refine (mul_le_of_le_one_right (by positivity) t.2.2).trans ?_
          rw [div_le_iff₀ hm0]
          rw [div_lt_iff₀ hδ] at hm
          linarith)
        have h6 := abs_add_le (x ⟨_, hi'⟩ - x ⟨_, h3⟩) (x ⟨_, h3⟩)
        rw [sub_add_cancel] at h6
        push_cast
        push_cast at h5 h6 ⊢
        linarith
    have h3 : (⟨(m : ℝ) / m * t, by rw [div_self hm0.ne', one_mul]; exact t.2⟩ : I) = t := by
      ext; simp only; rw [div_self hm0.ne', one_mul]
    have := h2 m le_rfl (by rw [div_self hm0.ne', one_mul]; exact t.2)
    rwa [h3] at this
  set Φ := ContinuousMap.equivBoundedOfCompact I ℝ with hΦ
  have hc : IsCompact (closure (Φ '' A)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-(m : ℝ)) m) isCompact_Icc _ ?_ ?_
    · rintro _ t ⟨x, hx, rfl⟩
      exact abs_le.1 (hb x hx t)
    · refine fun s => Metric.equicontinuousAt_iff.2 fun ε hε => ?_
      obtain ⟨δ', hδ', h2⟩ := h (ε / 2) (by linarith)
      refine ⟨δ', hδ', fun t ht => ?_⟩
      rintro ⟨_, x, hx, rfl⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at ht
      exact lt_of_le_of_lt (h2 x hx s t ht.le) (by linarith)
  have hiso := (ContinuousMap.isometryEquivBoundedOfCompact I ℝ).toHomeomorph
  have e : closure A = Φ ⁻¹' closure (Φ '' A) := by
    have h2 := (ContinuousMap.isometryEquivBoundedOfCompact I ℝ).toHomeomorph.preimage_closure
      (Φ '' A)
    have h3 : (ContinuousMap.isometryEquivBoundedOfCompact I ℝ).toHomeomorph ⁻¹' (Φ '' A) = A :=
      Φ.injective.preimage_image A
    rw [h3] at h2
    exact h2.symm
  rw [e]
  exact ((ContinuousMap.isometryEquivBoundedOfCompact I ℝ).toHomeomorph.isCompact_preimage).2 hc

/-- **Strassen's ball is compact.** -/
theorem isCompact_strassenBall : IsCompact strassenBall := by
  rw [← isClosed_strassenBall.closure_eq]
  refine isCompact_closure_of_modulus (fun x hx => (mem_strassenBall_iff_polyPairing_le.1 hx).1)
    fun ε hε => ⟨ε ^ 2, by positivity, fun x hx s t hst => ?_⟩
  exact (abs_sub_le_of_mem_strassenBall hx s t).trans (Real.sqrt_le_iff.2 ⟨hε.le, hst⟩)

/-! ### The unit sphere is dense -/

theorem memLp_eval (p : ℝ[X]) : MemLp (fun t : I => p.eval (t : ℝ)) 2 :=
  memLp_of_cont (continuous_evalI p)

/-- The path `t ↦ ∫_0^t p`. -/
noncomputable def polyPath (p : ℝ[X]) : C(I, ℝ) := primitivePath _ (memLp_eval p)

private theorem polyL2Norm_sq (p : ℝ[X]) : polyL2Norm p ^ 2 = ∫ t : I, p.eval (t : ℝ) ^ 2 :=
  Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem polyPath_mem {p : ℝ[X]} (hp : polyL2Norm p ≤ 1) : polyPath p ∈ strassenBall :=
  ⟨_, memLp_eval p, by rw [← polyL2Norm_sq]; exact pow_le_one₀ (polyL2Norm_nonneg p) hp, fun _ => rfl⟩

/-- Integrals over initial segments of the unit interval as interval integrals. -/
theorem setIntegral_Iic_eq_intervalIntegral (f : ℝ → ℝ) (t : I) :
    ∫ s in Iic t, f (s : ℝ) = ∫ s in (0 : ℝ)..t, f s := by
  have h1 : (Iic t : Set I) = Subtype.val ⁻¹' (Icc 0 (t : ℝ)) := by
    ext s; simpa using fun _ => s.2.1
  rw [h1, unitInterval.measurePreserving_subtypeVal.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_subtypeVal f, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.2 (Icc_subset_Icc_right t.2.2), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le t.2.1]

/-- A polynomial of norm one whose primitive is uniformly small: `√(2 n + 1) t ^ n`. -/
private theorem exists_oscillating {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℝ[X], polyL2Norm q = 1 ∧ ∀ t, |polyPath q t| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε ^ 2)
  have hc : (0 : ℝ) ≤ 2 * n + 1 := by positivity
  refine ⟨monomial n √(2 * n + 1), ?_, fun t => ?_⟩
  · rw [polyL2Norm, Real.sqrt_eq_one]
    have h1 := setIntegral_Iic_eq_intervalIntegral (fun s => (2 * n + 1 : ℝ) * s ^ (2 * n)) 1
    rw [show Iic (1 : I) = univ from eq_univ_of_forall fun t => unitInterval.le_one',
      setIntegral_univ] at h1
    calc _ = ∫ s : I, (2 * n + 1 : ℝ) * (s : ℝ) ^ (2 * n) := by
          refine integral_congr_ae (ae_of_all _ fun s => ?_)
          simp only [eval_monomial]
          rw [mul_pow, Real.sq_sqrt hc, ← pow_mul, mul_comm n]
      _ = 1 := by
          rw [h1, intervalIntegral.integral_const_mul, integral_pow]
          push_cast
          simp only [one_pow]
          rw [zero_pow (by omega)]
          field_simp
          ring
  · have h1 : polyPath (monomial n √(2 * n + 1)) t = √(2 * n + 1) * (t : ℝ) ^ (n + 1) / (n + 1) := by
      change ∫ s in Iic t, (monomial n √(2 * n + 1)).eval (s : ℝ) = _
      rw [setIntegral_Iic_eq_intervalIntegral (fun s => (monomial n √(2 * n + 1)).eval s)]
      simp only [eval_monomial]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp; ring
    have ht0 : 0 ≤ (t : ℝ) ^ (n + 1) := pow_nonneg t.2.1 _
    have ht1 : (t : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ t.2.1 t.2.2
    rw [h1, abs_of_nonneg (by positivity)]
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_of_le_one_right (Real.sqrt_nonneg _) ht1).trans ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hn
    have hn0 : (0 : ℝ) ≤ n := by positivity
    nlinarith [mul_nonneg hn0 (sq_nonneg ε), mul_nonneg (mul_nonneg hn0 hn0) (sq_nonneg ε)]

private theorem polyL2Norm_add_smul_sq (p q : ℝ[X]) (a : ℝ) :
    polyL2Norm (p + a • q) = ‖polyLp p + a • polyLp q‖ := by
  rw [← norm_polyLp, map_add, map_smul]

/-- **The unit sphere is uniformly dense in Strassen's ball**: every path in the ball is a uniform
limit of the paths `∫_0^t p` with `p` a polynomial and `∫ p ² = 1`. -/
theorem exists_polynomial_near_of_mem_strassenBall {x : C(I, ℝ)} (hx : x ∈ strassenBall) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : ℝ[X], polyL2Norm p = 1 ∧ dist x (polyPath p) ≤ ε := by
  obtain ⟨h, hh, h1, hx⟩ := hx
  set H := hh.toLp h with hH
  have hHn : ‖H‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [norm_sq_Lp, one_pow]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h1
    filter_upwards [hh.coeFn_toLp] with s hs
    rw [hs]
  -- approximation of `h`, scaled into the unit ball
  obtain ⟨p₀, hp₀⟩ := denseRange_polyLp.exists_dist_lt H (show 0 < ε / 4 by linarith)
  have hN0 : 0 ≤ polyL2Norm p₀ := polyL2Norm_nonneg p₀
  have hN1 : polyL2Norm p₀ ≤ 1 + ε / 4 := by
    rw [← norm_polyLp]
    have := norm_le_norm_add_norm_sub' (polyLp p₀) H
    rw [dist_eq_norm, norm_sub_rev] at hp₀
    linarith
  set c : ℝ := (1 + ε / 4)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set p := c • p₀ with hp
  have hpn : ‖polyLp p‖ ≤ 1 := by
    rw [hp, map_smul, norm_smul, Real.norm_of_nonneg hc0.le, norm_polyLp, hc, inv_mul_le_iff₀
      (by positivity), mul_one]
    exact hN1
  have hpH : ‖H - polyLp p‖ ≤ ε / 2 := by
    have e : H - polyLp p = (H - polyLp p₀) + (1 - c) • polyLp p₀ := by
      rw [hp, map_smul, sub_smul, one_smul]; abel
    have hc1 : (1 - c) * (1 + ε / 4) = ε / 4 := by rw [hc]; field_simp; ring
    have hc2 : 0 ≤ 1 - c := by
      rw [hc, sub_nonneg]; exact inv_le_one_of_one_le₀ (by linarith)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hc2, norm_polyLp, ← dist_eq_norm]
    have := mul_le_mul_of_nonneg_left hN1 hc2
    linarith
  obtain ⟨q, hq1, hq2⟩ := exists_oscillating (show 0 < ε / 4 by linarith)
  have hqn : ‖polyLp q‖ = 1 := by rw [norm_polyLp, hq1]
  -- choose the coefficient of the oscillating term
  obtain ⟨a, ⟨ha0, ha2⟩, ha⟩ : (1 : ℝ) ∈ (fun a : ℝ => ‖polyLp p + a • polyLp q‖) '' Icc 0 2 := by
    refine intermediate_value_Icc zero_le_two (by fun_prop) ⟨by simpa using hpn, ?_⟩
    have h2 := norm_sub_le_norm_add (polyLp p) ((2 : ℝ) • polyLp q)
    have h3 := norm_sub_norm_le ((2 : ℝ) • polyLp q) (-polyLp p)
    rw [norm_neg, norm_smul, hqn, sub_neg_eq_add, add_comm ((2 : ℝ) • polyLp q)] at h3
    norm_num at h3
    linarith
  refine ⟨p + a • q, by rw [polyL2Norm_add_smul_sq]; exact ha, ?_⟩
  refine (ContinuousMap.dist_le hε.le).2 fun t => ?_
  have hpm := memLp_eval p
  have hqm := memLp_eval q
  have e : x t - polyPath (p + a • q) t =
      (∫ s in Iic t, (h s - p.eval (s : ℝ))) - a * polyPath q t := by
    have e1 : polyPath (p + a • q) t = polyPath p t + a * polyPath q t := by
      change ∫ s in Iic t, (p + a • q).eval (s : ℝ) = (∫ s in Iic t, p.eval (s : ℝ)) +
        a * ∫ s in Iic t, q.eval (s : ℝ)
      simp only [eval_add, eval_smul, smul_eq_mul]
      rw [integral_add (hpm.integrable one_le_two).integrableOn
        ((hqm.integrable one_le_two).integrableOn.const_mul a), integral_const_mul]
    rw [e1, hx, integral_sub (hh.integrable one_le_two).integrableOn
      (hpm.integrable one_le_two).integrableOn]
    change _ = _ - polyPath p t - _
    ring
  rw [Real.dist_eq, e]
  have h2 : |∫ s in Iic t, (h s - p.eval (s : ℝ))| ≤ ε / 2 := by
    refine (abs_setIntegral_le (hh.sub hpm) measurableSet_Iic).trans ?_
    have h3 : √(∫ s : I, (h s - p.eval (s : ℝ)) ^ 2) ≤ ε / 2 := by
      refine le_trans (le_of_eq ?_) hpH
      rw [← Real.sqrt_sq (norm_nonneg (H - polyLp p)), norm_sq_Lp]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub H (polyLp p), hh.coeFn_toLp, polyLp_ae p] with s h4 h5 h6
      rw [h4, Pi.sub_apply, h5, h6]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.2 measureReal_le_one)).trans h3
  have h3 : |a * polyPath q t| ≤ ε / 2 := by
    rw [abs_mul, abs_of_nonneg ha0]
    have := mul_le_mul ha2 (hq2 t) (abs_nonneg _) zero_le_two
    linarith
  linarith [abs_sub (∫ s in Iic t, (h s - p.eval (s : ℝ))) (a * polyPath q t)]

/-! ### Cluster sets -/

/-- Rational polynomials approximate real ones, together with their derivatives. -/
private theorem exists_rat_near (p : ℝ[X]) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ[X], ∀ t : I, |p.eval (t : ℝ) - (q.map (algebraMap ℚ ℝ)).eval (t : ℝ)| ≤ ε ∧
      |p.derivative.eval (t : ℝ) - (q.map (algebraMap ℚ ℝ)).derivative.eval (t : ℝ)| ≤ ε := by
  induction p using Polynomial.induction_on' generalizing ε with
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, h₁⟩ := h₁ (half_pos hε)
    obtain ⟨q₂, h₂⟩ := h₂ (half_pos hε)
    refine ⟨q₁ + q₂, fun t => ?_⟩
    simp only [Polynomial.map_add, derivative_add, eval_add]
    obtain ⟨a1, a2⟩ := h₁ t
    obtain ⟨b1, b2⟩ := h₂ t
    rw [abs_le] at a1 a2 b1 b2
    exact ⟨abs_le.2 ⟨by linarith [a1.1, b1.1], by linarith [a1.2, b1.2]⟩,
      abs_le.2 ⟨by linarith [a2.1, b2.1], by linarith [a2.2, b2.2]⟩⟩
  | monomial n a =>
    have hn : (0 : ℝ) < n + 1 := by positivity
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show a - ε / (n + 1) < a by
      linarith [div_pos hε hn])
    have hab : |a - b| * (n + 1) ≤ ε := by
      rw [abs_of_nonneg (by linarith), ← le_div_iff₀ hn]
      linarith
    have hab' : |a - b| ≤ ε := by
      refine le_trans (le_mul_of_one_le_right (abs_nonneg _) ?_) hab
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨monomial n b, fun t => ?_⟩
    have ht : ∀ k, |(t : ℝ) ^ k| ≤ 1 := fun k => by
      rw [abs_of_nonneg (pow_nonneg t.2.1 k)]; exact pow_le_one₀ t.2.1 t.2.2
    simp only [map_monomial, derivative_monomial, eval_monomial, eq_ratCast]
    constructor
    · rw [← sub_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ht n)).trans hab'
    · rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, Nat.abs_cast]
      refine (mul_le_of_le_one_right (by positivity) (ht _)).trans (le_trans ?_ hab)
      gcongr
      linarith

private theorem polyL2Norm_le_add {p q : ℝ[X]} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t : I, |p.eval (t : ℝ) - q.eval (t : ℝ)| ≤ ε) : polyL2Norm p ≤ polyL2Norm q + ε := by
  rw [← norm_polyLp, ← norm_polyLp q]
  have h1 := norm_le_norm_add_norm_sub' (polyLp p) (polyLp q)
  have h2 : ‖polyLp p - polyLp q‖ ≤ ε := by
    rw [← map_sub, norm_polyLp, polyL2Norm]
    refine Real.sqrt_le_iff.2 ⟨hε, ?_⟩
    refine (integral_mono (g := fun _ => ε ^ 2) (integrable_of_cont
      ((continuous_evalI _).pow 2)) (integrable_const _) fun t => ?_).trans (by simp)
    simp only [eval_sub]
    exact sq_le_sq' (abs_le.1 (h t)).1 (abs_le.1 (h t)).2
  linarith

/-- If `x` is in the ball and its pairing with a unit polynomial `p` is almost `1`, then `x` is
close to `∫_0^t p`. -/
private theorem dist_polyPath_le {x : C(I, ℝ)} (hx : x ∈ strassenBall) {p : ℝ[X]}
    (hp : polyL2Norm p = 1) {ε : ℝ} (h : 1 - ε ≤ polyPairing p x) :
    dist x (polyPath p) ≤ √(2 * ε) := by
  obtain ⟨g, hg, h1, hx⟩ := hx
  have hpm := memLp_eval p
  have i1 : Integrable fun s : I => p.eval (s : ℝ) * g s := hpm.integrable_mul hg
  have h2 : ∫ s : I, (g s - p.eval (s : ℝ)) ^ 2 ≤ 2 * ε := by
    have e : ∫ s : I, (g s - p.eval (s : ℝ)) ^ 2 =
        (∫ s : I, g s ^ 2) - 2 * (∫ s : I, p.eval (s : ℝ) * g s) +
          ∫ s : I, p.eval (s : ℝ) ^ 2 := by
      have i2 : Integrable fun s : I => g s ^ 2 - 2 * (p.eval (s : ℝ) * g s) :=
        hg.integrable_sq.sub (i1.const_mul 2)
      rw [← integral_const_mul, ← integral_sub hg.integrable_sq (i1.const_mul 2),
        ← integral_add i2 hpm.integrable_sq]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only; ring
    rw [e, ← polyPairing_eq_integral (hg.integrable one_le_two) hx, ← polyL2Norm_sq, hp]
    linarith
  refine (ContinuousMap.dist_le (Real.sqrt_nonneg _)).2 fun t => ?_
  have e : x t - polyPath p t = ∫ s in Iic t, (g s - p.eval (s : ℝ)) := by
    rw [hx, integral_sub (hg.integrable one_le_two).integrableOn
      (hpm.integrable one_le_two).integrableOn]
    rfl
  rw [Real.dist_eq, e]
  exact ((abs_setIntegral_le (hg.sub hpm) measurableSet_Iic).trans (mul_le_of_le_one_left
    (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 measureReal_le_one))).trans (Real.sqrt_le_sqrt h2)

/-- **Recognizing Strassen's ball as a cluster set.** Let `η n` be continuous paths on `[0, 1]` with
`η n 0 = 0` that are asymptotically equicontinuous. If for every rational polynomial `p` the limsup
of `∫ p dη n` is `(∫ p²)^{1/2}`, then the sequence is relatively compact, and its set of limit
points is Strassen's ball. -/
theorem isCompact_closure_and_mapClusterPt_iff {η : ℕ → C(I, ℝ)} (h0 : ∀ n, η n 0 = 0)
    (hE : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ s t : I, |(s : ℝ) - t| ≤ δ → |η n s - η n t| ≤ ε)
    (hU : ∀ q : ℚ[X], ∀ ε > 0, ∀ᶠ n in atTop,
      polyPairing (q.map (algebraMap ℚ ℝ)) (η n) ≤ polyL2Norm (q.map (algebraMap ℚ ℝ)) + ε)
    (hL : ∀ q : ℚ[X], ∀ ε > 0, ∃ᶠ n in atTop,
      polyL2Norm (q.map (algebraMap ℚ ℝ)) - ε ≤ polyPairing (q.map (algebraMap ℚ ℝ)) (η n)) :
    IsCompact (closure (range η)) ∧ ∀ x, MapClusterPt x atTop η ↔ x ∈ strassenBall := by
  have hc : IsCompact (closure (range η)) := by
    refine isCompact_closure_of_modulus (by rintro _ ⟨n, rfl⟩; exact h0 n) fun ε hε => ?_
    obtain ⟨δ, hδ, h⟩ := hE ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    -- the first `N` paths are uniformly continuous
    have h1 : ∀ n, ∃ δ > 0, ∀ s t : I, |(s : ℝ) - t| ≤ δ → |η n s - η n t| ≤ ε := fun n => by
      obtain ⟨d, hd, h2⟩ := Metric.uniformContinuous_iff.1
        (CompactSpace.uniformContinuous_of_continuous (η n).continuous) ε hε
      refine ⟨d / 2, by positivity, fun s t hst => ?_⟩
      have := @h2 s t (by rw [Subtype.dist_eq, Real.dist_eq]; linarith)
      exact this.le
    choose d hd h2 using h1
    have h3 : ∃ δ' > 0, δ' ≤ δ ∧ ∀ n < N, δ' ≤ d n := by
      clear hN
      induction N with
      | zero => exact ⟨δ, hδ, le_rfl, by simp⟩
      | succ N ih =>
        obtain ⟨δ', h4, h5, h6⟩ := ih
        refine ⟨min δ' (d N), lt_min h4 (hd N), (min_le_left _ _).trans h5, fun n hn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with h | rfl
        · exact (min_le_left _ _).trans (h6 n h)
        · exact min_le_right _ _
    obtain ⟨δ', h4, h5, h6⟩ := h3
    refine ⟨δ', h4, ?_⟩
    rintro _ ⟨n, rfl⟩ s t hst
    rcases lt_or_ge n N with h | h
    · exact h2 n s t (hst.trans (h6 n h))
    · exact hN n h s t (hst.trans h5)
  have hmem : ∀ n, η n ∈ closure (range η) := fun n => subset_closure (mem_range_self n)
  obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
  have hM' : ∀ n, ‖η n‖ ≤ M := fun n => hM _ (hmem n)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0)
  -- pass from rational to real polynomials
  have happ : ∀ (p : ℝ[X]) (ε : ℝ), 0 < ε → ∃ q : ℚ[X],
      |polyL2Norm p - polyL2Norm (q.map (algebraMap ℚ ℝ))| ≤ ε ∧
      ∀ n, |polyPairing p (η n) - polyPairing (q.map (algebraMap ℚ ℝ)) (η n)| ≤ ε := fun p ε hε => by
    obtain ⟨q, hq⟩ := exists_rat_near p (show 0 < ε / (2 * M + 1) by positivity)
    have h1 : ε / (2 * M + 1) ≤ ε := div_le_self hε.le (by linarith)
    refine ⟨q, abs_le.2 ⟨?_, ?_⟩, fun n => ?_⟩
    · have := polyL2Norm_le_add (by positivity) fun t => (abs_sub_comm _ _).trans_le (hq t).1
      linarith
    · have := polyL2Norm_le_add (by positivity) fun t => (hq t).1
      linarith
    · refine (abs_polyPairing_sub_le (by positivity) (fun t => (hq t).1) (fun t => (hq t).2) _).trans ?_
      calc 2 * (ε / (2 * M + 1)) * ‖η n‖ ≤ 2 * (ε / (2 * M + 1)) * M := by gcongr; exact hM' n
        _ = ε * (2 * M / (2 * M + 1)) := by ring
        _ ≤ ε * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = ε := mul_one ε
  have hU' : ∀ p : ℝ[X], ∀ ε > 0, ∀ᶠ n in atTop, polyPairing p (η n) ≤ polyL2Norm p + ε :=
      fun p ε hε => by
    obtain ⟨q, h1, h2⟩ := happ p (ε / 3) (by positivity)
    filter_upwards [hU q (ε / 3) (by positivity)] with n h3
    linarith [(abs_le.1 h1).1, (abs_le.1 (h2 n)).2]
  have hL' : ∀ p : ℝ[X], ∀ ε > 0, ∃ᶠ n in atTop, polyL2Norm p - ε ≤ polyPairing p (η n) :=
      fun p ε hε => by
    obtain ⟨q, h1, h2⟩ := happ p (ε / 3) (by positivity)
    refine (hL q (ε / 3) (by positivity)).mono fun n h3 => ?_
    linarith [(abs_le.1 h1).2, (abs_le.1 (h2 n)).1]
  have hball : ∀ x, MapClusterPt x atTop η → x ∈ strassenBall := fun x hx => by
    refine mem_strassenBall_iff_polyPairing_le.2 ⟨?_, fun p => le_of_forall_pos_le_add fun ε hε => ?_⟩
    · exact (isClosed_eq (continuous_eval_const (0 : I)) continuous_const).mem_of_mapClusterPt hx
        (Eventually.of_forall h0)
    · exact (isClosed_le (continuous_polyPairing p) continuous_const).mem_of_mapClusterPt hx
        (hU' p ε hε)
  refine ⟨hc, fun x => ⟨hball x, fun hx => ?_⟩⟩
  have hclosed : IsClosed {x | MapClusterPt x atTop η} := isClosed_setOfPred_clusterPt
  refine (Metric.mem_of_closed' hclosed).2 fun ε hε => ?_
  obtain ⟨p, hp1, hp2⟩ := exists_polynomial_near_of_mem_strassenBall hx (show 0 < ε / 3 by positivity)
  set θ : ℝ := (ε / 3) ^ 2 / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨y, hy1, hy2⟩ := (hc.inter_right (isClosed_le continuous_const
    (continuous_polyPairing p) : IsClosed {x | 1 - θ ≤ polyPairing p x})).exists_mapClusterPt_of_frequently
    ((hL' p θ hθ0).mono fun n hn => ⟨hmem n, by rw [hp1] at hn; exact hn⟩)
  refine ⟨y, hy2, ?_⟩
  have h1 := dist_polyPath_le (hball y hy2) hp1 hy1.2
  rw [show 2 * θ = (ε / 3) ^ 2 by rw [hθ]; ring, Real.sqrt_sq (by positivity)] at h1
  linarith [dist_triangle_right x y (polyPath p)]

end MartingaleLimit
