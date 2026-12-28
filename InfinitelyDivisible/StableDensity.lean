/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.LocalLimit

/-!
# Smooth densities

* `contDiff_charFunDensity`: if `‖t‖ ^ n * ‖charFun μ t‖` is integrable for every `n`, then the density
  of `μ` is infinitely differentiable;
* `IsStable.contDiff_charFunDensity`: a stable law that is not concentrated on a hyperplane has an
  infinitely differentiable density.

See Gnedenko and Kolmogorov (1968), §36, for the line.
-/

open Filter Topology Set MeasureTheory Module
open scoped RealInnerProductSpace ContDiff FourierTransform

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem contDiff_charFunDensity {μ : Measure E}
    (h : ∀ n : ℕ, Integrable fun t => ‖t‖ ^ n * ‖charFun μ t‖) : ContDiff ℝ ∞ (charFunDensity μ) := by
  have h1 : ContDiff ℝ ∞ (𝓕 fun w => charFun μ ((2 * Real.pi) • w)) := by
    refine Real.contDiff_fourier fun n _ => ?_
    have h2 : Integrable fun w : E =>
        ((2 * Real.pi) ^ n)⁻¹ * (‖(2 * Real.pi) • w‖ ^ n * ‖charFun μ ((2 * Real.pi) • w)‖) :=
      ((h n).comp_smul (R := 2 * Real.pi) (by positivity)).const_mul _
    refine h2.congr (ae_of_all _ fun w => ?_)
    have h3 : (2 * Real.pi) ^ n ≠ 0 := by positivity
    beta_reduce
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), mul_pow _ ‖w‖,
      mul_assoc _ (‖w‖ ^ n), inv_mul_cancel_left₀ h3]
  have h4 : charFunDensity μ = fun x => (𝓕 (fun w => charFun μ ((2 * Real.pi) • w)) x).re := by
    funext x; rw [fourier_comp_smul]; rfl
  rw [h4]
  exact Complex.reCLM.contDiff.comp h1

/-- The characteristic function of a full stable law decreases faster than any power. -/
theorem IsStable.exists_norm_charFun_le [Nontrivial E] {Q : Measure E} (hQ : IsStable Q)
    (hf : IsFull Q) (p : ℝ) (hp : 0 ≤ p) :
    ∃ K, 0 ≤ K ∧ ∀ u, ‖charFun Q u‖ ≤ K * (1 + ‖u‖) ^ (-p) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨r, c, hr, h⟩ := hQ.exists_attractedTo_self
  obtain ⟨ε, hε, K, hK, N, hN⟩ := h.exists_domination hr hQ hf p hp
  refine ⟨K, hK, fun u => ?_⟩
  refine le_of_tendsto (h.tendsto_norm_pow tendsto_id tendsto_const_nhds) ?_
  have h2 : Tendsto (fun n => ‖r n • u‖) atTop (𝓝 0) := by
    simpa using ((h.tendsto_zero hf.isNondegenerate hr).smul_const u).norm
  filter_upwards [eventually_ge_atTop N, h2.eventually_lt_const hε] with n hn hn'
  exact hN n hn u hn'.le

/-- **A stable law that is not concentrated on a hyperplane has an infinitely differentiable
density.** -/
theorem IsStable.contDiff_charFunDensity [Nontrivial E] {Q : Measure E} (hQ : IsStable Q)
    (hf : IsFull Q) : ContDiff ℝ ∞ (charFunDensity Q) ∧
      Q = volume.withDensity fun x => ENNReal.ofReal (charFunDensity Q x) := by
  have := hQ.isProbabilityMeasure
  refine ⟨InfinitelyDivisible.contDiff_charFunDensity fun n => ?_,
    eq_withDensity_charFunDensity (hQ.integrable_charFun hf)⟩
  obtain ⟨K, hK, h⟩ := hQ.exists_norm_charFun_le hf (n + (finrank ℝ E + 1)) (by positivity)
  have hint : Integrable fun u : E => K * (1 + ‖u‖) ^ (-(finrank ℝ E + 1 : ℝ)) :=
    (integrable_one_add_norm (by linarith)).const_mul K
  refine hint.mono' ((by fun_prop : Continuous fun u : E => ‖u‖ ^ n).mul
    continuous_charFun.norm).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h1 : 0 < 1 + ‖u‖ := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖u‖ ^ n * ‖charFun Q u‖ ≤ (1 + ‖u‖) ^ n * (K * (1 + ‖u‖) ^ (-(n + (finrank ℝ E + 1) : ℝ))) := by
        gcongr
        · linarith
        · exact h u
    _ = K * (1 + ‖u‖) ^ (-(finrank ℝ E + 1 : ℝ)) := by
        rw [neg_add, Real.rpow_add h1, Real.rpow_neg h1.le n, Real.rpow_natCast]
        field_simp

end InfinitelyDivisible
