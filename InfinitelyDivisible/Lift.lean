/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Kernel

/-!
# Continuous logarithms

If `f n` are continuous on a connected set, vanish at a common point, and `exp (f n)` converges
uniformly to a function bounded away from zero, then `f n` converges uniformly. In particular a
continuous logarithm that vanishes at a point is unique.
-/

open Complex (I exp)
open Filter Topology Set

namespace InfinitelyDivisible

variable {X : Type*} [TopologicalSpace X]

/-- If `|e^z − 1| < 1/2` along a connected set and `z = 0` somewhere, then `|z| ≤ 2|e^z − 1|`. -/
theorem norm_le_of_norm_exp_sub_one_lt {S : Set X} (hS : IsPreconnected S) {d : X → ℂ}
    (hd : ContinuousOn d S) {x₀ : X} (hx₀ : x₀ ∈ S) (h0 : d x₀ = 0)
    (h : ∀ x ∈ S, ‖exp (d x) - 1‖ < 1 / 2) {x : X} (hx : x ∈ S) :
    ‖d x‖ ≤ 2 * ‖exp (d x) - 1‖ := by
  have him : ∀ x ∈ S, |(d x).im| < Real.pi := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hyim⟩ := hcon
    have hc : ContinuousOn (fun x => |(d x).im|) S :=
      (Complex.continuous_im.comp_continuousOn hd).abs
    have hivt := hS.intermediate_value hx₀ hy hc
    obtain ⟨z, hz, hzim⟩ := hivt (show Real.pi ∈ Icc _ _ from ⟨by simp [h0, Real.pi_pos.le], hyim⟩)
    have hcos : Real.cos (d z).im = -1 := by
      rw [← Real.cos_abs]; simp only at hzim; rw [hzim, Real.cos_pi]
    have hre : (exp (d z) - 1).re = -Real.exp (d z).re - 1 := by
      rw [Complex.sub_re, Complex.exp_re, hcos]; simp
    have h1 := (Complex.abs_re_le_norm (exp (d z) - 1)).trans_lt (h z hz)
    rw [hre, abs_lt] at h1
    linarith [h1.1, Real.exp_pos (d z).re]
  have hlog : d x = Complex.log (1 + (exp (d x) - 1)) := by
    have := abs_lt.1 (him x hx)
    rw [add_sub_cancel, Complex.log_exp this.1 this.2.le]
  have hb := Complex.norm_log_one_add_half_le_self (z := exp (d x) - 1) (h x hx).le
  rw [← hlog] at hb
  linarith [norm_nonneg (exp (d x) - 1)]

/-- A continuous logarithm on a connected set is determined by its value at one point. -/
theorem eqOn_of_exp_eq {S : Set X} (hS : IsPreconnected S) {f g : X → ℂ}
    (hf : ContinuousOn f S) (hg : ContinuousOn g S) {x₀ : X} (hx₀ : x₀ ∈ S) (h0 : f x₀ = g x₀)
    (h : ∀ x ∈ S, exp (f x) = exp (g x)) : EqOn f g S := by
  intro x hx
  have h1 : ∀ x ∈ S, exp (f x - g x) - 1 = 0 := fun x hx => by
    rw [Complex.exp_sub, h x hx, div_self (Complex.exp_ne_zero _), sub_self]
  have := norm_le_of_norm_exp_sub_one_lt hS (hf.sub hg) hx₀ (by simp [h0])
    (fun x hx => by simp only [Pi.sub_apply]; rw [h1 x hx]; norm_num) hx
  simp only [Pi.sub_apply] at this
  rw [h1 x hx] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by simpa using this))

/-- **Convergence of continuous logarithms.** -/
theorem uniformCauchySeqOn_of_exp {S : Set X} (hS : IsPreconnected S) {f : ℕ → X → ℂ}
    (hf : ∀ n, ContinuousOn (f n) S) {x₀ : X} (hx₀ : x₀ ∈ S) (h0 : ∀ n, f n x₀ = 0)
    {φ : X → ℂ} {c : ℝ} (hc : 0 < c) (hφ : ∀ x ∈ S, c ≤ ‖φ x‖)
    (h : TendstoUniformlyOn (fun n x => exp (f n x)) φ atTop S) :
    UniformCauchySeqOn f atTop S := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  set η := min (1 / 2) (ε / 2) with hη
  have hη0 : 0 < η := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at h
  have hδ : 0 < min (c / 2) (η * c / 8) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h _ hδ)
  refine ⟨N, fun m hm n hn x hx => ?_⟩
  have key : ∀ y ∈ S, ‖exp (f m y - f n y) - 1‖ < η := by
    intro y hy
    have h1 := hN m hm y hy
    have h2 := hN n hn y hy
    rw [dist_eq_norm] at h1 h2
    have h3 : c / 2 ≤ ‖exp (f n y)‖ := by
      have := norm_sub_norm_le (φ y) (exp (f n y))
      linarith [hφ y hy, h2.trans_le (min_le_left _ _)]
    have h4 : exp (f m y - f n y) - 1 = (exp (f m y) - exp (f n y)) / exp (f n y) := by
      rw [Complex.exp_sub, sub_div, div_self (Complex.exp_ne_zero _)]
    have h5 : ‖exp (f m y) - exp (f n y)‖ ≤ η * c / 4 := by
      have : exp (f m y) - exp (f n y) = (φ y - exp (f n y)) - (φ y - exp (f m y)) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [h1.trans_le (min_le_right _ _), h2.trans_le (min_le_right _ _)]
    rw [h4, norm_div, div_lt_iff₀ (by linarith)]
    nlinarith
  rw [dist_eq_norm]
  have := norm_le_of_norm_exp_sub_one_lt hS ((hf m).sub (hf n)) hx₀ (by simp [h0])
    (fun y hy => (key y hy).trans_le (min_le_left _ _)) hx
  simp only [Pi.sub_apply] at this
  linarith [key x hx, min_le_right (1 / 2) (ε / 2)]

end InfinitelyDivisible
