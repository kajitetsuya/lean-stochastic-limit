/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.Edgeworth
import InfinitelyDivisible.Lattice

/-!
# Edgeworth expansion of densities and of lattice probabilities

For a standardized law with a finite moment of order `J + 2`, the density of the normalized sum
(`edgeworth_density`) and the probabilities of the points of a lattice (`edgeworth_lattice`) agree
with the Edgeworth density of order `J` up to an error `o (n ^ (-J / 2))`, uniformly. Both follow
from one estimate for characteristic functions, `tendsto_integral_norm_charFun_sub_edgeworth`. See
Gnedenko and Kolmogorov (1968), §§47 and 51.
-/

open MeasureTheory ProbabilityTheory Finset Filter InfinitelyDivisible Module
open scoped Topology Nat ENNReal

namespace NormalApproximation

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem continuous_edgeworthSum (μ : Measure ℝ) (J : ℕ) (s : ℝ) : Continuous (edgeworthSum μ J s) := by
  unfold edgeworthSum
  exact continuous_finsetSum _ fun j _ =>
    ((Polynomial.continuous_aeval _).comp (by fun_prop)).mul continuous_const

theorem integrable_exp_mul_edgeworthSum (μ : Measure ℝ) (J : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    Integrable fun t : ℝ => (Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J s t : ℂ) := by
  obtain ⟨L, K, hK, h⟩ := exists_norm_edgeworthSum_le μ J
  refine ((integrable_gaussianEnvelope L).const_mul K).mono'
    (Continuous.aestronglyMeasurable (by have := continuous_edgeworthSum μ J s; fun_prop))
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, gaussianEnvelope]
  calc _ ≤ Real.exp (-(t ^ 2 / 8)) * (K * (1 + |t|) ^ L) := by
        gcongr
        · norm_num
        · exact h s t hs
    _ = _ := by ring

/-- The characteristic function of the normalized sum, restricted to a set `S` of frequencies of the
summands, agrees in mean with its Edgeworth expansion up to an error `o (n ^ (-J / 2))`. -/
theorem tendsto_integral_norm_charFun_sub_edgeworth (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ} (hJ : MemLp id (J + 2 : ℕ) μ) {S : Set ℝ}
    (hS : MeasurableSet S) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hS0 : ∀ u : ℝ, |u| ≤ δ₀ → u ∈ S)
    (hb : ∀ δ > 0, ∃ κ, 0 < κ ∧ κ < 1 ∧ ∀ u ∈ S, δ ≤ |u| → ‖charFun μ u‖ ≤ κ) {m : ℕ}
    (hm : IntegrableOn (fun u => ‖charFun μ u‖ ^ m) S) :
    Tendsto (fun n : ℕ => √n ^ J * ∫ t, ‖{t : ℝ | (√n)⁻¹ * t ∈ S}.indicator
      (charFun (affineLaw (convPow μ n) (√n)⁻¹ 0)) t -
        Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J (√n)⁻¹ t‖) atTop (𝓝 0) := by
  obtain ⟨L, hL⟩ := exists_gaussianEnvelope h0 h1 hJ
  set W := ∫ t, gaussianEnvelope (L + 1) t
  have hW : 0 ≤ W := integral_nonneg (gaussianEnvelope_nonneg _)
  set M := ∫ u, S.indicator (fun u => ‖charFun μ u‖ ^ m) u
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η : ℝ := ε / 2 / (W + 1) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδ1, C, hC, hbd⟩ := hL η hη δ₀ hδ₀
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := hb δ hδ
  set ρ := Real.exp (-(δ ^ 2 / 8))
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by have := pow_pos hδ 2; linarith)
  have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hrest : Tendsto (fun n : ℕ => C * (√(n : ℝ))⁻¹ * W +
      (κ ^ m)⁻¹ * M * (√(n : ℝ) ^ (J + 1) * κ ^ n) + C * W * (√(n : ℝ) ^ J * ρ ^ n)) atTop (𝓝 0) := by
    have e1 := (hsq.const_mul C).mul_const W
    have e2 := (tendsto_sqrt_pow_mul_pow (J + 1) hκ0.le hκ1).const_mul ((κ ^ m)⁻¹ * M)
    have e3 := (tendsto_sqrt_pow_mul_pow J (Real.exp_pos _).le hρ1).const_mul (C * W)
    simpa using (e1.add e2).add e3
  filter_upwards [hrest.eventually_lt_const (show 0 < ε / 2 by positivity),
    eventually_ge_atTop 2, eventually_ge_atTop m] with n hn hn2 hnm
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set q := √(n : ℝ)
  have hq : 1 ≤ q := Real.one_le_sqrt.2 hn1
  have hq0 : 0 < q := by linarith
  have := isProbabilityMeasure_affineLaw (μ := convPow μ n) q⁻¹ 0
  set ν := affineLaw (convPow μ n) q⁻¹ 0
  set A := {t : ℝ | q⁻¹ * t ∈ S}
  set G : ℝ → ℂ := fun t => Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J q⁻¹ t
  set g : ℝ → ℝ := S.indicator fun u => ‖charFun μ u‖ ^ m
  have hg0 : ∀ u, 0 ≤ g u := fun u => Set.indicator_nonneg (fun _ _ => by positivity) u
  have hgi : Integrable g := (integrable_indicator_iff hS).2 hm
  have hD : ∀ t, ‖A.indicator (charFun ν) t - G t‖ ≤
      q⁻¹ ^ J * (η + C * q⁻¹) * gaussianEnvelope (L + 1) t + κ ^ (n - m) * g (q⁻¹ * t) +
        C * ρ ^ n * gaussianEnvelope (L + 1) t := fun t => by
    have hW0 := gaussianEnvelope_nonneg L t
    have hW1 := gaussianEnvelope_nonneg (L + 1) t
    have habs : |q⁻¹ * t| = |t| / q := by rw [abs_mul, abs_of_pos (inv_pos.2 hq0)]; ring
    have p2 : 0 ≤ κ ^ (n - m) * g (q⁻¹ * t) := mul_nonneg (by positivity) (hg0 _)
    have p3 : 0 ≤ C * ρ ^ n * gaussianEnvelope (L + 1) t := by positivity
    have p1 : 0 ≤ q⁻¹ ^ J * (η + C * q⁻¹) * gaussianEnvelope (L + 1) t := by positivity
    rcases le_total |t| (δ * q) with hle | hle
    · have hA : t ∈ A := hS0 _ (by rw [habs, div_le_iff₀ hq0]; exact hle.trans (by gcongr))
      rw [Set.indicator_of_mem hA, charFun_normalizedSum]
      refine ((hbd n hn2 t).1 hle).trans ?_
      have := mul_le_mul_of_nonneg_left (abs_mul_gaussianEnvelope_le L t)
        (show 0 ≤ q⁻¹ ^ J * (η + C * q⁻¹) by positivity)
      linarith
    · have h3 : ‖G t‖ ≤ C * ρ ^ n * gaussianEnvelope (L + 1) t := by
        refine ((hbd n hn2 t).2 hle).trans ?_
        gcongr
        unfold gaussianEnvelope
        gcongr
        · linarith [abs_nonneg t]
        · omega
      have h4 : ‖A.indicator (charFun ν) t‖ ≤ κ ^ (n - m) * g (q⁻¹ * t) := by
        by_cases hA : t ∈ A
        · have hA' : q⁻¹ * t ∈ S := hA
          rw [Set.indicator_of_mem hA, charFun_normalizedSum, norm_pow]
          simp only [g]
          rw [Set.indicator_of_mem hA']
          have h5 := hκ _ hA' (by rw [habs, le_div_iff₀ hq0]; exact hle)
          calc _ = ‖charFun μ (q⁻¹ * t)‖ ^ (n - m) * ‖charFun μ (q⁻¹ * t)‖ ^ m := by
                rw [← pow_add, Nat.sub_add_cancel hnm]
            _ ≤ _ := by gcongr
        · rw [Set.indicator_of_notMem hA, norm_zero]; exact p2
      refine (norm_sub_le _ _).trans ?_
      linarith
  have hWi := integrable_gaussianEnvelope (L + 1)
  have hgi' : Integrable fun t => g (q⁻¹ * t) := hgi.comp_mul_left' (inv_pos.2 hq0).ne'
  have i1 : Integrable fun t => q⁻¹ ^ J * (η + C * q⁻¹) * gaussianEnvelope (L + 1) t := hWi.const_mul _
  have i2 : Integrable fun t => κ ^ (n - m) * g (q⁻¹ * t) := hgi'.const_mul _
  have i3 : Integrable fun t => C * ρ ^ n * gaussianEnvelope (L + 1) t := hWi.const_mul _
  have hint : ∫ t, ‖A.indicator (charFun ν) t - G t‖ ≤
      q⁻¹ ^ J * (η + C * q⁻¹) * W + κ ^ (n - m) * (q * M) + C * ρ ^ n * W := by
    refine (integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) ((i1.add i2).add i3)
      (ae_of_all _ hD)).trans_eq ?_
    have e1 := integral_add (i1.add i2) i3
    have e2 := integral_add i1 i2
    simp only [Pi.add_apply] at e1 ⊢
    rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul,
      Measure.integral_comp_mul_left g, inv_inv, abs_of_pos hq0, smul_eq_mul]
  have hqJ : 0 < q ^ J := by positivity
  have hqq : q ^ J * q⁻¹ ^ J = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
  have hκm : κ ^ (n - m) = κ ^ n * (κ ^ m)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add, Nat.sub_add_cancel hnm]
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg hqJ.le (integral_nonneg fun _ => norm_nonneg _))]
  have t1 : η * W ≤ ε / 2 := by
    have : η * W ≤ η * (W + 1) := by nlinarith
    refine this.trans_eq ?_
    rw [hη_def]; field_simp
  calc _ ≤ q ^ J * (q⁻¹ ^ J * (η + C * q⁻¹) * W + κ ^ (n - m) * (q * M) + C * ρ ^ n * W) := by gcongr
    _ = (q ^ J * q⁻¹ ^ J) * (η * W) + ((q ^ J * q⁻¹ ^ J) * (C * q⁻¹ * W) +
        (κ ^ m)⁻¹ * M * (q ^ (J + 1) * κ ^ n) + C * W * (q ^ J * ρ ^ n)) := by
        rw [hκm]; ring
    _ < ε / 2 + ε / 2 := by
        rw [hqq, one_mul, one_mul]
        exact add_lt_add_of_le_of_lt t1 hn
    _ = ε := by ring

/-- **Edgeworth expansion of densities**, if some power of the characteristic function is
integrable. -/
theorem edgeworth_density (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ}
    (hJ : MemLp id (J + 2 : ℕ) μ) {m : ℕ} (hm : Integrable fun u => ‖charFun μ u‖ ^ m) :
    TendstoUniformly (fun (n : ℕ) x => √n ^ J * (charFunDensity (affineLaw (convPow μ n) (√n)⁻¹ 0) x -
      edgeworthDensity μ J (√n)⁻¹ x)) 0 atTop := by
  have hc := CramerCondition.of_integrable hm
  have h := tendsto_integral_norm_charFun_sub_edgeworth h0 h1 hJ MeasurableSet.univ one_pos
    (fun _ _ => Set.mem_univ _) (fun δ hδ => by
      obtain ⟨κ, k0, k1, k2⟩ := hc.exists_bound hδ
      exact ⟨κ, k0, k1, fun u _ hu => k2 u hu⟩) hm.integrableOn
  simp only [Set.mem_univ, Set.ofPred_true, Set.indicator_univ] at h
  have h2 := h.const_mul ((2 * Real.pi) ^ finrank ℝ ℝ)⁻¹
  rw [mul_zero] at h2
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h2.eventually_lt_const hε, eventually_ge_atTop m, eventually_ge_atTop 1] with n hn
    hnm hn1 x
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1'
  have hs1 : |(√(n : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hq
  have hi := integrable_charFun_normalized hm (inv_pos.2 (by linarith : 0 < √(n : ℝ))).ne' 0 hnm
  have hG := integrable_exp_mul_edgeworthSum μ J hs1
  refine lt_of_le_of_lt ?_ hn
  rw [Pi.zero_apply, dist_zero_left, norm_mul, Real.norm_of_nonneg (by positivity),
    ← Complex.norm_real, Complex.ofReal_sub, ← fourierInversionIntegral_charFun, ← fourierInversionIntegral_edgeworth μ J _ x hG,
    fourierInversionIntegral_sub hi hG]
  exact (mul_le_mul_of_nonneg_left (norm_fourierInversionIntegral_le _ x) (by positivity)).trans_eq (by ring)

/-- **Edgeworth expansion of densities**, if some convolution power of the law has a bounded
density. -/
theorem edgeworth_density_of_bounded (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ}
    (hJ : MemLp id (J + 2 : ℕ) μ) {m : ℕ} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hm : convPow μ m ≤ C • volume) :
    ∃ f : ℕ → ℝ → ℝ, (∀ᶠ n : ℕ in atTop, affineLaw (convPow μ n) (√n)⁻¹ 0 =
        volume.withDensity fun x => ENNReal.ofReal (f n x)) ∧
      TendstoUniformly (fun (n : ℕ) x => √n ^ J * (f n x - edgeworthDensity μ J (√n)⁻¹ x)) 0 atTop := by
  have h2 : Integrable fun t => ‖charFun μ t‖ ^ (m * 2) :=
    (integrable_norm_charFun_sq hC hm).congr (ae_of_all _ fun t => by
      simp only [charFun_convPow, norm_pow, pow_mul])
  refine ⟨_, ?_, edgeworth_density h0 h1 hJ h2⟩
  filter_upwards [eventually_ge_atTop (m * 2), eventually_gt_atTop 0] with n hn hn0
  exact eq_withDensity_charFunDensity (integrable_charFun_normalized h2
    (inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hn0))).ne' 0 hn)

/-- **Edgeworth expansion of lattice probabilities**: if the law is concentrated on `x₀ + L` for the
lattice `L` spanned by `b`, and on no translate of a smaller subgroup, the probabilities of the
points of the lattice of the sums have an expansion with an error `o (n ^ (-J / 2))`. -/
theorem edgeworth_lattice (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ}
    (hJ : MemLp id (J + 2 : ℕ) μ) {ι : Type*} [Fintype ι] (b : Basis ι ℝ ℝ) {x₀ : ℝ}
    (hP : ∀ᵐ x ∂μ, x - x₀ ∈ basisLattice b) (hmin : IsMinimalLattice μ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, x - n * x₀ ∈ basisLattice b →
      √n ^ J * |√n * (convPow μ n).real {x} -
        latticeCellVolume b * edgeworthDensity μ J (√n)⁻¹ ((√n)⁻¹ * x)| < ε := by
  obtain ⟨δ₀, hδ₀, hball⟩ := exists_ball_subset_dualCell b
  have hfin : volume (dualCell b) ≠ ⊤ := (isCompact_dualCell b).measure_lt_top.ne
  have h := tendsto_integral_norm_charFun_sub_edgeworth h0 h1 hJ (measurableSet_dualCell b) hδ₀
    (fun u hu => hball u hu) (fun δ hδ => hmin.exists_bound b hδ) (m := 0)
    (by simp only [pow_zero]; exact integrableOn_const hfin)
  have hV := latticeCellVolume_pos b
  have h2 := h.const_mul (latticeCellVolume b * ((2 * Real.pi) ^ finrank ℝ ℝ)⁻¹)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually_lt_const hε, eventually_ge_atTop 1] with n hn hn1 x hx
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hq : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn1'
  have hq0 : 0 < √(n : ℝ) := by linarith
  have hs1 : |(√(n : ℝ))⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hq
  refine lt_of_le_of_lt ?_ hn
  have hDm : MeasurableSet {u : ℝ | (√(n : ℝ))⁻¹ • u ∈ dualCell b} :=
    (measurable_const_smul ((√(n : ℝ))⁻¹)) (measurableSet_dualCell b)
  have hDf : volume {u : ℝ | (√(n : ℝ))⁻¹ • u ∈ dualCell b} ≠ ⊤ := by
    have h1 : {u : ℝ | (√(n : ℝ))⁻¹ • u ∈ dualCell b} = ((√(n : ℝ))⁻¹ • ·) ⁻¹' dualCell b := rfl
    rw [h1, Measure.addHaar_preimage_smul _ (inv_pos.2 hq0).ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hi : Integrable ({u : ℝ | (√(n : ℝ))⁻¹ • u ∈ dualCell b}.indicator
      (charFun (affineLaw (convPow μ n) (√(n : ℝ))⁻¹ 0))) :=
    (integrable_indicator_iff hDm).2 (Measure.integrableOn_of_bounded (M := 1) hDf
      continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u => norm_charFun_le_one u))
  have hG := integrable_exp_mul_edgeworthSum μ J hs1
  have h3 := measureReal_singleton_eq b hP (inv_pos.2 hq0) 0 (n := n) (x := x) (by simpa using hx)
  rw [finrank_self, pow_one, inv_inv, add_zero, smul_eq_mul] at h3
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h3, Complex.ofReal_mul,
    ← fourierInversionIntegral_edgeworth μ J _ _ hG, ← mul_sub, fourierInversionIntegral_sub hi hG, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hV.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_fourierInversionIntegral_le _ _) hV.le)
    (by positivity)).trans_eq ?_
  simp only [smul_eq_mul]; ring

end NormalApproximation
