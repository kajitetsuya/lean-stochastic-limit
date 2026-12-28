/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import NormalApproximation.Envelope
import NormalApproximation.HermiteExpansion
import InfinitelyDivisible.TotalVariation

/-!
# Edgeworth expansion of distribution functions

For a standardized law with a finite moment of order `J + 2`, the distribution function of the
normalized sum equals the distribution function of the Edgeworth density of order `J` up to an error
`o (n ^ (-J / 2))`, uniformly on the line. For `J ≥ 2` this needs Cramér's condition, and for `J = 1`
it is enough that the law is not concentrated on a lattice. Both cases are instances of
`EdgeworthCondition`. See Gnedenko and Kolmogorov (1968), §§41, 42, and 45.
-/

open MeasureTheory ProbabilityTheory Finset Filter InfinitelyDivisible
open scoped Topology Nat ENNReal

namespace NormalApproximation

/-- **Esseen's smoothing inequality** for the distance between a distribution function and the
integral of a bounded function that may take both signs. -/
theorem abs_sub_integral_le_of_charFun {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ} {m : ℝ}
    (hm : 0 < m) (hg : Integrable g) (hgm : ∀ x, |g x| ≤ m) {T : ℝ} (hT : 0 < T)
    (hint : IntegrableOn (fun t : ℝ => ‖charFun μ t - ∫ x : ℝ, Complex.exp (t * x * Complex.I) * g x‖
      / |t|) (Set.Icc (-T) T)) (x : ℝ) :
    |μ.real (Set.Iic x) - ∫ y in Set.Iic x, g y| ≤
      Real.pi⁻¹ * (∫ t : ℝ in Set.Icc (-T) T,
        ‖charFun μ t - ∫ x : ℝ, Complex.exp (t * x * Complex.I) * g x‖ / |t|) +
          24 * m / (Real.pi * T) := by
  set gp : ℝ → ℝ := fun y => max (g y) 0
  set gm : ℝ → ℝ := fun y => max (-g y) 0
  have hgp : Integrable gp := hg.pos_part
  have hgm' : Integrable gm := hg.neg_part
  have hdiff : ∀ y, gp y - gm y = g y := fun y => by
    simp only [gp, gm]; rcases le_total (g y) 0 with h | h <;> simp [h]
  set νp : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (gp y)
  set νm : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (gm y)
  have : IsFiniteMeasure νp := isFiniteMeasure_withDensity_ofReal hgp.2
  have : IsFiniteMeasure νm := isFiniteMeasure_withDensity_ofReal hgm'.2
  have hreal : ∀ {f : ℝ → ℝ}, Integrable f → (∀ y, 0 ≤ f y) → ∀ s : Set ℝ, MeasurableSet s →
      (volume.withDensity fun y => ENNReal.ofReal (f y)).real s = ∫ y in s, f y := by
    intro f hf hf0 s hs
    rw [Measure.real, withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn
      (ae_of_all _ hf0), ENNReal.toReal_ofReal (integral_nonneg fun y => hf0 y)]
  have hcf : ∀ {f : ℝ → ℝ}, Integrable f → (∀ y, 0 ≤ f y) → ∀ t : ℝ,
      charFun (volume.withDensity fun y => ENNReal.ofReal (f y)) t =
        ∫ x : ℝ, Complex.exp (t * x * Complex.I) * f x := by
    intro f hf hf0 t
    rw [charFun_apply_real, integral_withDensity_eq_integral_toReal_smul₀
      hf.1.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [ENNReal.toReal_ofReal (hf0 y), Complex.real_smul, mul_comm]
  have hp0 : ∀ y, 0 ≤ gp y := fun y => le_max_right _ _
  have hm0 : ∀ y, 0 ≤ gm y := fun y => le_max_right _ _
  have hexp : ∀ {f : ℝ → ℝ}, Integrable f → ∀ t : ℝ,
      Integrable fun x : ℝ => Complex.exp (t * x * Complex.I) * f x := by
    intro f hf t
    have h1 : Integrable fun x : ℝ => (f x : ℂ) := hf.ofReal
    refine h1.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul h1.1)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hchar : ∀ t : ℝ, charFun (μ + νm) t - charFun νp t =
      charFun μ t - ∫ x : ℝ, Complex.exp (t * x * Complex.I) * g x := fun t => by
    have e1 : ∫ x : ℝ, Complex.exp (t * x * Complex.I) * g x =
        (∫ x : ℝ, Complex.exp (t * x * Complex.I) * gp x) -
          ∫ x : ℝ, Complex.exp (t * x * Complex.I) * gm x := by
      rw [← integral_sub (hexp hgp t) (hexp hgm' t)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [← mul_sub, ← Complex.ofReal_sub, hdiff]
    rw [charFun_measure_add, hcf hgp hp0, hcf hgm' hm0, e1]; ring
  have h := abs_sub_le_of_charFun (μ := μ + νm) (ν := νp) hm (fun a b hab => by
    have h1 : νp.real (Set.Ioc a b) ≤ m * (b - a) := by
      rw [hreal hgp hp0 _ measurableSet_Ioc]
      refine (setIntegral_mono (g := fun _ => m) hgp.integrableOn (integrableOn_const (by simp))
        fun y => ?_).trans_eq ?_
      · exact max_le ((le_abs_self _).trans (hgm y)) hm.le
      · rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm]
    exact h1.trans (le_add_of_nonneg_left measureReal_nonneg)) hT (by simpa only [hchar] using hint) x
  simp only [hchar] at h
  rw [measureReal_add_apply, hreal hgp hp0 _ measurableSet_Iic, hreal hgm' hm0 _ measurableSet_Iic] at h
  have e2 : ∫ y in Set.Iic x, g y = (∫ y in Set.Iic x, gp y) - ∫ y in Set.Iic x, gm y := by
    rw [← integral_sub hgp.integrableOn hgm'.integrableOn]
    simp only [hdiff]
  rw [e2]
  convert! h using 2
  ring

/-- The condition on the characteristic function away from the origin under which the Edgeworth
expansion of order `J` holds for distribution functions. -/
def EdgeworthCondition (μ : Measure ℝ) (J : ℕ) : Prop :=
  ∀ δ > 0, ∀ a > 0, ∃ κ, 0 ≤ κ ∧ κ < 1 ∧ ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, δ ≤ |u| →
    |u| * √n ≤ a * √n ^ J → ‖charFun μ u‖ ≤ κ

theorem CramerCondition.edgeworthCondition {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : CramerCondition μ) (J : ℕ) : EdgeworthCondition μ J := fun δ hδ a _ => by
  obtain ⟨κ, h0, h1, h2⟩ := h.exists_bound hδ
  exact ⟨κ, h0.le, h1, Eventually.of_forall fun n u hu _ => h2 u hu⟩

/-- If the characteristic function has modulus one only at the origin, that is, if the law is
nonlattice, the condition holds for the first order. -/
theorem edgeworthCondition_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ u : ℝ, u ≠ 0 → ‖charFun μ u‖ < 1) : EdgeworthCondition μ 1 := fun δ hδ a ha => by
  have hK : IsCompact (Set.Icc (-a) a ∩ {u : ℝ | δ ≤ |u|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have key : ∃ κ, 0 ≤ κ ∧ κ < 1 ∧ ∀ u ∈ Set.Icc (-a) a ∩ {u : ℝ | δ ≤ |u|}, ‖charFun μ u‖ ≤ κ := by
    rcases (Set.Icc (-a) a ∩ {u : ℝ | δ ≤ |u|}).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, one_pos, by simp [he]⟩
    · obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn hne
        (continuous_charFun (μ := μ)).norm.continuousOn
      refine ⟨‖charFun μ v‖, norm_nonneg _, h v fun hv0 => ?_, fun u hu => hmax hu⟩
      have := hv.2; simp only [hv0, abs_zero, Set.mem_ofPred_eq] at this
      linarith
  obtain ⟨κ, h0, h1, h2⟩ := key
  refine ⟨κ, h0, h1, (eventually_gt_atTop 0).mono fun n hn u hu hua => h2 u ⟨?_, hu⟩⟩
  have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [pow_one] at hua
  exact abs_le.1 (le_of_mul_le_mul_right hua this)

theorem charFun_normalizedSum {μ : Measure ℝ} [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    charFun (affineLaw (convPow μ n) (√n)⁻¹ 0) t = charFun μ ((√n)⁻¹ * t) ^ n := by
  rw [charFun_affineLaw, charFun_convPow]; simp

theorem tendsto_sqrt_pow_mul_pow (d : ℕ) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1) :
    Tendsto (fun n : ℕ => √(n : ℝ) ^ d * κ ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (by rwa [abs_of_nonneg h0])
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  gcongr
  exact Real.sqrt_le_self_iff.2 (Or.inr hn1)

/-- **Edgeworth expansion of distribution functions**: for a law with mean zero, variance one, and a
finite moment of order `J + 2`, the error of the expansion of order `J` is `o (n ^ (-J / 2))`
uniformly on the line. -/
theorem edgeworth {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : ∫ x, x ∂μ = 0)
    (h1 : ∫ x, x ^ 2 ∂μ = 1) {J : ℕ} (hJ : MemLp id (J + 2 : ℕ) μ) (hc : EdgeworthCondition μ J) :
    TendstoUniformly (fun (n : ℕ) x => √n ^ J * ((affineLaw (convPow μ n) (√n)⁻¹ 0).real (Set.Iic x) -
      ∫ y in Set.Iic x, edgeworthDensity μ J (√n)⁻¹ y)) 0 atTop := by
  obtain ⟨m, hm, hmb⟩ := exists_abs_edgeworthDensity_le μ J
  obtain ⟨L, hL⟩ := exists_gaussianEnvelope h0 h1 hJ
  set W := ∫ t, gaussianEnvelope L t
  have hW : 0 ≤ W := integral_nonneg (gaussianEnvelope_nonneg L)
  have hpi := Real.pi_pos
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set a : ℝ := 24 * m / (Real.pi * (ε / 4)) with ha_def
  have ha : 0 < a := by positivity
  set η : ℝ := ε / 4 / (Real.pi⁻¹ * (W + 1)) with hη_def
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, -, C, hC, hb⟩ := hL η hη 1 one_pos
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := hc δ hδ a ha
  set ρ := Real.exp (-(δ ^ 2 / 8))
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by have := pow_pos hδ 2; linarith)
  have hsq : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  -- the remaining terms vanish
  have hrest : Tendsto (fun n : ℕ => Real.pi⁻¹ * (C * (√(n : ℝ))⁻¹ * W +
      δ⁻¹ * (2 * a) * (√(n : ℝ) ^ (2 * J) * κ ^ n) + δ⁻¹ * C * W * (√(n : ℝ) ^ J * ρ ^ n))) atTop (𝓝 0) := by
    have e1 := (hsq.const_mul C).mul_const W
    have e2 := (tendsto_sqrt_pow_mul_pow (2 * J) hκ0 hκ1).const_mul (δ⁻¹ * (2 * a))
    have e3 := (tendsto_sqrt_pow_mul_pow J (Real.exp_pos _).le hρ1).const_mul (δ⁻¹ * C * W)
    simpa using ((e1.add e2).add e3).const_mul Real.pi⁻¹
  filter_upwards [hrest.eventually_lt_const (show 0 < ε / 4 by positivity), hκ,
    eventually_ge_atTop 2] with n hn hκn hn2 x
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set q := √(n : ℝ)
  have hq : 1 ≤ q := Real.one_le_sqrt.2 hn1
  have hq0 : 0 < q := by linarith
  have hs1 : |q⁻¹| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ hq
  have := isProbabilityMeasure_affineLaw (μ := convPow μ n) q⁻¹ 0
  set ν := affineLaw (convPow μ n) q⁻¹ 0
  set T := a * q ^ J
  have hT : 0 < T := by positivity
  set D : ℝ → ℝ := fun t => ‖charFun ν t -
    ∫ x : ℝ, Complex.exp (t * x * Complex.I) * edgeworthDensity μ J q⁻¹ x‖ / |t|
  set F : ℝ → ℝ := fun t => q⁻¹ ^ J * (η + C * q⁻¹) * gaussianEnvelope L t + δ⁻¹ * κ ^ n +
    δ⁻¹ * C * ρ ^ n * gaussianEnvelope L t
  have hF0 : ∀ t, 0 ≤ F t := fun t => by have := gaussianEnvelope_nonneg L t; positivity
  have hDF : ∀ t ∈ Set.Icc (-T) T, D t ≤ F t := fun t ht => by
    have hW0 := gaussianEnvelope_nonneg L t
    simp only [D]
    rw [integral_exp_mul_edgeworthDensity, charFun_normalizedSum]
    rcases le_total |t| (δ * q) with hle | hle
    · have h3 := (hb n hn2 t).1 hle
      rcases eq_or_ne t 0 with rfl | ht0
      · simpa using hF0 0
      rw [div_le_iff₀ (abs_pos.2 ht0)]
      refine h3.trans ?_
      have : 0 ≤ δ⁻¹ * κ ^ n + δ⁻¹ * C * ρ ^ n * gaussianEnvelope L t := by positivity
      calc _ = q⁻¹ ^ J * (η + C * q⁻¹) * gaussianEnvelope L t * |t| := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg t)
          simp only [F]; linarith
    · have ht0 : δ ≤ |t| := (le_mul_of_one_le_right hδ.le hq).trans hle
      have h3 := (hb n hn2 t).2 hle
      have habs : |q⁻¹ * t| = |t| / q := by rw [abs_mul, abs_of_pos (inv_pos.2 hq0)]; ring
      have h4 := hκn (q⁻¹ * t) (by rw [habs, le_div_iff₀ hq0]; exact hle) (by
        rw [habs, div_mul_cancel₀ _ hq0.ne']; exact abs_le.2 ht)
      have h5 : ‖charFun μ (q⁻¹ * t) ^ n -
          Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J q⁻¹ t‖ ≤ κ ^ n + C * ρ ^ n * gaussianEnvelope L t := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ h3)
        rw [norm_pow]; gcongr
      have h6 : |t|⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ht0
      rw [div_eq_mul_inv]
      calc _ ≤ (κ ^ n + C * ρ ^ n * gaussianEnvelope L t) * δ⁻¹ := by gcongr
        _ ≤ F t := by
          have : 0 ≤ q⁻¹ ^ J * (η + C * q⁻¹) * gaussianEnvelope L t := by positivity
          simp only [F]; linarith
  have hWi := integrable_gaussianEnvelope L
  have hFi : IntegrableOn F (Set.Icc (-T) T) :=
    ((hWi.const_mul _).integrableOn.add (integrableOn_const (by simp))).add
      (hWi.const_mul _).integrableOn
  have hDm : AEStronglyMeasurable D (volume.restrict (Set.Icc (-T) T)) := by
    have : D = fun t => ‖charFun ν t - Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J q⁻¹ t‖ / |t| := by
      funext t; simp only [D, integral_exp_mul_edgeworthDensity]
    rw [this]
    have h3 : Continuous fun t : ℝ => ‖charFun ν t -
        Real.exp (-(t ^ 2 / 2)) * edgeworthSum μ J q⁻¹ t‖ := by
      have h4 : Continuous (edgeworthSum μ J q⁻¹) := by
        unfold edgeworthSum
        refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
        exact (Polynomial.continuous_aeval _).comp (by fun_prop)
      have := continuous_charFun (μ := ν)
      fun_prop
    exact (h3.measurable.div continuous_abs.measurable).aestronglyMeasurable
  have hDi : IntegrableOn D (Set.Icc (-T) T) := by
    refine hFi.mono' hDm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]; exact hDF t ht
  have hint : ∫ t in Set.Icc (-T) T, D t ≤
      q⁻¹ ^ J * (η + C * q⁻¹) * W + δ⁻¹ * κ ^ n * (2 * T) + δ⁻¹ * C * ρ ^ n * W := by
    refine (setIntegral_mono_on hDi hFi measurableSet_Icc hDF).trans ?_
    have hle : ∫ t in Set.Icc (-T) T, gaussianEnvelope L t ≤ W :=
      setIntegral_le_integral hWi (ae_of_all _ (gaussianEnvelope_nonneg L))
    have e : ∫ t in Set.Icc (-T) T, F t = q⁻¹ ^ J * (η + C * q⁻¹) * (∫ t in Set.Icc (-T) T, gaussianEnvelope L t) +
        δ⁻¹ * κ ^ n * (2 * T) + δ⁻¹ * C * ρ ^ n * ∫ t in Set.Icc (-T) T, gaussianEnvelope L t := by
      have i1 : IntegrableOn (fun t => q⁻¹ ^ J * (η + C * q⁻¹) * gaussianEnvelope L t) (Set.Icc (-T) T) :=
        (hWi.const_mul _).integrableOn
      have i2 : IntegrableOn (fun _ : ℝ => δ⁻¹ * κ ^ n) (Set.Icc (-T) T) := integrableOn_const (by simp)
      have i3 : IntegrableOn (fun t => δ⁻¹ * C * ρ ^ n * gaussianEnvelope L t) (Set.Icc (-T) T) :=
        (hWi.const_mul _).integrableOn
      have e1 := integral_add (i1.add i2) i3
      have e2 := integral_add i1 i2
      simp only [Pi.add_apply] at e1
      rw [e1, e2, integral_const_mul, integral_const_mul, integral_const_mul, setIntegral_const,
        Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    rw [e]
    gcongr
  have hmain := abs_sub_integral_le_of_charFun (μ := ν) hm (integrable_edgeworthDensity μ J q⁻¹)
    (fun x => hmb q⁻¹ x hs1) hT hDi x
  have hqJ : 0 < q ^ J := by positivity
  have hqq : q ^ J * q⁻¹ ^ J = 1 := by rw [← mul_pow, mul_inv_cancel₀ hq0.ne', one_pow]
  rw [Pi.zero_apply, dist_zero_left, Real.norm_eq_abs, abs_mul, abs_of_pos hqJ]
  have t1 : Real.pi⁻¹ * η * W ≤ ε / 4 := by
    have : Real.pi⁻¹ * η * W ≤ η * (Real.pi⁻¹ * (W + 1)) := by
      have : 0 ≤ Real.pi⁻¹ * η := by positivity
      nlinarith
    refine this.trans_eq ?_
    rw [hη_def]; field_simp
  have t2 : q ^ J * (24 * m / (Real.pi * T)) = ε / 4 := by
    simp only [T, ha_def]; field_simp
  calc _ ≤ q ^ J * (Real.pi⁻¹ * (q⁻¹ ^ J * (η + C * q⁻¹) * W + δ⁻¹ * κ ^ n * (2 * T) +
        δ⁻¹ * C * ρ ^ n * W) + 24 * m / (Real.pi * T)) := by
        refine mul_le_mul_of_nonneg_left (hmain.trans ?_) hqJ.le
        gcongr
    _ = (q ^ J * q⁻¹ ^ J) * (Real.pi⁻¹ * η * W) + (Real.pi⁻¹ * ((q ^ J * q⁻¹ ^ J) * (C * q⁻¹ * W) +
        δ⁻¹ * (2 * a) * (q ^ (2 * J) * κ ^ n) + δ⁻¹ * C * W * (q ^ J * ρ ^ n))) +
        q ^ J * (24 * m / (Real.pi * T)) := by
        rw [two_mul J, pow_add]; simp only [T]; ring
    _ ≤ ε / 4 + ε / 4 + ε / 4 := by
        rw [hqq, one_mul, one_mul, t2]
        gcongr
    _ < ε := by linarith

end NormalApproximation
