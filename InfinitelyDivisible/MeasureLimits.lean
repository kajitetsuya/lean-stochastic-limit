/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib

/-!
# Limits of characteristic functions

* `exists_probabilityMeasure_of_tendsto_charFun`: if characteristic functions of probability measures
  converge pointwise to a function that is continuous at the origin, then this function is a
  characteristic function and the measures converge weakly.
* `exists_finiteMeasure_of_tendsto_charFun`: the same for finite measures.
* `tendstoUniformlyOn_charFun`: under weak convergence, characteristic functions converge uniformly on
  compact sets.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Lévy's continuity theorem**, with existence of the limit. -/
theorem exists_probabilityMeasure_of_tendsto_charFun {P : ℕ → ProbabilityMeasure E} {F : E → ℂ}
    (hF : ContinuousAt F 0) (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop (𝓝 (F t))) :
    ∃ Q : ProbabilityMeasure E, charFun (Q : Measure E) = F ∧ Tendsto P atTop (𝓝 Q) := by
  have ht : IsTightMeasureSet (range fun n => (P n : Measure E)) :=
    isTightMeasureSet_of_tendsto_charFun hF h
  have ht' : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) | μ ∈ range P} := by
    convert! ht using 1
    ext μ; simp
  have hc := isCompact_closure_of_isTightMeasureSet ht'
  obtain ⟨Q, -, hQ⟩ := hc.exists_mapClusterPt (f := atTop) (u := P)
    (tendsto_principal.2 (Eventually.of_forall fun n => subset_closure (mem_range_self n)))
  have hcF : charFun (Q : Measure E) = F := by
    funext t
    have hcont : Continuous fun R : ProbabilityMeasure E => charFun (R : Measure E) t := by
      refine continuous_iff_continuousAt.2 fun R => ?_
      simp only [ContinuousAt, charFun_eq_integral_innerProbChar]
      exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 tendsto_id
        (BoundedContinuousFunction.innerProbChar t)
    have hcl := hQ.continuousAt_comp (f := fun R : ProbabilityMeasure E => charFun (R : Measure E) t)
      hcont.continuousAt
    obtain ⟨φ, hφ, hlim⟩ := hcl.tendsto_subseq
    exact tendsto_nhds_unique hlim ((h t).comp hφ.tendsto_atTop)
  refine ⟨Q, hcF, ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_⟩
  rw [hcF]; exact h t

/-- **Lévy's continuity theorem for finite measures**, with existence of the limit. -/
theorem exists_finiteMeasure_of_tendsto_charFun {M : ℕ → FiniteMeasure E} {F : E → ℂ}
    (hF : ContinuousAt F 0) (h : ∀ t, Tendsto (fun n => charFun (M n : Measure E) t) atTop (𝓝 (F t))) :
    ∃ Q : FiniteMeasure E, charFun (Q : Measure E) = F ∧ Tendsto M atTop (𝓝 Q) := by
  have hmass : ∀ N : FiniteMeasure E, charFun (N : Measure E) 0 = ((N.mass : ℝ) : ℂ) := by
    intro N; rw [charFun_zero]; rfl
  have h0 := h 0
  simp_rw [hmass] at h0
  have hre : Tendsto (fun n => ((M n).mass : ℝ)) atTop (𝓝 (F 0).re) :=
    ((Complex.continuous_re.tendsto _).comp h0).congr fun n => Complex.ofReal_re _
  have hF0 : F 0 = ((F 0).re : ℂ) :=
    tendsto_nhds_unique h0 ((Complex.continuous_ofReal.tendsto _).comp hre)
  have hnn : 0 ≤ (F 0).re := ge_of_tendsto' hre fun n => (M n).mass.2
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, (m : ℝ) = (F 0).re := ⟨⟨_, hnn⟩, rfl⟩
  have hlim : Tendsto (fun n => (M n).mass) atTop (𝓝 m) := by
    rw [← NNReal.tendsto_coe, hm]; exact hre
  rcases eq_or_ne m 0 with rfl | hm0
  · refine ⟨0, ?_, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hlim⟩
    funext t
    have h1 : ‖F t‖ ≤ 0 := by
      refine le_of_tendsto_of_tendsto' (h t).norm hre (fun n => ?_) |>.trans (by simp [← hm])
      exact norm_charFun_le t
    rw [norm_le_zero_iff.1 h1]
    simp
  have hne : ∀ᶠ n in atTop, M n ≠ 0 := by
    filter_upwards [hlim.eventually_ne hm0] with n hn
    exact (M n).mass_ne_zero_iff.1 hn
  have hm0' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
  have hnorm : ∀ t, Tendsto (fun n => charFun ((M n).normalize : Measure E) t) atTop
      (𝓝 ((m : ℂ)⁻¹ * F t)) := by
    intro t
    have hl2 : Tendsto (fun n => (((M n).mass : ℝ) : ℂ)⁻¹) atTop (𝓝 (m : ℂ)⁻¹) := by
      refine Tendsto.inv₀ ?_ hm0'
      exact (Complex.continuous_ofReal.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp hlim)
    refine (hl2.mul (h t)).congr' ?_
    filter_upwards [hne] with n hn
    rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hn, charFun_apply, charFun_apply,
      integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  obtain ⟨Q, hQ, hQlim⟩ := exists_probabilityMeasure_of_tendsto_charFun
    (F := fun t => (m : ℂ)⁻¹ * F t) (continuousAt_const.mul hF) hnorm
  refine ⟨m • Q.toFiniteMeasure, ?_, ?_⟩
  · funext t
    have h1 := congrFun hQ t
    have h2 : charFun ((m • Q.toFiniteMeasure : FiniteMeasure E) : Measure E) t =
        m * charFun (Q : Measure E) t := by
      rw [charFun_apply, charFun_apply, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
      simp [NNReal.smul_def]
    rw [h2, h1, mul_inv_cancel_left₀ hm0']
  · have hmQ : (m • Q.toFiniteMeasure).mass = m := by
      change (m • Q.toFiniteMeasure) univ = m
      rw [smul_apply]
      change m • Q.toFiniteMeasure.mass = m
      rw [ProbabilityMeasure.mass_toFiniteMeasure, smul_eq_mul, mul_one]
    have hnQ : (m • Q.toFiniteMeasure).normalize = Q := by
      have hne0 : m • Q.toFiniteMeasure ≠ 0 := by
        rw [← FiniteMeasure.mass_ne_zero_iff, hmQ]; exact hm0
      apply Subtype.ext
      have := FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hne0
      rw [hmQ] at this
      refine this.trans ?_
      rw [FiniteMeasure.toMeasure_smul, smul_smul, inv_mul_cancel₀ hm0, one_smul]
      rfl
    apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
    · rw [hnQ]; exact hQlim
    · rw [hmQ]; exact hlim

theorem norm_charFun_sub_le (P : Measure E) [IsProbabilityMeasure P] (s t : E) {R : ℝ}
    (hR : 0 ≤ R) : ‖charFun P s - charFun P t‖ ≤
      R * ‖s - t‖ + 2 * P.real (Metric.closedBall 0 R)ᶜ := by
  have hi : ∀ t : E, Integrable (fun x => Complex.exp (⟪x, t⟫ * Complex.I)) P := fun t =>
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by simp)
  have hms : MeasurableSet (Metric.closedBall (0 : E) R)ᶜ := measurableSet_closedBall.compl
  rw [charFun_apply, charFun_apply, ← integral_sub (hi s) (hi t)]
  have hbound : ∀ x : E, ‖Complex.exp (⟪x, s⟫ * Complex.I) - Complex.exp (⟪x, t⟫ * Complex.I)‖ ≤
      R * ‖s - t‖ + (Metric.closedBall (0 : E) R)ᶜ.indicator (fun _ => 2) x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · rw [indicator_of_notMem (by simpa using hx), add_zero]
      have h1 : Complex.exp (⟪x, s⟫ * Complex.I) - Complex.exp (⟪x, t⟫ * Complex.I) =
          Complex.exp (⟪x, t⟫ * Complex.I) *
            (Complex.exp (Complex.I * (⟪x, s - t⟫ : ℝ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add, inner_sub_right]; push_cast; ring_nf
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
      refine (norm_inner_le_norm _ _).trans ?_
      gcongr
      simpa using hx
    · rw [indicator_of_mem (by simpa using hx)]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
      have := mul_nonneg hR (norm_nonneg (s - t))
      linarith
  have hg : Integrable (fun x => R * ‖s - t‖ +
      (Metric.closedBall (0 : E) R)ᶜ.indicator (fun _ => (2 : ℝ)) x) P :=
    (integrable_const _).fun_add ((integrable_const _).indicator hms)
  refine (norm_integral_le_of_norm_le hg (ae_of_all _ hbound)).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hms),
    integral_indicator_const _ hms]
  simp [mul_comm]

/-- Under weak convergence, characteristic functions converge uniformly on compact sets. -/
theorem tendstoUniformlyOn_charFun {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop (𝓝 (charFun (Q : Measure E) t)))
    {K : Set E} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n t => charFun (P n : Measure E) t) (charFun (Q : Measure E)) atTop K := by
  have hF : Continuous (charFun (Q : Measure E)) := continuous_charFun
  have ht : IsTightMeasureSet (range fun n => (P n : Measure E)) :=
    isTightMeasureSet_of_tendsto_charFun hF.continuousAt h
  have heq : UniformEquicontinuous fun (n : ℕ) t => charFun (P n : Measure E) t := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    have hl := tendsto_measure_compl_closedBall_of_isTightMeasureSet ht (0 : E)
    have hev := (hl.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < ε / 8)))).and
      (eventually_gt_atTop 0)
    obtain ⟨R, hR, hR0⟩ := hev.exists
    refine ⟨ε / (4 * R), by positivity, fun s t hst n => ?_⟩
    have hle : (P n : Measure E).real (Metric.closedBall 0 R)ᶜ ≤ ε / 8 := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans ?_ hR.le)
      exact le_iSup₂ (f := fun (μ : Measure E) (_ : μ ∈ range fun n => (P n : Measure E)) =>
        μ (Metric.closedBall 0 R)ᶜ) (P n : Measure E) (mem_range_self n)
    rw [dist_eq_norm] at hst ⊢
    refine (norm_charFun_sub_le _ s t hR0.le).trans_lt ?_
    have h2 : R * ‖s - t‖ ≤ ε / 4 := by
      calc R * ‖s - t‖ ≤ R * (ε / (4 * R)) := by gcongr
        _ = ε / 4 := by field_simp
    linarith
  have := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K}) (by simpa using hK)
    (fun K _ => heq.equicontinuous.equicontinuousOn K) atTop (charFun (Q : Measure E))).2 ?_
  · rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn] at this
    exact this K rfl
  · rw [tendsto_pi_nhds]
    exact fun t => h t

end InfinitelyDivisible
