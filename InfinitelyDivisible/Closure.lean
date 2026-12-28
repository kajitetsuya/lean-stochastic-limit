/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Convergence

/-!
# Limits of laws with Lévy–Khintchine exponents

If laws with characteristic functions `exp (levyExponent (b n) (C n) (ν n))` converge weakly, then the
limit has the same form and the triplets converge (`exists_triplet_of_tendsto`). Together with
uniqueness, weak convergence is equivalent to convergence of the triplets (`tendsto_iff_triplet`).

The proof is direct: exponents are bounded by a quadratic function, converge locally uniformly by
continuity of logarithms, and the exponent minus its Gaussian average is the characteristic function of
a finite measure, to which Lévy's continuity theorem applies.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### A quadratic bound for the exponent -/

omit [FiniteDimensional ℝ E] in
/-- A bound for minus the real part near the origin extends to a quadratic bound. -/
theorem neg_levyExponent_re_le {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E}
    (hν : LevyIntegrable ν) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (h : ∀ t, ‖t‖ ≤ δ → -(levyExponent b C ν t).re ≤ a) (t : E) :
    -(levyExponent b C ν t).re ≤ (a + 4 * a / δ ^ 2) * (1 + ‖t‖ ^ 2) := by
  have hk : ∀ k : ℕ, ∀ t : E, ‖t‖ ≤ 2 ^ k * δ → -(levyExponent b C ν t).re ≤ 4 ^ k * a := by
    intro k
    induction k with
    | zero => intro t ht; simpa using h t (by simpa using ht)
    | succ k ih =>
      intro t ht
      have h1 : t = (2 : ℝ) • ((2 : ℝ)⁻¹ • t) := by rw [smul_smul]; norm_num
      have h2 : ‖(2 : ℝ)⁻¹ • t‖ ≤ 2 ^ k * δ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        rw [pow_succ] at ht; linarith
      rw [h1]
      refine (neg_levyExponent_re_two_smul_le hν _).trans ?_
      have := ih _ h2
      rw [pow_succ]; linarith
  have h4 : 0 ≤ 4 * a / δ ^ 2 := by positivity
  rcases le_total ‖t‖ δ with ht | ht
  · refine (h t ht).trans ?_
    nlinarith [sq_nonneg ‖t‖, mul_nonneg ha (sq_nonneg ‖t‖), mul_nonneg h4 (sq_nonneg ‖t‖)]
  · obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := ‖t‖ / δ) (y := (2 : ℝ))
      ((one_le_div hδ).2 ht) (by norm_num)
    refine (hk (n + 1) t ((div_lt_iff₀ hδ).1 hn2).le).trans ?_
    have h5 : (4 : ℝ) ^ n ≤ (‖t‖ / δ) ^ 2 := by
      have : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]; gcongr
    have h6 : 4 * a / δ ^ 2 * ‖t‖ ^ 2 = 4 * a * (‖t‖ / δ) ^ 2 := by rw [div_pow]; ring
    calc (4 : ℝ) ^ (n + 1) * a = 4 * a * 4 ^ n := by rw [pow_succ]; ring
      _ ≤ 4 * a * (‖t‖ / δ) ^ 2 := by gcongr
      _ = 4 * a / δ ^ 2 * ‖t‖ ^ 2 := h6.symm
      _ ≤ _ := by nlinarith [sq_nonneg ‖t‖, mul_nonneg ha (sq_nonneg ‖t‖)]

/-- The Gaussian average controls the Lévy weight. -/
theorem integral_levyWeight_le_of_re {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E} [SFinite ν]
    (hν : LevyIntegrable ν) (hC : ∀ t, 0 ≤ C t t) {K : ℝ}
    (h : ∀ t, -(levyExponent b C ν t).re ≤ K * (1 + ‖t‖ ^ 2)) :
    ∫ x, levyWeight x ∂ν ≤ 3 * (K * (1 + ∫ s : E, ‖s‖ ^ 2 ∂(stdGaussian E))) := by
  have h1 := levyExponent_sub_average (b := b) hν hC 0
  have hcf : ∀ x : E, ‖exp (⟪x, (0 : E)⟫ * I)‖ ≤ 1 := fun x => by simp
  rw [levyExponent_zero, zero_sub, charFun_apply, integral_levyMass hν hC (by fun_prop) hcf] at h1
  simp only [zero_add, inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    Complex.real_smul, mul_one] at h1
  have hint := integrable_average_levyExponent (b := b) hν hC 0
  simp only [zero_add] at hint
  have h2 : ∫ s, -(levyExponent b C ν s).re ∂(stdGaussian E) =
      (∫ s, C s s ∂(stdGaussian E)) / 2 + ∫ x, gaussWeight x ∂ν := by
    rw [integral_neg]
    have h3 := congrArg Complex.re h1
    have h4 := integral_re (𝕜 := ℂ) hint
    simp only [RCLike.re_eq_complex_re] at h4
    rw [Complex.neg_re, ← h4, integral_complex_ofReal, ← Complex.ofReal_add, Complex.ofReal_re] at h3
    exact h3
  have h5 : ∫ s, -(levyExponent b C ν s).re ∂(stdGaussian E) ≤
      K * (1 + ∫ s : E, ‖s‖ ^ 2 ∂(stdGaussian E)) := by
    have h6 : Integrable (fun s : E => K * (1 + ‖s‖ ^ 2)) (stdGaussian E) :=
      ((integrable_const 1).fun_add integrable_norm_sq_stdGaussian).const_mul K
    refine (integral_mono hint.re.neg h6 h).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_add (integrable_const 1) integrable_norm_sq_stdGaussian]
    simp
  have h7 : 0 ≤ (∫ s, C s s ∂(stdGaussian E)) / 2 :=
    div_nonneg (integral_nonneg fun s => hC s) zero_le_two
  have h8 : ∫ x, levyWeight x ∂ν ≤ 3 * ∫ x, gaussWeight x ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono hν (hν.gaussWeight.const_mul 3) levyWeight_le_gaussWeight
  linarith

/-- Laws whose exponents converge have uniformly quadratically bounded exponents. -/
theorem exists_quadratic_bound {b : ℕ → E} {C : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {ν : ℕ → Measure E}
    [∀ n, SFinite (ν n)] (hν : ∀ n, LevyIntegrable (ν n)) (hC : ∀ n t, 0 ≤ C n t t)
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : ∀ n t, charFun (P n : Measure E) t = exp (levyExponent (b n) (C n) (ν n) t))
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop
      (𝓝 (charFun (Q : Measure E) t))) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ n in atTop, (∀ t, -(levyExponent (b n) (C n) (ν n) t).re ≤ K * (1 + ‖t‖ ^ 2)) ∧
      (∀ t, ‖levyExponent (b n) (C n) (ν n) t - ⟪b n, t⟫ * I‖ ≤ K * (1 + ‖t‖ ^ 2)) ∧
      ∫ x, levyWeight x ∂(ν n) ≤ K := by
  have hcQ : Continuous (charFun (Q : Measure E)) := continuous_charFun
  have h1 : charFun (Q : Measure E) 0 = 1 := by simp
  obtain ⟨δ, hδ, hδQ⟩ : ∃ δ > 0, ∀ t, ‖t‖ ≤ δ → 3 / 4 ≤ ‖charFun (Q : Measure E) t‖ := by
    have := (hcQ.norm.tendsto 0).eventually (lt_mem_nhds (a := 3 / 4) (by rw [h1]; norm_num))
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 this
    exact ⟨δ / 2, by positivity, fun t ht => (h2 t (by simp; linarith)).le⟩
  have hu := tendstoUniformlyOn_charFun h (isCompact_closedBall (0 : E) δ)
  rw [Metric.tendstoUniformlyOn_iff] at hu
  set a := Real.log 2 with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by norm_num)
  set K₀ := a + 4 * a / δ ^ 2
  have hK₀ : 0 ≤ K₀ := by positivity
  set G := ∫ s : E, ‖s‖ ^ 2 ∂(stdGaussian E)
  have hG : 0 ≤ G := integral_nonneg fun s => sq_nonneg _
  set W := 3 * (K₀ * (1 + G)) with hW
  have hW0 : 0 ≤ W := by positivity
  refine ⟨K₀ + 3 * W, by positivity, ?_⟩
  filter_upwards [hu (1 / 4) (by norm_num)] with n hn
  have h3 : ∀ t, -(levyExponent (b n) (C n) (ν n) t).re ≤ K₀ * (1 + ‖t‖ ^ 2) := by
    refine neg_levyExponent_re_le (hν n) ha0 hδ fun t ht => ?_
    have h4 := hn t (by simpa using ht)
    rw [dist_eq_norm] at h4
    have h5 : 1 / 2 ≤ ‖charFun (P n : Measure E) t‖ := by
      have := norm_sub_norm_le (charFun (Q : Measure E) t) (charFun (P n : Measure E) t)
      linarith [hδQ t ht]
    rw [hP, Complex.norm_exp] at h5
    have h6 := Real.log_le_log (by norm_num) h5
    rw [Real.log_exp, one_div, Real.log_inv] at h6
    linarith
  have h7 : ∫ x, levyWeight x ∂(ν n) ≤ W := integral_levyWeight_le_of_re (hν n) (hC n) h3
  refine ⟨fun t => (h3 t).trans ?_, fun t => ?_, by linarith⟩
  · have : 0 ≤ 1 + ‖t‖ ^ 2 := by positivity
    gcongr; linarith
  · refine (norm_levyExponent_sub_le (hν n) (hC n) t).trans ?_
    have h8 : C n t t / 2 ≤ K₀ * (1 + ‖t‖ ^ 2) := by
      have := h3 t
      rw [levyExponent_re (hν n)] at this
      linarith [integral_one_sub_cos_nonneg (ν n) t]
    have h9 : (3 + 3 * ‖t‖ ^ 2) * ∫ x, levyWeight x ∂(ν n) ≤ (3 + 3 * ‖t‖ ^ 2) * W := by gcongr
    linarith

/-- The exponents converge, locally uniformly, to a continuous function. -/
theorem exists_exponent_limit {b : ℕ → E} {C : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {ν : ℕ → Measure E}
    [∀ n, SFinite (ν n)] (hν : ∀ n, LevyIntegrable (ν n)) (hC : ∀ n t, 0 ≤ C n t t)
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : ∀ n t, charFun (P n : Measure E) t = exp (levyExponent (b n) (C n) (ν n) t))
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop
      (𝓝 (charFun (Q : Measure E) t))) :
    ∃ ψ : E → ℂ, Continuous ψ ∧
      ∀ t, Tendsto (fun n => levyExponent (b n) (C n) (ν n) t) atTop (𝓝 (ψ t)) := by
  obtain ⟨K, hK, hev⟩ := exists_quadratic_bound hν hC hP h
  have hlow : ∀ t, Real.exp (-(K * (1 + ‖t‖ ^ 2))) ≤ ‖charFun (Q : Measure E) t‖ := by
    intro t
    refine ge_of_tendsto (h t).norm (hev.mono fun n hn => ?_)
    rw [hP, Complex.norm_exp]
    exact Real.exp_le_exp.2 (by linarith [hn.1 t])
  have hball : ∀ R : ℝ, 0 ≤ R → UniformCauchySeqOn
      (fun n t => levyExponent (b n) (C n) (ν n) t) atTop (Metric.closedBall (0 : E) R) := by
    intro R hR
    refine uniformCauchySeqOn_of_exp (convex_closedBall (0 : E) R).isPreconnected
      (fun n => (continuous_levyExponent (hν n)).continuousOn) (x₀ := 0) (by simpa using hR)
      (fun n => by simp) (φ := charFun (Q : Measure E)) (Real.exp_pos (-(K * (1 + R ^ 2)))) ?_ ?_
    · intro t ht
      refine le_trans (Real.exp_le_exp.2 ?_) (hlow t)
      have : ‖t‖ ≤ R := by simpa using ht
      have : ‖t‖ ^ 2 ≤ R ^ 2 := by gcongr
      nlinarith
    · simp_rw [← hP]
      exact tendstoUniformlyOn_charFun h (isCompact_closedBall _ _)
  have hex : ∀ t, ∃ z, Tendsto (fun n => levyExponent (b n) (C n) (ν n) t) atTop (𝓝 z) :=
    fun t => cauchySeq_tendsto_of_complete ((hball ‖t‖ (norm_nonneg t)).cauchySeq (by simp))
  choose ψ hψ using hex
  refine ⟨ψ, ?_, hψ⟩
  rw [continuous_iff_continuousAt]
  intro t
  have h2 := (hball (‖t‖ + 1) (by positivity)).tendstoUniformlyOn_of_tendsto fun x _ => hψ x
  refine (h2.continuousOn (Eventually.of_forall fun n =>
    (continuous_levyExponent (hν n)).continuousOn).frequently).continuousAt ?_
  exact Metric.closedBall_mem_nhds_of_mem (by simp)

/-! ### The Lévy measure of a finite measure -/

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem measurable_inv_gaussWeight :
    Measurable fun x : E => (ENNReal.ofReal (gaussWeight x))⁻¹ := measurable_ofReal_gaussWeight.inv

theorem integral_levyMeasureOfMass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : Measure E)
    (f : E → F) : ∫ x, f x ∂(levyMeasureOfMass M) = ∫ x in {0}ᶜ, (gaussWeight x)⁻¹ • f x ∂M := by
  rw [levyMeasureOfMass, integral_withDensity_eq_integral_toReal_smul
    measurable_inv_gaussWeight]
  · refine setIntegral_congr_fun (measurableSet_singleton (0 : E)).compl fun x _ => ?_
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (gaussWeight_nonneg x)]
  · filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : E)).compl] with x hx
    exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (gaussWeight_pos hx))

theorem levyIntegrable_levyMeasureOfMass (M : Measure E) [IsFiniteMeasure M] :
    LevyIntegrable (levyMeasureOfMass M) := by
  unfold LevyIntegrable levyMeasureOfMass
  rw [integrable_withDensity_iff_integrable_smul' measurable_inv_gaussWeight]
  · refine Integrable.of_bound ?_ 3 ?_
    · refine Measurable.aestronglyMeasurable ?_
      exact measurable_inv_gaussWeight.ennreal_toReal.smul continuous_levyWeight.measurable
    · filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : E)).compl] with x hx
      have hw := gaussWeight_pos hx
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hw.le, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hw.le) (levyWeight_nonneg x)),
        inv_mul_le_iff₀ hw, mul_comm]
      exact levyWeight_le_gaussWeight x
  · filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : E)).compl] with x hx
    exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (gaussWeight_pos hx))

/-- If `g` vanishes at the origin, then `∫ g dM = ∫ g · gaussWeight d(levyMeasureOfMass M)`. -/
theorem integral_eq_levyMeasureOfMass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (M : Measure E)
    {g : E → F} (hg : g 0 = 0) :
    ∫ x, gaussWeight x • g x ∂(levyMeasureOfMass M) = ∫ x, g x ∂M := by
  rw [integral_levyMeasureOfMass]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {0}ᶜ) (f := g) (μ := M)
    fun x hx => by
      have : x = 0 := by simpa using hx
      rw [this, hg]]
  refine setIntegral_congr_fun (measurableSet_singleton (0 : E)).compl fun x hx => ?_
  rw [smul_smul, inv_mul_cancel₀ (gaussWeight_pos hx).ne', one_smul]

/-- Weak convergence of the finite measures `levyMass` implies convergence of integrals of functions
that are small at the origin compared with the weight. -/
theorem tendsto_integral_of_levyMass {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] [SecondCountableTopology F] {C : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {ν : ℕ → Measure E}
    (hν : ∀ n, LevyIntegrable (ν n)) (hC : ∀ n t, 0 ≤ C n t t) {M : ℕ → FiniteMeasure E}
    (hM : ∀ n, (M n : Measure E) = levyMass (C n) (ν n)) {M₀ : FiniteMeasure E}
    (h : Tendsto M atTop (𝓝 M₀)) {g : E → F} (hg : Continuous g) {c : ℝ} (hc : ∀ x, ‖g x‖ ≤ c)
    (hg0 : g 0 = 0) :
    Tendsto (fun n => ∫ x, gaussWeight x • g x ∂(ν n)) atTop
      (𝓝 (∫ x, gaussWeight x • g x ∂(levyMeasureOfMass (M₀ : Measure E)))) := by
  rw [integral_eq_levyMeasureOfMass _ hg0]
  refine (FiniteMeasure.tendsto_integral_of_continuous_of_norm_le c hg hc h).congr fun n => ?_
  rw [hM, integral_levyMass (hν n) (hC n) hg hc, hg0, smul_zero, zero_add]

theorem tendstoAwayFromZero_of_levyMass {C : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {ν : ℕ → Measure E}
    (hν : ∀ n, LevyIntegrable (ν n)) (hC : ∀ n t, 0 ≤ C n t t) {M : ℕ → FiniteMeasure E}
    (hM : ∀ n, (M n : Measure E) = levyMass (C n) (ν n)) {M₀ : FiniteMeasure E}
    (h : Tendsto M atTop (𝓝 M₀)) : TendstoAwayFromZero ν atTop (levyMeasureOfMass (M₀ : Measure E)) := by
  rintro f hf ⟨c, hc⟩ ⟨ε, hε, h0⟩
  set g : E → ℝ := fun x => (gaussWeight x)⁻¹ * f x with hgdef
  have hgf : ∀ x, gaussWeight x • g x = f x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0 0 (by simpa using hε)]
    · simp only [hgdef, smul_eq_mul]
      rw [mul_inv_cancel_left₀ (gaussWeight_pos hx).ne']
  have hg0 : ∀ x, ‖x‖ < ε → g x = 0 := fun x hx => by simp [hgdef, h0 x hx]
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have : g =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with y hy
        exact hg0 y (by simpa using hy)
      exact this.continuousAt
    · exact (continuous_gaussWeight.continuousAt.inv₀ (gaussWeight_pos hx).ne').mul hf.continuousAt
  set w := 1 - Real.exp (-(ε ^ 2 / 2)) with hw
  have hw0 : 0 < w := by
    have : Real.exp (-(ε ^ 2 / 2)) < 1 := Real.exp_lt_one_iff.2 (by have := pow_pos hε 2; linarith)
    linarith
  have hgb : ∀ x, ‖g x‖ ≤ w⁻¹ * c := by
    intro x
    have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc x)
    rcases lt_or_ge ‖x‖ ε with hx | hx
    · rw [hg0 x hx, norm_zero]; positivity
    · have h1 : w ≤ gaussWeight x := by
        unfold gaussWeight
        have : Real.exp (-(‖x‖ ^ 2 / 2)) ≤ Real.exp (-(ε ^ 2 / 2)) :=
          Real.exp_le_exp.2 (by have : ε ^ 2 ≤ ‖x‖ ^ 2 := by gcongr
                                linarith)
        linarith
      rw [hgdef]
      simp only [norm_mul, norm_inv, Real.norm_of_nonneg (gaussWeight_nonneg x)]
      have := hc x
      rw [← Real.norm_eq_abs] at this
      gcongr
  have := tendsto_integral_of_levyMass hν hC hM h hgc hgb (hg0 0 (by simpa using hε))
  simpa only [hgf] using this

/-! ### The closure theorem -/

/-- **Limits of laws of Lévy–Khintchine form.** If laws with exponents `levyExponent (b n) (C n) (ν n)`
converge weakly, the limit is of the same form, and the triplets converge. -/
theorem exists_triplet_of_tendsto {b : ℕ → E} {C : ℕ → E →L[ℝ] E →L[ℝ] ℝ} {ν : ℕ → Measure E}
    [∀ n, SFinite (ν n)] (hν : ∀ n, LevyIntegrable (ν n)) (hC : ∀ n t, 0 ≤ C n t t)
    (hsymm : ∀ n s t, C n s t = C n t s)
    {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : ∀ n t, charFun (P n : Measure E) t = exp (levyExponent (b n) (C n) (ν n) t))
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop
      (𝓝 (charFun (Q : Measure E) t))) :
    ∃ (b₀ : E) (C₀ : E →L[ℝ] E →L[ℝ] ℝ) (ν₀ : Measure E), LevyIntegrable ν₀ ∧ ν₀ {0} = 0 ∧
      (∀ t, 0 ≤ C₀ t t) ∧ (∀ s t, C₀ s t = C₀ t s) ∧
      (∀ t, charFun (Q : Measure E) t = exp (levyExponent b₀ C₀ ν₀ t)) ∧
      TendstoLevyTriplet b C ν atTop b₀ C₀ ν₀ := by
  obtain ⟨K, hK, hev⟩ := exists_quadratic_bound hν hC hP h
  obtain ⟨ψ, hψc, hψ⟩ := exists_exponent_limit hν hC hP h
  set γ := stdGaussian E
  let e := stdOrthonormalBasis ℝ E
  -- a uniform quadratic bound for the exponents, including the drift
  obtain ⟨K', hK', hev'⟩ : ∃ K', 0 ≤ K' ∧ ∀ᶠ n in atTop, ∀ t,
      ‖levyExponent (b n) (C n) (ν n) t‖ ≤ K' * (1 + ‖t‖ ^ 2) := by
    have hbi : ∀ i, ∃ B, 0 ≤ B ∧ ∀ᶠ n in atTop, |⟪b n, e i⟫| ≤ B := by
      intro i
      refine ⟨K * (1 + ‖e i‖ ^ 2) + (‖ψ (e i)‖ + 1), by positivity, ?_⟩
      filter_upwards [hev, (hψ (e i)).norm.eventually (ge_mem_nhds (lt_add_one _))] with n h1 h2
      have h3 : ‖(⟪b n, e i⟫ : ℂ) * I‖ = |⟪b n, e i⟫| := by simp
      rw [← h3]
      have h4 : (⟪b n, e i⟫ : ℂ) * I = levyExponent (b n) (C n) (ν n) (e i) -
          (levyExponent (b n) (C n) (ν n) (e i) - ⟪b n, e i⟫ * I) := by ring
      rw [h4]
      refine (norm_sub_le _ _).trans ?_
      linarith [h1.2.1 (e i)]
    choose B hB0 hB using hbi
    refine ⟨K + ∑ i, B i, add_nonneg hK (Finset.sum_nonneg fun i _ => hB0 i), ?_⟩
    filter_upwards [hev, eventually_all.2 hB] with n h1 h2 t
    have h3 : ‖b n‖ ≤ ∑ i, B i := by
      have h4 : b n = ∑ i, ⟪b n, e i⟫ • e i := by
        conv_lhs => rw [← e.sum_repr (b n)]
        exact Finset.sum_congr rfl fun i _ => by rw [e.repr_apply_apply, real_inner_comm]
      rw [h4]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, e.norm_eq_one, mul_one]
      exact h2 i
    have h5 : ‖(⟪b n, t⟫ : ℂ) * I‖ ≤ (∑ i, B i) * (1 + ‖t‖ ^ 2) := by
      have h6 : ‖(⟪b n, t⟫ : ℂ) * I‖ = |⟪b n, t⟫| := by simp
      rw [h6]
      refine (abs_real_inner_le_norm _ _).trans ?_
      have : ‖t‖ ≤ 1 + ‖t‖ ^ 2 := by nlinarith [sq_nonneg (‖t‖ - 1)]
      gcongr
      exact Finset.sum_nonneg fun i _ => hB0 i
    calc ‖levyExponent (b n) (C n) (ν n) t‖ =
          ‖(levyExponent (b n) (C n) (ν n) t - ⟪b n, t⟫ * I) + ⟪b n, t⟫ * I‖ := by ring_nf
      _ ≤ K * (1 + ‖t‖ ^ 2) + (∑ i, B i) * (1 + ‖t‖ ^ 2) :=
          (norm_add_le _ _).trans (add_le_add (h1.2.1 t) h5)
      _ = _ := by ring
  have hψb : ∀ t, ‖ψ t‖ ≤ K' * (1 + ‖t‖ ^ 2) := fun t =>
    le_of_tendsto (hψ t).norm (hev'.mono fun n hn => hn t)
  have hsqi : ∀ t : E, Integrable (fun s : E => K' * (1 + ‖t + s‖ ^ 2)) γ := by
    intro t
    have h1 : MemLp (fun s : E => t + s) 2 γ :=
      (memLp_const t).add (IsGaussian.memLp_two_id (μ := stdGaussian E))
    exact ((integrable_const 1).fun_add (h1.integrable_norm_pow (by norm_num))).const_mul K'
  -- the finite measures `levyMass` converge
  let F : E → ℂ := fun t => ψ t - ∫ s, ψ (t + s) ∂γ
  let M : ℕ → FiniteMeasure E := fun n =>
    ⟨levyMass (C n) (ν n), isFiniteMeasure_levyMass (C n) (hν n)⟩
  have hMF : ∀ t, Tendsto (fun n => charFun (M n : Measure E) t) atTop (𝓝 (F t)) := by
    intro t
    have h1 : Tendsto (fun n => ∫ s, levyExponent (b n) (C n) (ν n) (t + s) ∂γ) atTop
        (𝓝 (∫ s, ψ (t + s) ∂γ)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun n => ?_) (hev'.mono fun n hn => ae_of_all _ fun s => hn (t + s))
        (hsqi t) (ae_of_all _ fun s => hψ (t + s))
      exact ((continuous_levyExponent (hν n)).comp
        (continuous_const.add continuous_id)).aestronglyMeasurable
    refine ((hψ t).sub h1).congr fun n => ?_
    exact levyExponent_sub_average (hν n) (hC n) t
  have hFc : ContinuousAt F 0 := by
    refine hψc.continuousAt.sub ?_
    refine continuousAt_of_dominated (bound := fun s : E => K' * (1 + (1 + ‖s‖) ^ 2))
      (Eventually.of_forall fun t => (hψc.comp
        (continuous_const.add continuous_id)).aestronglyMeasurable) ?_ ?_
      (ae_of_all _ fun s => (hψc.comp (continuous_id.add continuous_const)).continuousAt)
    · filter_upwards [Metric.ball_mem_nhds (0 : E) one_pos] with t ht
      refine ae_of_all _ fun s => (hψb (t + s)).trans ?_
      have h1 : ‖t‖ ≤ 1 := by simpa using (Metric.mem_ball.1 ht).le
      have h2 : ‖t + s‖ ≤ 1 + ‖s‖ := (norm_add_le t s).trans (by linarith)
      gcongr
    · have h1 : MemLp (fun s : E => 1 + ‖s‖) 2 γ :=
        (memLp_const 1).add (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
      exact ((integrable_const 1).fun_add h1.integrable_sq).const_mul K'
  obtain ⟨M₀, -, hM₀⟩ := exists_finiteMeasure_of_tendsto_charFun hFc hMF
  set ν₀ := levyMeasureOfMass (M₀ : Measure E) with hν₀def
  have hν₀ : LevyIntegrable ν₀ := levyIntegrable_levyMeasureOfMass _
  have hν₀0 : ν₀ {0} = 0 := levyMeasureOfMass_singleton _
  have haway : TendstoAwayFromZero ν atTop ν₀ := tendstoAwayFromZero_of_levyMass hν hC (fun n => rfl) hM₀
  have hmod : ∀ t, Tendsto (fun n => ∫ x, modifiedLevyKernel t x ∂(ν n)) atTop
      (𝓝 (∫ x, modifiedLevyKernel t x ∂ν₀)) := fun t =>
    haway.tendsto_integral_modifiedLevyKernel hν hν₀ (hev.mono fun n hn => hn.2.2) t
  -- the limits of drifts and covariances
  let L : E → ℂ := fun t => ψ t - ∫ x, modifiedLevyKernel t x ∂ν₀
  have hL : ∀ t, Tendsto (fun n => (⟪b n, t⟫ : ℂ) * I - (modifiedCovariance (C n) (ν n) t t : ℂ) / 2) atTop
      (𝓝 (L t)) := by
    intro t
    refine ((hψ t).sub (hmod t)).congr fun n => ?_
    rw [levyExponent_eq_modifiedCovariance (hν n)]; ring
  have hLre : ∀ t, Tendsto (fun n => modifiedCovariance (C n) (ν n) t t) atTop (𝓝 (-2 * (L t).re)) := by
    intro t
    refine (((Complex.continuous_re.tendsto _).comp (hL t)).const_mul (-2)).congr fun n => ?_
    simp only [Function.comp_apply]
    have : (modifiedCovariance (C n) (ν n) t t : ℂ) / 2 = ((modifiedCovariance (C n) (ν n) t t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.sub_re, Complex.ofReal_re]
    simp
    ring
  have hLim : ∀ t, Tendsto (fun n => ⟪b n, t⟫) atTop (𝓝 (L t).im) := by
    intro t
    refine ((Complex.continuous_im.tendsto _).comp (hL t)).congr fun n => ?_
    simp only [Function.comp_apply]
    have : (modifiedCovariance (C n) (ν n) t t : ℂ) / 2 = ((modifiedCovariance (C n) (ν n) t t / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.sub_im, Complex.ofReal_im]
    simp
  let b₀ : E := ∑ i, (L (e i)).im • e i
  have hb₀ : Tendsto b atTop (𝓝 b₀) := by
    have h1 : ∀ n, b n = ∑ i, ⟪b n, e i⟫ • e i := fun n => by
      conv_lhs => rw [← e.sum_repr (b n)]
      exact Finset.sum_congr rfl fun i _ => by rw [e.repr_apply_apply, real_inner_comm]
    have h2 : Tendsto (fun n => ∑ i, ⟪b n, e i⟫ • e i) atTop (𝓝 b₀) :=
      tendsto_finsetSum _ fun i _ => (hLim (e i)).smul_const (e i)
    exact h2.congr fun n => (h1 n).symm
  -- the limit covariance, by polarization
  have hbil_add : ∀ n s t u, modifiedCovariance (C n) (ν n) (s + t) u =
      modifiedCovariance (C n) (ν n) s u + modifiedCovariance (C n) (ν n) t u := by
    intro n s t u
    have h1 : ∀ x : E, ⟪radialClip x, s + t⟫ * ⟪radialClip x, u⟫ =
        ⟪radialClip x, s⟫ * ⟪radialClip x, u⟫ + ⟪radialClip x, t⟫ * ⟪radialClip x, u⟫ := fun x => by
      rw [inner_add_right]; ring
    simp only [modifiedCovariance, h1]
    rw [integral_add ((hν n).inner_radialClip_mul s u) ((hν n).inner_radialClip_mul t u), map_add]
    simp only [add_apply]; ring
  have hbil_smul : ∀ n (c : ℝ) s u, modifiedCovariance (C n) (ν n) (c • s) u = c * modifiedCovariance (C n) (ν n) s u := by
    intro n c s u
    have h1 : ∀ x : E, ⟪radialClip x, c • s⟫ * ⟪radialClip x, u⟫ = c * (⟪radialClip x, s⟫ * ⟪radialClip x, u⟫) :=
      fun x => by rw [inner_smul_right]; ring
    simp only [modifiedCovariance, h1]
    rw [integral_const_mul, map_smul]
    simp only [smul_apply, smul_eq_mul]; ring
  have hbil_symm : ∀ n s t, modifiedCovariance (C n) (ν n) s t = modifiedCovariance (C n) (ν n) t s := by
    intro n s t
    simp only [modifiedCovariance, hsymm n s t]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  let V : E → E → ℝ := fun s t => (-2 * (L (s + t)).re - -2 * (L s).re - -2 * (L t).re) / 2
  have hV : ∀ s t, Tendsto (fun n => modifiedCovariance (C n) (ν n) s t) atTop (𝓝 (V s t)) := by
    intro s t
    refine ((((hLre (s + t)).sub (hLre s)).sub (hLre t)).div_const 2).congr fun n => ?_
    rw [hbil_add, hbil_symm n s (s + t), hbil_symm n t (s + t), hbil_add, hbil_add,
      hbil_symm n t s]
    ring
  let J : E → E → ℝ := fun s t => ∫ x, ⟪radialClip x, s⟫ * ⟪radialClip x, t⟫ ∂ν₀
  have hVadd : ∀ s t u, V (s + t) u = V s u + V t u := fun s t u =>
    tendsto_nhds_unique (hV (s + t) u) (((hV s u).add (hV t u)).congr fun n =>
      (hbil_add n s t u).symm)
  have hVsmul : ∀ (c : ℝ) s u, V (c • s) u = c * V s u := fun c s u =>
    tendsto_nhds_unique (hV (c • s) u) (((hV s u).const_mul c).congr fun n =>
      (hbil_smul n c s u).symm)
  have hVsymm : ∀ s t, V s t = V t s := fun s t =>
    tendsto_nhds_unique (hV s t) ((hV t s).congr fun n => hbil_symm n t s)
  have hJadd : ∀ s t u, J (s + t) u = J s u + J t u := by
    intro s t u
    simp only [J]
    rw [← integral_add (hν₀.inner_radialClip_mul s u) (hν₀.inner_radialClip_mul t u)]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [inner_add_right]; ring)
  have hJsmul : ∀ (c : ℝ) s u, J (c • s) u = c * J s u := by
    intro c s u
    simp only [J]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by simp only [inner_smul_right]; ring)
  have hJsymm : ∀ s t, J s t = J t s := fun s t =>
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  let C₀ : E →L[ℝ] E →L[ℝ] ℝ := (LinearMap.mk₂ ℝ (fun s t => V s t - J s t)
    (fun s t u => by simp only [hVadd, hJadd]; ring)
    (fun c s u => by simp only [hVsmul, hJsmul, smul_eq_mul]; ring)
    (fun u s t => by
      simp only [hVsymm u, hJsymm u, hVadd, hJadd]; ring)
    (fun c u s => by
      simp only [hVsymm u, hJsymm u, hVsmul, hJsmul, smul_eq_mul]; ring)).toContinuousBilinearMap
  have hC₀ : ∀ s t, C₀ s t = V s t - J s t := fun s t => rfl
  have hcov : ∀ t, Tendsto (fun n => modifiedCovariance (C n) (ν n) t t) atTop (𝓝 (modifiedCovariance C₀ ν₀ t t)) := by
    intro t
    have : modifiedCovariance C₀ ν₀ t t = V t t := by rw [modifiedCovariance, hC₀]; simp only [J]; ring
    rw [this]; exact hV t t
  have hpos : ∀ t, 0 ≤ C₀ t t := by
    intro t
    rw [hC₀, sub_nonneg]
    -- jumps outside a neighbourhood of the origin contribute at most the limit
    have h1 : ∀ k : ℕ, ∫ x, ⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ * cutoff (1 / ((k : ℝ) + 1)) x ∂ν₀ ≤ V t t := by
      intro k
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      refine le_of_tendsto_of_tendsto' (haway _ (by fun_prop) ⟨‖t‖ * ‖t‖, fun x => ?_⟩
        ⟨_, hk, fun x hx => by rw [cutoff_eq_zero hk hx.le, mul_zero]⟩) (hV t t) fun n => ?_
      · rw [abs_mul, abs_mul, abs_of_nonneg (cutoff_nonneg _ x)]
        calc _ ≤ ‖t‖ * ‖t‖ * 1 := by
              have := abs_inner_radialClip_le t x
              have := cutoff_nonneg (1 / ((k : ℝ) + 1)) x
              have := cutoff_le_one (1 / ((k : ℝ) + 1)) x
              gcongr
          _ = _ := mul_one _
      · have h2 : ∫ x, ⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ * cutoff (1 / ((k : ℝ) + 1)) x ∂(ν n) ≤
            ∫ x, ⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ ∂(ν n) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun x =>
            mul_nonneg (mul_self_nonneg _) (cutoff_nonneg _ x)) ((hν n).inner_radialClip_mul t t)
            (ae_of_all _ fun x => ?_)
          exact mul_le_of_le_one_right (mul_self_nonneg _) (cutoff_le_one _ x)
        rw [modifiedCovariance]
        linarith [hC n t]
    have h3 : Tendsto (fun k : ℕ => ∫ x, ⟪radialClip x, t⟫ * ⟪radialClip x, t⟫ *
        cutoff (1 / ((k : ℝ) + 1)) x ∂ν₀) atTop (𝓝 (J t t)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => ⟪radialClip x, t⟫ * ⟪radialClip x, t⟫)
        (fun k => Continuous.aestronglyMeasurable (by fun_prop)) (hν₀.inner_radialClip_mul t t)
        (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · rw [norm_mul, Real.norm_of_nonneg (mul_self_nonneg _), Real.norm_of_nonneg
          (cutoff_nonneg _ x)]
        exact mul_le_of_le_one_right (mul_self_nonneg _) (cutoff_le_one _ x)
      · rcases eq_or_ne x 0 with rfl | hx
        · simp
        refine tendsto_const_nhds.congr' ?_
        have h4 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (gt_mem_nhds (half_pos (norm_pos_iff.2 hx)))
        filter_upwards [h4] with k hk
        rw [cutoff_eq_one (by positivity) (by linarith), mul_one]
    exact le_of_tendsto' h3 h1
  have htrip : TendstoLevyTriplet b C ν atTop b₀ C₀ ν₀ := ⟨hb₀, hcov, haway⟩
  refine ⟨b₀, C₀, ν₀, hν₀, hν₀0, hpos, fun s t => by rw [hC₀, hC₀, hVsymm, hJsymm], fun t => ?_, htrip⟩
  refine tendsto_nhds_unique (h t) ?_
  simp_rw [hP]
  exact (Complex.continuous_exp.tendsto _).comp (htrip.tendsto_levyExponent hν hν₀ hC t)

end InfinitelyDivisible
