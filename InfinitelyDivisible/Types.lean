/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.LimitTheorem

/-!
# Convergence of types

For laws on a finite-dimensional inner product space and affine maps `x ↦ r • x + c` with `r > 0`:

* `exists_eq_dirac_of_norm_charFun_eq_one`: a law whose characteristic function has modulus one is
  degenerate.
* `affine_unique`: the affine map is determined by its effect on a nondegenerate law.
* `convergence_of_types`: if `P n → Q` and the images of `P n` under affine maps converge to `Q'`, with
  `Q` and `Q'` nondegenerate, then the affine maps converge, and `Q'` is the image of `Q` under the
  limit (Khintchine's theorem).
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The image of a measure under `x ↦ r • x + c`. -/
noncomputable def affineLaw (μ : Measure E) (r : ℝ) (c : E) : Measure E := μ.map fun x => r • x + c

omit [FiniteDimensional ℝ E] in
theorem measurable_affine (r : ℝ) (c : E) : Measurable fun x : E => r • x + c :=
  Continuous.measurable (by fun_prop)

instance isProbabilityMeasure_affineLaw (μ : Measure E) [IsProbabilityMeasure μ] (r : ℝ) (c : E) :
    IsProbabilityMeasure (affineLaw μ r c) := by unfold affineLaw; infer_instance

omit [FiniteDimensional ℝ E] in
theorem charFun_affineLaw (μ : Measure E) (r : ℝ) (c t : E) :
    charFun (affineLaw μ r c) t = exp (⟪c, t⟫ * I) * charFun μ (r • t) := by
  have h1 : affineLaw μ r c = (μ.map (r • ·)).map (· + c) := by
    rw [affineLaw, Measure.map_map (measurable_add_const' c) (measurable_const_smul r)]; rfl
  rw [h1, charFun_map_add_const, charFun_map_smul, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem norm_charFun_affineLaw (μ : Measure E) (r : ℝ) (c t : E) :
    ‖charFun (affineLaw μ r c) t‖ = ‖charFun μ (r • t)‖ := by
  rw [charFun_affineLaw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

omit [FiniteDimensional ℝ E] in
theorem affineLaw_affineLaw (μ : Measure E) (r r' : ℝ) (c c' : E) :
    affineLaw (affineLaw μ r c) r' c' = affineLaw μ (r' * r) (r' • c + c') := by
  rw [affineLaw, affineLaw, affineLaw, Measure.map_map (measurable_affine _ _) (measurable_affine _ _)]
  congr 1; funext x
  simp only [Function.comp_apply, smul_add, smul_smul, add_assoc]

/-- A law whose characteristic function has modulus one is a point mass. -/
theorem exists_eq_dirac_of_norm_charFun_eq_one {μ : Measure E} [IsProbabilityMeasure μ]
    (h : ∀ t, ‖charFun μ t‖ = 1) : ∃ x, μ = Measure.dirac x := by
  have hσi := levyIntegrable_of_isFiniteMeasure (symmetrizedLaw μ)
  have h1 : ∀ t, -(levyExponent 0 0 (symmetrizedLaw μ) t).re ≤ 0 * (1 + ‖t‖ ^ 2) := by
    intro t
    rw [levyExponent_re hσi, neg_neg, integral_one_sub_cos_symmetrizedLaw, h]; simp
  have h2 := integral_levyWeight_le_of_re (b := 0) (C := 0) hσi (fun _ => le_rfl) h1
  rw [integral_symmetrizedLaw μ (c := 1) continuous_levyWeight fun x => by
    rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _] at h2
  obtain ⟨y, hy⟩ := exists_le_integral (integrable_levyWeight_sub μ).integral_prod_left
  have h3 : ∫ x, levyWeight (x - y) ∂μ = 0 :=
    le_antisymm (hy.trans (by simpa using h2)) (integral_nonneg fun x => levyWeight_nonneg _)
  have hi : Integrable (fun x : E => levyWeight (x - y)) μ :=
    integrable_of_continuous_bounded μ (c := 1) (by fun_prop) fun x => by
      rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _
  rw [integral_eq_zero_iff_of_nonneg (fun x => levyWeight_nonneg _) hi] at h3
  have h4 : ∀ᵐ x ∂μ, x = y := by
    filter_upwards [h3] with x hx
    by_contra hne
    exact (levyWeight_pos (sub_ne_zero.2 hne)).ne' hx
  refine ⟨y, ?_⟩
  have h5 : μ.map (fun x => x) = μ.map (fun _ => y) := Measure.map_congr h4
  rw [Measure.map_id', Measure.map_const, measure_univ, one_smul] at h5
  exact h5

/-- A law that is not a point mass. -/
def IsNondegenerate (μ : Measure E) : Prop := ∀ x, μ ≠ Measure.dirac x

theorem eq_one_of_norm_charFun_smul_eq {μ : Measure E} [IsProbabilityMeasure μ]
    (hμ : IsNondegenerate μ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : ∀ t, ‖charFun μ (r • t)‖ = ‖charFun μ (r' • t)‖) : r = r' := by
  -- by symmetry it is enough to exclude `r < r'`
  have key : ∀ r r' : ℝ, 0 < r → 0 < r' → (∀ t, ‖charFun μ (r • t)‖ = ‖charFun μ (r' • t)‖) →
      ¬ r < r' := by
    intro r r' hr hr' h hlt
    set q := r / r'
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := (div_lt_one hr').2 hlt
    have h1 : ∀ t, ‖charFun μ t‖ = ‖charFun μ (q • t)‖ := fun t => by
      have := h (r'⁻¹ • t)
      rw [smul_smul, smul_smul, mul_inv_cancel₀ hr'.ne', one_smul] at this
      rw [← this]; rfl
    have h2 : ∀ (n : ℕ) t, ‖charFun μ t‖ = ‖charFun μ (q ^ n • t)‖ := by
      intro n
      induction n with
      | zero => intro t; simp
      | succ n ih => intro t; rw [ih, h1, smul_smul, pow_succ']
    refine absurd (exists_eq_dirac_of_norm_charFun_eq_one (μ := μ) fun t => ?_)
      (fun ⟨x, hx⟩ => hμ x hx)
    have h3 : Tendsto (fun n : ℕ => ‖charFun μ (q ^ n • t)‖) atTop (𝓝 ‖charFun μ ((0 : ℝ) • t)‖) :=
      ((continuous_charFun (μ := μ)).norm.tendsto _).comp
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).smul_const t)
    rw [zero_smul, charFun_zero, probReal_univ] at h3
    have h4 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => h2 n t) h3
    simpa using h4
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · exact absurd h1 (key r r' hr hr' h)
  · exact h1
  · exact absurd h1 (key r' r hr' hr fun t => (h t).symm)

theorem exists_ball_charFun_ne_zero (μ : Measure E) [IsProbabilityMeasure μ] :
    ∃ δ > 0, ∀ t ∈ Metric.ball (0 : E) δ, charFun μ t ≠ 0 :=
  Metric.eventually_nhds_iff_ball.1
    ((continuous_charFun (μ := μ)).continuousAt.eventually_ne (by simp))

/-- The affine map is determined by its effect on a nondegenerate law. -/
theorem affine_unique {μ : Measure E} [IsProbabilityMeasure μ] (hμ : IsNondegenerate μ) {r r' : ℝ}
    {c c' : E} (hr : 0 < r) (hr' : 0 < r') (h : affineLaw μ r c = affineLaw μ r' c') :
    r = r' ∧ c = c' := by
  have h1 : r = r' := eq_one_of_norm_charFun_smul_eq hμ hr hr' fun t => by
    rw [← norm_charFun_affineLaw μ r c, h, norm_charFun_affineLaw]
  subst h1
  refine ⟨rfl, ?_⟩
  obtain ⟨δ, hδ, hne⟩ := exists_ball_charFun_ne_zero (affineLaw μ r 0)
  have h2 : EqOn (fun t : E => (⟪c, t⟫ : ℂ) * I) (fun t => (⟪c', t⟫ : ℂ) * I)
      (Metric.ball (0 : E) δ) := by
    refine eqOn_of_exp_eq (convex_ball (0 : E) δ).isPreconnected (by fun_prop) (by fun_prop)
      (x₀ := 0) (by simpa using hδ) (by simp) fun t ht => ?_
    have h3 := congrArg (fun ρ => charFun ρ t) h
    simp only [charFun_affineLaw] at h3
    have h4 := hne t ht
    rw [charFun_affineLaw] at h4
    exact mul_right_cancel₀ (right_ne_zero_of_mul h4) h3
  have h5 : ∀ t ∈ Metric.ball (0 : E) δ, ⟪c - c', t⟫ = 0 := fun t ht => by
    have := mul_right_cancel₀ Complex.I_ne_zero (h2 ht)
    rw [inner_sub_left, sub_eq_zero]; exact_mod_cast this
  by_contra hne'
  have hd : 0 < ‖c - c'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne')
  have h6 := h5 ((δ / (2 * ‖c - c'‖)) • (c - c')) (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc δ / (2 * ‖c - c'‖) * ‖c - c'‖ = δ / 2 := by field_simp
      _ < δ := by linarith)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h6
  have : 0 < δ / (2 * ‖c - c'‖) * ‖c - c'‖ ^ 2 := by positivity
  linarith

/-- Under weak convergence, characteristic functions converge along convergent arguments. -/
theorem tendsto_charFun_of_tendsto {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop (𝓝 (charFun (Q : Measure E) t)))
    {x : ℕ → E} {x₀ : E} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n => charFun (P n : Measure E) (x n)) atTop (𝓝 (charFun (Q : Measure E) x₀)) := by
  have hu := tendstoUniformlyOn_charFun h (isCompact_closedBall x₀ 1)
  have hc : Tendsto (fun n => charFun (Q : Measure E) (x n)) atTop (𝓝 (charFun (Q : Measure E) x₀)) :=
    ((continuous_charFun (μ := (Q : Measure E))).tendsto x₀).comp hx
  rw [Metric.tendstoUniformlyOn_iff] at hu
  rw [Metric.tendsto_nhds] at hc ⊢
  intro ε hε
  filter_upwards [hu (ε / 2) (by positivity), hc (ε / 2) (by positivity),
    hx.eventually (Metric.closedBall_mem_nhds x₀ one_pos)] with n h1 h2 h3
  have := h1 (x n) h3
  rw [dist_comm] at this
  linarith [dist_triangle (charFun (P n : Measure E) (x n)) (charFun (Q : Measure E) (x n))
    (charFun (Q : Measure E) x₀)]

/-- **Convergence of types.** -/
theorem convergence_of_types {P : ℕ → ProbabilityMeasure E} {Q Q' : ProbabilityMeasure E}
    {r : ℕ → ℝ} {c : ℕ → E} (hr : ∀ n, 0 < r n)
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop (𝓝 (charFun (Q : Measure E) t)))
    (h' : ∀ t, Tendsto (fun n => charFun (affineLaw (P n : Measure E) (r n) (c n)) t) atTop
      (𝓝 (charFun (Q' : Measure E) t)))
    (hQ : IsNondegenerate (Q : Measure E)) (hQ' : IsNondegenerate (Q' : Measure E)) :
    ∃ r₀ > 0, ∃ c₀, Tendsto r atTop (𝓝 r₀) ∧ Tendsto c atTop (𝓝 c₀) ∧
      (Q' : Measure E) = affineLaw (Q : Measure E) r₀ c₀ := by
  let P' : ℕ → ProbabilityMeasure E := fun n => ⟨affineLaw (P n : Measure E) (r n) (c n), inferInstance⟩
  have h'' : ∀ t, Tendsto (fun n => charFun (P' n : Measure E) t) atTop
      (𝓝 (charFun (Q' : Measure E) t)) := h'
  -- the scales are bounded
  have hup : ∃ M : ℕ, ∀ᶠ n in atTop, r n ≤ M := by
    by_contra hcon
    push Not at hcon
    obtain ⟨φ, hφ, hφr⟩ := extraction_forall_of_frequently (P := fun (M : ℕ) n => (M : ℝ) < r n)
      hcon
    obtain ⟨x, hx⟩ := exists_eq_dirac_of_norm_charFun_eq_one (μ := (Q : Measure E)) fun t => by
      have hinv : Tendsto (fun k => (r (φ k))⁻¹ • t) atTop (𝓝 ((0 : ℝ) • t)) :=
        (tendsto_inv_atTop_zero.comp
          (tendsto_atTop_mono (fun k => (hφr k).le) tendsto_natCast_atTop_atTop)).smul_const t
      have h1 := (tendsto_charFun_of_tendsto (P := P' ∘ φ)
        (fun t => (h'' t).comp hφ.tendsto_atTop) hinv).norm
      have h2 := ((h t).comp hφ.tendsto_atTop).norm
      have h3 := tendsto_nhds_unique h2 (h1.congr fun k => ?_)
      · rw [h3]; simp
      · change ‖charFun (affineLaw (P (φ k) : Measure E) (r (φ k)) (c (φ k))) _‖ = _
        rw [norm_charFun_affineLaw, smul_smul, mul_inv_cancel₀ (hr _).ne', one_smul]
        rfl
    exact hQ x hx
  have hlo : ∃ M : ℕ, ∀ᶠ n in atTop, 1 / ((M : ℝ) + 1) ≤ r n := by
    by_contra hcon
    push Not at hcon
    obtain ⟨φ, hφ, hφr⟩ := extraction_forall_of_frequently
      (P := fun (M : ℕ) n => r n < 1 / ((M : ℝ) + 1)) hcon
    obtain ⟨x, hx⟩ := exists_eq_dirac_of_norm_charFun_eq_one (μ := (Q' : Measure E)) fun t => by
      have h0 : Tendsto (fun k => r (φ k) • t) atTop (𝓝 ((0 : ℝ) • t)) :=
        (squeeze_zero (fun k => (hr _).le) (fun k => (hφr k).le)
          tendsto_one_div_add_atTop_nhds_zero_nat).smul_const t
      have h1 := (tendsto_charFun_of_tendsto (P := P ∘ φ)
        (fun t => (h t).comp hφ.tendsto_atTop) h0).norm
      have h2 := ((h'' t).comp hφ.tendsto_atTop).norm
      have h3 := tendsto_nhds_unique h2 (h1.congr fun k => ?_)
      · rw [h3]; simp
      · exact (norm_charFun_affineLaw _ _ _ _).symm
    exact hQ' x hx
  obtain ⟨M, hM⟩ := hup
  obtain ⟨m, hm⟩ := hlo
  -- the translations are bounded, by tightness of both sequences
  have hcb : ∃ R : ℝ, ∀ᶠ n in atTop, ‖c n‖ ≤ R := by
    have t1 := isTightMeasureSet_of_tendsto_charFun
      (continuous_charFun (μ := (Q : Measure E))).continuousAt h
    have t2 := isTightMeasureSet_of_tendsto_charFun
      (continuous_charFun (μ := (Q' : Measure E))).continuousAt h''
    have l1 := tendsto_measure_compl_closedBall_of_isTightMeasureSet t1 (0 : E)
    have l2 := tendsto_measure_compl_closedBall_of_isTightMeasureSet t2 (0 : E)
    have hquarter : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.2 (by norm_num)
    obtain ⟨R, ⟨hR1, hR2⟩, hR0⟩ := ((l1.eventually (gt_mem_nhds hquarter)).and
      (l2.eventually (gt_mem_nhds hquarter))).and (eventually_ge_atTop 0) |>.exists
    refine ⟨R + M * R, ?_⟩
    filter_upwards [hM] with n hn
    have e1 : (P n : Measure E) (Metric.closedBall 0 R)ᶜ < ENNReal.ofReal (1 / 4) :=
      (le_iSup₂ (f := fun (μ : Measure E) (_ : μ ∈ range fun n => (P n : Measure E)) =>
        μ (Metric.closedBall 0 R)ᶜ) (P n : Measure E) (mem_range_self n)).trans_lt hR1
    have e2 : (P n : Measure E) ((fun x => r n • x + c n) ⁻¹' (Metric.closedBall 0 R)ᶜ) <
        ENNReal.ofReal (1 / 4) := by
      rw [← Measure.map_apply (measurable_affine _ _) measurableSet_closedBall.compl]
      exact (le_iSup₂ (f := fun (μ : Measure E) (_ : μ ∈ range fun n => (P' n : Measure E)) =>
        μ (Metric.closedBall 0 R)ᶜ) (P' n : Measure E) (mem_range_self n)).trans_lt hR2
    obtain ⟨x, hx⟩ : ∃ x, x ∉ (Metric.closedBall (0 : E) R)ᶜ ∪
        (fun x => r n • x + c n) ⁻¹' (Metric.closedBall 0 R)ᶜ := by
      by_contra hcon
      push Not at hcon
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) := by
        rw [← measure_univ (μ := (P n : Measure E)), ← eq_univ_of_forall hcon]
        exact (measure_union_le _ _).trans (add_le_add e1.le e2.le)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one,
        ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h1
      norm_num at h1
    simp only [mem_union, mem_compl_iff, mem_preimage, not_or, not_not, mem_closedBall_zero_iff]
      at hx
    have h2 : c n = (r n • x + c n) - r n • x := by abel
    rw [h2]
    refine (norm_sub_le _ _).trans (add_le_add hx.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg (hr n).le]
    exact mul_le_mul hn hx.1 (norm_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨R, hR⟩ := hcb
  set K : Set (ℝ × E) := Icc (1 / ((m : ℝ) + 1)) (M : ℝ) ×ˢ Metric.closedBall 0 R with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hmem : ∀ᶠ n in atTop, (r n, c n) ∈ K := by
    filter_upwards [hM, hm, hR] with n h1 h2 h3
    exact ⟨⟨h2, h1⟩, by simpa using h3⟩
  have hpos : ∀ p ∈ K, 0 < p.1 := fun p hp =>
    lt_of_lt_of_le (by positivity) hp.1.1
  -- every cluster point gives the affine map from `Q` to `Q'`
  have hclus : ∀ p ∈ K, MapClusterPt p atTop (fun n => (r n, c n)) →
      (Q' : Measure E) = affineLaw (Q : Measure E) p.1 p.2 := by
    intro p hp hcl
    obtain ⟨φ, hφ, hlim⟩ := hcl.tendsto_subseq
    have l1 : Tendsto (fun k => r (φ k)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
    have l2 : Tendsto (fun k => c (φ k)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h1 := (h' t).comp hφ.tendsto_atTop
    refine tendsto_nhds_unique h1 ?_
    rw [charFun_affineLaw]
    have h2 := tendsto_charFun_of_tendsto (P := P ∘ φ) (fun t => (h t).comp hφ.tendsto_atTop)
      (l1.smul_const t)
    have h3 : Tendsto (fun k => exp ((⟪c (φ k), t⟫ : ℂ) * I)) atTop (𝓝 (exp (⟪p.2, t⟫ * I))) :=
      (Continuous.tendsto (f := fun x : E => exp ((⟪x, t⟫ : ℂ) * I)) (by fun_prop) p.2).comp l2
    refine (h3.mul h2).congr fun k => ?_
    simp only [Function.comp_apply, charFun_affineLaw]
  obtain ⟨p, hp, hcl⟩ := hK.exists_mapClusterPt (f := atTop) (u := fun n => (r n, c n))
    (tendsto_principal.2 hmem)
  have hQp := hclus p hp hcl
  have hlim : Tendsto (fun n => (r n, c n)) atTop (𝓝 p) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt hmem fun q hq hqc => ?_
    have := affine_unique hQ (hpos q hq) (hpos p hp) ((hclus q hq hqc).symm.trans hQp)
    exact Prod.ext this.1 this.2
  exact ⟨p.1, hpos p hp, p.2, (continuous_fst.tendsto p).comp hlim,
    (continuous_snd.tendsto p).comp hlim, hQp⟩

end InfinitelyDivisible
