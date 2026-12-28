/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.DomainAttraction

/-!
# Regular variation in polar coordinates, and tail balance on the line

* `isRegularlyVaryingLaw_iff_spectral`: `P` is regularly varying with limit `stableLevyMeasure α σ`, `σ` a
  probability measure on the unit sphere, if and only if the tail `P(‖X‖ > x)` is regularly varying
  with index `-α` and the conditional law of `X / ‖X‖` given `‖X‖ > x` converges weakly to `σ`.
* `inDomainOfAttraction_iff_spectral`: the resulting description of domains of attraction.
* `inDomainOfAttraction_real_iff`: on the line, the domain of attraction of a stable law with index
  `α ∈ (0, 2)` consists of the laws with a regularly varying tail `P(|X| > x)` of index `-α` and
  convergent tail balance `P(X > x) / P(|X| > x)`.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem FiniteTails.integrableOn {κ : Measure E} (hκ : FiniteTails κ) {h : E → ℝ}
    (hh : Measurable h) {c : ℝ} (hc : ∀ x, |h x| ≤ c) {r : ℝ} (hr : 0 < r) :
    IntegrableOn h {x | r < ‖x‖} κ :=
  Measure.integrableOn_of_bounded (M := c) (hκ r hr) hh.aestronglyMeasurable
    (Eventually.of_forall hc)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Integrals of bounded continuous functions over the complement of a ball converge. -/
theorem TendstoAwayFromZero.tendsto_setIntegral {κ : ι → Measure E} {ν : Measure E}
    (h : TendstoAwayFromZero κ l ν) (hκ : ∀ n, FiniteTails (κ n)) (hν : FiniteTails ν) {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousAt (normTailMass ν) r) (g : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ x in {x | r < ‖x‖}, g x ∂(κ n)) l (𝓝 (∫ x in {x | r < ‖x‖}, g x ∂ν)) := by
  have hc0 : 0 ≤ ‖g‖ := norm_nonneg g
  have hmeas := measurableSet_norm_gt (E := E) r
  -- comparison with a continuous cutoff
  have hcmp : ∀ (ρ : Measure E), FiniteTails ρ → ∀ η : ℝ, 0 < η →
      |∫ x in {x | r < ‖x‖}, g x ∂ρ - ∫ x, g x * ramp r (r + η) x ∂ρ| ≤
        ‖g‖ * (normTailMass ρ r - normTailMass ρ (r + η)) := by
    intro ρ hρ η hη
    have i1 : Integrable (indicator {x : E | r < ‖x‖} g) ρ :=
      (integrable_indicator_iff hmeas).2
        (hρ.integrableOn g.continuous.measurable g.norm_coe_le_norm hr)
    have i2 : Integrable (fun x => g x * ramp r (r + η) x) ρ :=
      integrable_of_vanishing hρ (g.continuous.mul (continuous_ramp _ _)).aestronglyMeasurable hr
        (c := ‖g‖) (fun x => by
          rw [norm_mul, Real.norm_of_nonneg (ramp_nonneg _ _ x)]
          exact (mul_le_of_le_one_right (norm_nonneg _) (ramp_le_one _ _ x)).trans
            (g.norm_coe_le_norm x)) fun x hx => by rw [ramp_eq_zero (by linarith) hx, mul_zero]
    have i3 : ∀ s, 0 < s → Integrable (indicator {x : E | s < ‖x‖} fun _ => (1 : ℝ)) ρ := fun s hs =>
      (integrable_indicator_iff (measurableSet_norm_gt s)).2 (integrableOn_const (hρ s hs))
    have e3 : ∀ s, ∫ x, indicator {x : E | s < ‖x‖} (fun _ => (1 : ℝ)) x ∂ρ = normTailMass ρ s :=
      fun s => by
        rw [integral_indicator_const _ (measurableSet_norm_gt s), smul_eq_mul, mul_one]; rfl
    rw [← integral_indicator hmeas, ← integral_sub i1 i2, ← e3 r, ← e3 (r + η),
      ← integral_sub (i3 r hr) (i3 _ (by linarith)), ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (((i3 r hr).sub (i3 _ (by linarith))).const_mul _)
      (Eventually.of_forall fun x => ?_)
    have hg := g.norm_coe_le_norm x
    by_cases h1 : r < ‖x‖
    · by_cases h2 : r + η < ‖x‖
      · rw [indicator_of_mem (by exact h1), indicator_of_mem (by exact h1),
          indicator_of_mem (by exact h2), ramp_eq_one (by linarith) h2.le]
        simp
      · rw [indicator_of_mem (by exact h1), indicator_of_mem (by exact h1),
          indicator_of_notMem (by exact h2)]
        have e : g x - g x * ramp r (r + η) x = g x * (1 - ramp r (r + η) x) := by ring
        rw [e, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 (ramp_le_one _ _ x)), sub_zero, mul_one]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (by linarith [ramp_nonneg r (r + η) x])).trans hg
    · have h2 : ¬ r + η < ‖x‖ := fun h2 => h1 (by linarith)
      rw [indicator_of_notMem (by exact h1), indicator_of_notMem (by exact h1),
        indicator_of_notMem (by exact h2), ramp_eq_zero (by linarith) (not_lt.1 h1)]
      simp
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcont (ε / (4 * (‖g‖ + 1))) (by positivity)
  have hη := hδc (x := r + δ / 2) (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  -- a continuity point of the tail is not needed at `r + δ / 2`; use a ramp beyond it
  have t1 := h.tendsto_normTailMass hκ hν hr hcont
  have t2 := h.tendsto_ramp (show 0 < r + δ / 4 by positivity) (show r + δ / 4 < r + δ / 2 by linarith)
  have t3 := h (fun x => g x * ramp r (r + δ / 4) x) (g.continuous.mul (continuous_ramp _ _))
    ⟨‖g‖, fun x => by
      rw [abs_mul, abs_of_nonneg (ramp_nonneg _ _ x)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ramp_le_one _ _ x)).trans
        (g.norm_coe_le_norm x)⟩
    ⟨r, hr, fun x hx => by rw [ramp_eq_zero (by linarith) hx.le, mul_zero]⟩
  have b1 := le_integral_ramp hν (show 0 < r + δ / 4 by positivity)
    (show r + δ / 4 < r + δ / 2 by linarith)
  have b2 := hcmp ν hν (δ / 4) (by positivity)
  have b3 := integral_ramp_le hν (show 0 < r + δ / 4 by positivity)
    (show r + δ / 4 < r + δ / 2 by linarith)
  set q := ε / (4 * (‖g‖ + 1)) with hq
  have hq0 : 0 < q := by positivity
  have hgq : ‖g‖ * q ≤ ε / 4 := by
    rw [hq, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [Real.dist_eq, abs_lt] at hη
  filter_upwards [(t1.sub t2).eventually_lt_const (show normTailMass ν r -
      ∫ x, ramp (r + δ / 4) (r + δ / 2) x ∂ν < q by linarith [hη.1]),
    Metric.tendsto_nhds.1 t3 (ε / 4) (by positivity)] with n h1 h2
  have c1 := hcmp (κ n) (hκ n) (δ / 4) (by positivity)
  have c2 := integral_ramp_le (hκ n) (show 0 < r + δ / 4 by positivity)
    (show r + δ / 4 < r + δ / 2 by linarith)
  have d1 : ‖g‖ * (normTailMass (κ n) r - normTailMass (κ n) (r + δ / 4)) ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) hc0).trans hgq
  have d2 : ‖g‖ * (normTailMass ν r - normTailMass ν (r + δ / 4)) ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left ?_ hc0).trans hgq
    linarith [hη.1]
  rw [Real.dist_eq, abs_lt] at h2
  have c1' := abs_le.1 (c1.trans d1)
  have b2' := abs_le.1 (b2.trans d2)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [c1'.1, c1'.2, b2'.1, b2'.2, h2.1, h2.2]

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem radialClip_eq_dir {x : E} (hx : 1 ≤ ‖x‖) : radialClip x = ‖x‖⁻¹ • x := by
  rw [radialClip, max_eq_right hx]

/-- The normalized integral of a function of the direction over `{‖x‖ > r}`. -/
noncomputable def directionalTailIntegral (κ : Measure E) (r : ℝ) (g : E → ℝ) : ℝ :=
  ∫ x in {x | r < ‖x‖}, g (‖x‖⁻¹ • x) ∂κ

theorem directionalTailIntegral_map_smul (κ : Measure E) {u : ℝ} (hu : 0 < u) (r : ℝ) (g : E → ℝ)
    (hg : Continuous g) : directionalTailIntegral (κ.map (u • ·)) r g = directionalTailIntegral κ (r / u) g := by
  rw [directionalTailIntegral, directionalTailIntegral, setIntegral_map (f := fun x : E => g (‖x‖⁻¹ • x))
    (measurableSet_norm_gt r) (hg.measurable.comp measurable_dir).aestronglyMeasurable (measurable_smul_const u).aemeasurable]
  have h1 : (fun x : E => u • x) ⁻¹' {x | r < ‖x‖} = {x | r / u < ‖x‖} := by
    ext x
    change r < ‖u • x‖ ↔ r / u < ‖x‖
    rw [norm_smul, Real.norm_of_nonneg hu.le, div_lt_iff₀ hu, mul_comm]
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [norm_smul, Real.norm_of_nonneg hu.le, smul_smul]
  congr 2
  field_simp

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem directionalTailIntegral_smul (κ : Measure E) (u : ℝ≥0) (r : ℝ) (g : E → ℝ) :
    directionalTailIntegral (u • κ) r g = u * directionalTailIntegral κ r g := by
  rw [directionalTailIntegral, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  rfl

variable {α : ℝ} {σ : Measure E}

theorem directionalTailIntegral_stableLevyMeasure (hα : 0 < α) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) {r : ℝ}
    (hr : 0 < r) (g : E → ℝ) (hg : Continuous g) :
    directionalTailIntegral (stableLevyMeasure α σ) r g = r ^ (-α) * ∫ u, g u ∂σ := by
  have h1 : ((stableLevyMeasure α σ).restrict {x | r < ‖x‖}).map (fun x => ‖x‖⁻¹ • x) =
      ENNReal.ofReal (r ^ (-α)) • σ := by
    ext B hB
    rw [Measure.map_apply measurable_dir hB, Measure.restrict_apply (measurable_dir hB), inter_comm,
      smul_apply, smul_eq_mul]
    exact stableLevyMeasure_apply_polar hα hσ hB hr
  rw [directionalTailIntegral, ← integral_map (f := g) measurable_dir.aemeasurable
    hg.aestronglyMeasurable, h1, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]

theorem normTailMass_stableLevyMeasure (hα : 0 < α) (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) {r : ℝ}
    (hr : 0 < r) : normTailMass (stableLevyMeasure α σ) r = r ^ (-α) * σ.real univ := by
  rw [normTailMass, measureReal_def, stableLevyMeasure_norm_gt hα hσ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- Convergence away from the origin from convergence of the integrals of functions of the direction
over complements of balls. -/
theorem tendstoAwayFromZero_of_directionalTailIntegral {κ : ι → Measure E} {ν : Measure E} (hκ : ∀ n, FiniteTails (κ n))
    (hν : FiniteTails ν) (hinf : Tendsto (normTailMass ν) atTop (𝓝 0))
    (h : ∀ r : ℝ, 0 < r → ∀ g : E →ᵇ ℝ,
      Tendsto (fun n => directionalTailIntegral (κ n) r g) l (𝓝 (directionalTailIntegral ν r g))) :
    TendstoAwayFromZero κ l ν := by
  rintro f hf ⟨c, hc⟩ ⟨ε, hε, hf0⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have htail : ∀ r : ℝ, 0 < r → Tendsto (fun n => normTailMass (κ n) r) l (𝓝 (normTailMass ν r)) := by
    intro r hr
    have h1 := h r hr (BoundedContinuousFunction.const E 1)
    simpa [directionalTailIntegral, normTailMass] using h1
  -- a bounded continuous function with a scaled argument
  let G : ℝ → E →ᵇ ℝ := fun a =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun u => f (a • u)) (by fun_prop) c
      fun u => hc _
  set r₀ := ε / 2
  have hr₀ : 0 < r₀ := by positivity
  let A : ℝ → ℝ → Set E := fun a b => {x | a < ‖x‖ ∧ ‖x‖ ≤ b}
  have hAm : ∀ a b, MeasurableSet (A a b) := fun a b =>
    (measurableSet_norm_gt a).inter (measurableSet_le measurable_norm measurable_const)
  have hAsub : ∀ a b, A a b ⊆ {x | a < ‖x‖} := fun a b x hx => hx.1
  have hsplit : ∀ (ρ : Measure E), FiniteTails ρ → ∀ (F : E → ℝ), Measurable F → (∀ x, |F x| ≤ c) →
      ∀ a b, 0 < a → a ≤ b → ∫ x in {x | a < ‖x‖}, F x ∂ρ =
        ∫ x in A a b, F x ∂ρ + ∫ x in {x | b < ‖x‖}, F x ∂ρ := by
    intro ρ hρ F hF hFc a b ha hab
    have hun : {x : E | a < ‖x‖} = A a b ∪ {x | b < ‖x‖} := by
      ext x
      constructor
      · intro hx
        rcases le_or_gt ‖x‖ b with h1 | h1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr h1
      · rintro (hx | hx)
        · exact hx.1
        · exact lt_of_le_of_lt hab hx
    rw [hun]
    refine setIntegral_union (disjoint_left.2 fun x hx hx' => absurd hx.2 (not_le.2 hx'))
      (measurableSet_norm_gt b) ?_ (hρ.integrableOn hF hFc (ha.trans_le hab))
    exact (hρ.integrableOn hF hFc ha).mono_set (hAsub a b)
  have hAmass : ∀ (ρ : Measure E), FiniteTails ρ → ∀ a b, 0 < a → a ≤ b →
      ρ.real (A a b) = normTailMass ρ a - normTailMass ρ b := by
    intro ρ hρ a b ha hab
    have hsub : {x : E | b < ‖x‖} ⊆ {x | a < ‖x‖} := fun x hx => lt_of_le_of_lt hab hx
    rw [normTailMass, normTailMass, ← measureReal_sdiff hsub (measurableSet_norm_gt b) (hρ a ha)]
    congr 1
    ext x
    exact and_congr_right fun _ => not_lt.symm
  have hdirm : ∀ a, Measurable fun x : E => f (a • ‖x‖⁻¹ • x) := fun a =>
    hf.measurable.comp ((measurable_smul_const a).comp measurable_dir)
  rw [Metric.tendsto_nhds]
  intro e he
  set T := normTailMass ν r₀ with hT
  have hT0 : 0 ≤ T := normTailMass_nonneg _ _
  set η := e / (8 * (T + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, r₀ < R ∧ normTailMass ν R < e / (8 * (c + 1)) :=
    ((eventually_gt_atTop r₀).and (hinf.eventually (gt_mem_nhds (by positivity)))).exists
  have huc := (isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc η hη0
  obtain ⟨m, hm⟩ := exists_nat_gt ((R - r₀) / δ)
  have hm0 : 0 < (m : ℝ) := lt_of_le_of_lt (div_nonneg (by linarith) hδ.le) hm
  set w := (R - r₀) / m with hw
  have hw0 : 0 < w := div_pos (by linarith) hm0
  have hwδ : w < δ := by rw [hw, div_lt_iff₀ hm0]; rwa [div_lt_iff₀ hδ, mul_comm] at hm
  -- one annulus
  have hann : ∀ (ρ : Measure E), FiniteTails ρ → ∀ a, r₀ ≤ a → a + w ≤ R →
      |∫ x in A a (a + w), f x ∂ρ - (directionalTailIntegral ρ a (G a) - directionalTailIntegral ρ (a + w) (G a))| ≤
        η * (normTailMass ρ a - normTailMass ρ (a + w)) := by
    intro ρ hρ a ha haR
    have ha0 : 0 < a := hr₀.trans_le ha
    have h1 := hsplit ρ hρ _ (hdirm a) (fun x => hc _) a (a + w) ha0 (by linarith)
    have h2 : directionalTailIntegral ρ a (G a) - directionalTailIntegral ρ (a + w) (G a) =
        ∫ x in A a (a + w), f (a • ‖x‖⁻¹ • x) ∂ρ := by
      change ∫ x in {x | a < ‖x‖}, f (a • ‖x‖⁻¹ • x) ∂ρ -
        ∫ x in {x | a + w < ‖x‖}, f (a • ‖x‖⁻¹ • x) ∂ρ = _
      rw [h1]; ring
    have i1 : IntegrableOn f (A a (a + w)) ρ :=
      (hρ.integrableOn hf.measurable hc ha0).mono_set (hAsub _ _)
    have i2 : IntegrableOn (fun x : E => f (a • ‖x‖⁻¹ • x)) (A a (a + w)) ρ :=
      (hρ.integrableOn (hdirm a) (fun x => hc _) ha0).mono_set (hAsub _ _)
    rw [h2, ← integral_sub i1 i2, ← hAmass ρ hρ a _ ha0 (by linarith)]
    rw [← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const ?_ fun x hx => ?_
    · exact lt_of_le_of_lt (measure_mono (hAsub _ _)) (hρ a ha0).lt_top
    · have hx0 : 0 < ‖x‖ := ha0.trans hx.1
      have hu1 : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne']
      have hxe : x = ‖x‖ • ‖x‖⁻¹ • x := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
      refine le_of_lt (hδu x ?_ _ ?_ ?_)
      · rw [mem_closedBall_zero_iff]; exact hx.2.trans haR
      · rw [mem_closedBall_zero_iff, norm_smul, hu1, mul_one, Real.norm_of_nonneg ha0.le]; linarith
      · rw [dist_eq_norm]
        nth_rewrite 1 [hxe]
        rw [← sub_smul, norm_smul, hu1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [hx.1])]
        linarith [hx.2]
  -- all annuli up to `r₀ + k w`
  have hind : ∀ k : ℕ, r₀ + k * w ≤ R → ∀ e' > 0, ∀ᶠ n in l,
      |∫ x in A r₀ (r₀ + k * w), f x ∂(κ n) - ∫ x in A r₀ (r₀ + k * w), f x ∂ν| ≤
        η * (normTailMass (κ n) r₀ - normTailMass (κ n) (r₀ + k * w)) +
          η * (normTailMass ν r₀ - normTailMass ν (r₀ + k * w)) + e' := by
    intro k
    induction k with
    | zero =>
      intro _ e' he'
      refine Eventually.of_forall fun n => ?_
      have : A r₀ (r₀ + (0 : ℕ) * w) = ∅ := by
        ext x
        simp only [A, mem_ofPred_eq, mem_empty_iff_false, iff_false, Nat.cast_zero, zero_mul, add_zero]
        rintro ⟨h1, h2⟩; linarith
      rw [this]; simp [he'.le]
    | succ k ih =>
      intro hk e' he'
      have hk' : r₀ + k * w + w ≤ R := by push_cast at hk; linarith
      have ha : r₀ ≤ r₀ + k * w := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hw0.le; linarith
      have ha0 : 0 < r₀ + k * w := hr₀.trans_le ha
      have e1 : r₀ + ((k + 1 : ℕ) : ℝ) * w = r₀ + k * w + w := by push_cast; ring
      have hAA : ∀ (ρ : Measure E), FiniteTails ρ → ∫ x in A r₀ (r₀ + k * w + w), f x ∂ρ =
          ∫ x in A r₀ (r₀ + k * w), f x ∂ρ + ∫ x in A (r₀ + k * w) (r₀ + k * w + w), f x ∂ρ := by
        intro ρ hρ
        have a1 := hsplit ρ hρ f hf.measurable hc r₀ (r₀ + k * w) hr₀ ha
        have a2 := hsplit ρ hρ f hf.measurable hc r₀ (r₀ + k * w + w) hr₀ (by linarith)
        have a3 := hsplit ρ hρ f hf.measurable hc (r₀ + k * w) (r₀ + k * w + w) ha0 (by linarith)
        linarith
      have hlim := ((h _ ha0 (G (r₀ + k * w))).sub (h (r₀ + k * w + w) (by linarith)
        (G (r₀ + k * w))))
      filter_upwards [ih (by linarith) (e' / 2) (by positivity),
        Metric.tendsto_nhds.1 hlim (e' / 2) (by positivity)] with n h1 h2
      rw [e1, hAA _ (hκ n), hAA _ hν]
      have h3 := hann (κ n) (hκ n) _ ha hk'
      have h4 := hann ν hν _ ha hk'
      rw [Real.dist_eq, abs_lt] at h2
      rw [abs_le] at h1 h3 h4 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]
  have hRm : r₀ + (m : ℝ) * w = R := by rw [hw]; field_simp; ring
  have hfinal := hind m hRm.le (e / 8) (by positivity)
  rw [hRm] at hfinal
  -- reduce the full integrals
  have hfull : ∀ (ρ : Measure E), FiniteTails ρ →
      |∫ x, f x ∂ρ - ∫ x in A r₀ R, f x ∂ρ| ≤ c * normTailMass ρ R := by
    intro ρ hρ
    have a1 : ∫ x, f x ∂ρ = ∫ x in {x | r₀ < ‖x‖}, f x ∂ρ := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hf0 x ?_).symm
      have : ‖x‖ ≤ r₀ := not_lt.1 hx
      have : r₀ < ε := by simp only [r₀]; linarith
      linarith
    rw [a1, hsplit ρ hρ f hf.measurable hc r₀ R hr₀ hR1.le, add_sub_cancel_left, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const (hρ R (hr₀.trans hR1)).lt_top fun x _ => hc x
  filter_upwards [hfinal, (htail r₀ hr₀).eventually (gt_mem_nhds (lt_add_one T)),
    (htail R (hr₀.trans hR1)).eventually (gt_mem_nhds hR)] with n h1 h2 h3
  have b1 := hfull (κ n) (hκ n)
  have b2 := hfull ν hν
  have b3 : c * normTailMass (κ n) R ≤ e / 8 := by
    calc _ ≤ c * (e / (8 * (c + 1))) := by gcongr
      _ ≤ e / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b4 : c * normTailMass ν R ≤ e / 8 := by
    calc _ ≤ c * (e / (8 * (c + 1))) := by gcongr
      _ ≤ e / 8 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have b5 : η * (T + 1) = e / 8 := by rw [hη]; field_simp
  have b6 : η * (normTailMass (κ n) r₀ - normTailMass (κ n) R) ≤ e / 8 := by
    rw [← b5]; gcongr; linarith [normTailMass_nonneg (κ n) R]
  have b7 : η * (normTailMass ν r₀ - normTailMass ν R) ≤ e / 8 := by
    rw [← b5]; gcongr; linarith [normTailMass_nonneg ν R]
  rw [abs_le] at h1 b1 b2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, b1.1, b1.2, b2.1, b2.2]

variable {P : Measure E} [IsProbabilityMeasure P]

/-- **Regular variation in polar coordinates**, for every index `α > 0`. -/
theorem isRegularlyVaryingLaw_iff_spectral [IsProbabilityMeasure σ] (hα : 0 < α)
    (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) : IsRegularlyVaryingLaw P (stableLevyMeasure α σ) ↔
      IsRegularlyVarying (normTailMass P) (-α) ∧ ∀ g : E →ᵇ ℝ,
        Tendsto (fun x => directionalTailIntegral P x g / normTailMass P x) atTop (𝓝 (∫ u, g u ∂σ)) := by
  have hν : FiniteTails (stableLevyMeasure α σ) := fun r hr => by
    rw [stableLevyMeasure_norm_gt hα hσ hr]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hhom := isHomogeneous_stableLevyMeasure hα σ
  have ht1 : normTailMass (stableLevyMeasure α σ) 1 = 1 := by
    rw [normTailMass_stableLevyMeasure hα hσ one_pos]; simp
  have hval : ∀ (r : ℝ) (g : E → ℝ), Continuous g → ∀ x, 0 < x →
      directionalTailIntegral ((normTailMass P x)⁻¹.toNNReal • P.map (x⁻¹ • ·)) r g =
        directionalTailIntegral P (r * x) g / normTailMass P x := by
    intro r g hg x hx
    rw [directionalTailIntegral_smul, directionalTailIntegral_map_smul P (inv_pos.2 hx) r g hg, div_inv_eq_mul,
      Real.coe_toNNReal _ (inv_nonneg.2 (normTailMass_nonneg P x))]
    ring
  constructor
  · intro h
    have hne : stableLevyMeasure α σ ≠ 0 := by
      intro h0
      rw [h0] at ht1
      simp [normTailMass] at ht1
    refine ⟨(h.isRegularlyVarying hν (stableLevyMeasure_singleton_zero hσ) hne hhom).1, fun g => ?_⟩
    let g' : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => g (radialClip x))
      (by fun_prop) ‖g‖ fun x => g.norm_coe_le_norm _
    have hg' : ∀ κ : Measure E, ∫ x in {x | 1 < ‖x‖}, g' x ∂κ = directionalTailIntegral κ 1 g := fun κ =>
      setIntegral_congr_fun (measurableSet_norm_gt 1) fun x hx => by
        change g (radialClip x) = g (‖x‖⁻¹ • x)
        rw [radialClip_eq_dir (le_of_lt hx)]
    have h1 := h.tendsto_setIntegral (fun n => finiteTails_of_isFiniteMeasure _) hν
      one_pos (hhom.continuousAt_normTailMass one_pos) g'
    simp only [hg'] at h1
    rw [directionalTailIntegral_stableLevyMeasure hα hσ one_pos g g.continuous, Real.one_rpow, one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [hval 1 g g.continuous x hx, one_mul]
  · rintro ⟨hrv, hdir⟩
    refine tendstoAwayFromZero_of_directionalTailIntegral (fun n => finiteTails_of_isFiniteMeasure _) hν
      (hhom.tendsto_normTailMass_zero hα) fun r hr g => ?_
    rw [directionalTailIntegral_stableLevyMeasure hα hσ hr g g.continuous]
    have h1 := (hrv.tendsto r hr).mul ((hdir g).comp (tendsto_id.const_mul_atTop hr))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0, (tendsto_id.const_mul_atTop hr).eventually hrv.pos]
      with x hx hpos
    rw [hval r g g.continuous x hx]
    simp only [Function.comp_apply, id] at hpos ⊢
    field_simp

/-- **Domains of attraction in terms of the radial tail and the spectral measure.** -/
theorem inDomainOfAttraction_iff_spectral [IsFiniteMeasure σ] (hα : α ∈ Ioo (0 : ℝ) 2)
    (hσ : ∀ᵐ u ∂σ, ‖u‖ = 1) (hσ0 : σ ≠ 0) {Q : Measure E} {b : E}
    (hQ : HasLevyTriplet Q b 0 (stableLevyMeasure α σ)) : InDomainOfAttraction P Q ↔
      IsRegularlyVarying (normTailMass P) (-α) ∧ ∀ g : E →ᵇ ℝ,
        Tendsto (fun x => directionalTailIntegral P x g / normTailMass P x) atTop
          (𝓝 ((σ.real univ)⁻¹ * ∫ u, g u ∂σ)) := by
  have hhom := isHomogeneous_stableLevyMeasure hα.1 σ
  have hmass : 0 < σ.real univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hσ0) (measure_ne_top _ _)
  have ht1 : normTailMass (stableLevyMeasure α σ) 1 = σ.real univ := by
    rw [normTailMass_stableLevyMeasure hα.1 hσ one_pos]; simp
  have hne : stableLevyMeasure α σ ≠ 0 := by
    intro h0
    rw [h0] at ht1
    simp only [normTailMass, measureReal_zero, Pi.zero_apply] at ht1
    linarith
  set τ : Measure E := (σ.real univ)⁻¹.toNNReal • σ with hτ
  have hτp : IsProbabilityMeasure τ := ⟨by
    rw [hτ, smul_apply, ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top σ univ)]
    change ENNReal.ofReal _ * ENNReal.ofReal (σ.real univ) = 1
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hmass.ne', ENNReal.ofReal_one]⟩
  have hτσ : ∀ᵐ u ∂τ, ‖u‖ = 1 := Measure.ae_smul_measure hσ _
  have hsm : (σ.real univ)⁻¹.toNNReal • stableLevyMeasure α σ = stableLevyMeasure α τ := by
    rw [stableLevyMeasure, stableLevyMeasure, hτ, Measure.prod_smul_left,
      Measure.map_smul _ measurable_polar.aemeasurable]
  rw [inDomainOfAttraction_iff hα hne hhom hQ, ht1, hsm, isRegularlyVaryingLaw_iff_spectral hα.1 hτσ]
  refine and_congr_right fun _ => forall_congr' fun g => ?_
  rw [hτ, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (by positivity)]

/-! ### The real line -/

section Real

variable {R : Measure ℝ} [IsProbabilityMeasure R]

/-- The spectral measure on the line with weights `p` at `1` and `q` at `-1`. -/
noncomputable def realSpectralMeasure (p q : ℝ≥0) : Measure ℝ := p • Measure.dirac 1 + q • Measure.dirac (-1)

instance isFiniteMeasure_realSpectralMeasure (p q : ℝ≥0) : IsFiniteMeasure (realSpectralMeasure p q) := by
  unfold realSpectralMeasure; infer_instance

theorem ae_norm_realSpectralMeasure (p q : ℝ≥0) : ∀ᵐ u ∂(realSpectralMeasure p q), ‖u‖ = 1 := by
  rw [realSpectralMeasure, ae_add_measure_iff]
  exact ⟨Measure.ae_smul_measure (by simp) _, Measure.ae_smul_measure (by simp) _⟩

theorem integral_realSpectralMeasure (p q : ℝ≥0) (g : ℝ →ᵇ ℝ) :
    ∫ u, g u ∂(realSpectralMeasure p q) = p * g 1 + q * g (-1) := by
  rw [realSpectralMeasure, integral_add_measure ((integrable_dirac (by simp)).smul_measure_nnreal)
    ((integrable_dirac (by simp)).smul_measure_nnreal), integral_smul_nnreal_measure,
    integral_smul_nnreal_measure, integral_dirac, integral_dirac, NNReal.smul_def, NNReal.smul_def,
    smul_eq_mul, smul_eq_mul]

theorem realSpectralMeasure_real_univ (p q : ℝ≥0) : (realSpectralMeasure p q).real univ = p + q := by
  have h1 := integral_realSpectralMeasure p q (BoundedContinuousFunction.const ℝ 1)
  simpa using h1

theorem directionalTailIntegral_real {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) :
    directionalTailIntegral R x g = g 1 * R.real (Ioi x) + g (-1) * (normTailMass R x - R.real (Ioi x)) := by
  have hset : {y : ℝ | x < ‖y‖} = Ioi x ∪ Iio (-x) := by
    ext y
    change x < |y| ↔ x < y ∨ y < -x
    rw [lt_abs, lt_neg]
  have hdis : Disjoint (Ioi x) (Iio (-x)) := disjoint_left.2 fun y h1 h2 => by
    have h1 : x < y := h1
    have h2 : y < -x := h2
    linarith
  have h1 : EqOn (fun y : ℝ => g (‖y‖⁻¹ • y)) (fun _ => g 1) (Ioi x) := fun y hy => by
    have hy : 0 < y := hx.trans hy
    simp only
    rw [Real.norm_of_nonneg hy.le, smul_eq_mul, inv_mul_cancel₀ hy.ne']
  have h2 : EqOn (fun y : ℝ => g (‖y‖⁻¹ • y)) (fun _ => g (-1)) (Iio (-x)) := fun y hy => by
    have hy : y < -x := hy
    have hy0 : y < 0 := by linarith
    simp only
    rw [Real.norm_of_nonpos hy0.le, smul_eq_mul, inv_neg, neg_mul, inv_mul_cancel₀ hy0.ne]
  have i1 : IntegrableOn (fun y : ℝ => g (‖y‖⁻¹ • y)) (Ioi x) R :=
    (integrableOn_congr_fun h1 measurableSet_Ioi).2 (integrableOn_const (measure_ne_top _ _))
  have i2 : IntegrableOn (fun y : ℝ => g (‖y‖⁻¹ • y)) (Iio (-x)) R :=
    (integrableOn_congr_fun h2 measurableSet_Iio).2 (integrableOn_const (measure_ne_top _ _))
  have h3 : normTailMass R x = R.real (Ioi x) + R.real (Iio (-x)) := by
    rw [normTailMass, hset, measureReal_union hdis measurableSet_Iio]
  rw [h3, directionalTailIntegral, hset, setIntegral_union hdis measurableSet_Iio i1 i2,
    setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_congr_fun measurableSet_Iio h2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- **Domains of attraction on the line for `α ∈ (0, 2)`**: regular variation of `P(|X| > x)` with
index `-α` and tail balance. -/
theorem inDomainOfAttraction_real_iff (hα : α ∈ Ioo (0 : ℝ) 2) {p q : ℝ≥0} (hpq : 0 < p + q)
    {Q : Measure ℝ} {b : ℝ} (hQ : HasLevyTriplet Q b 0 (stableLevyMeasure α (realSpectralMeasure p q))) :
    InDomainOfAttraction R Q ↔ IsRegularlyVarying (normTailMass R) (-α) ∧
      Tendsto (fun x => R.real (Ioi x) / normTailMass R x) atTop (𝓝 (p / (p + q))) := by
  have hpq' : (0 : ℝ) < p + q := by exact_mod_cast hpq
  have hσ0 : realSpectralMeasure p q ≠ 0 := fun h => by
    have h1 := realSpectralMeasure_real_univ p q
    rw [h] at h1
    simp only [measureReal_zero, Pi.zero_apply] at h1
    linarith
  rw [inDomainOfAttraction_iff_spectral hα (ae_norm_realSpectralMeasure p q) hσ0 hQ]
  refine and_congr_right fun hrv => ?_
  simp only [realSpectralMeasure_real_univ, integral_realSpectralMeasure]
  have hform : ∀ g : ℝ →ᵇ ℝ, ∀ᶠ x in atTop, g 1 * (R.real (Ioi x) / normTailMass R x) +
      g (-1) * (1 - R.real (Ioi x) / normTailMass R x) = directionalTailIntegral R x g / normTailMass R x := by
    intro g
    filter_upwards [hrv.pos, eventually_gt_atTop 0] with x hV hx
    rw [directionalTailIntegral_real hx]
    field_simp
  constructor
  · intro h
    -- the function that is one at `1` and zero at `-1`
    let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : ℝ => max 0 (min 1 x)) (by fun_prop) 1 fun x => by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
    have g1 : g 1 = 1 := by change max (0 : ℝ) (min 1 1) = 1; norm_num
    have g2 : g (-1) = 0 := by change max (0 : ℝ) (min 1 (-1)) = 0; norm_num
    have h1 := (h g).congr' ((hform g).mono fun x hx => hx.symm)
    simp only [g1, g2, one_mul, zero_mul, add_zero, mul_one, mul_zero] at h1
    rwa [← div_eq_inv_mul] at h1
  · intro h g
    have h1 := (h.const_mul (g 1)).add ((h.const_sub 1).const_mul (g (-1)))
    refine Tendsto.congr' (hform g) ?_
    convert h1 using 2
    field_simp
    ring

end Real

end InfinitelyDivisible
