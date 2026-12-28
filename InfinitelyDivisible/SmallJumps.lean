/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Karamata

/-!
# Arrays without a Gaussian component

`arrayLimitConditions_of_small_jumps`: for a null array, the conditions of the general limit theorem with
covariance zero follow from convergence of the sum of the laws away from the origin and asymptotic
negligibility of small jumps,
`lim_{δ → 0} limsup_n ∑ j, E min(‖X n j‖, δ)² = 0`.
The centering is the sum of the truncated means.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {ι J : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Asymptotic negligibility of small jumps. -/
def HasNegligibleSmallJumps (μ : ι → J → Measure E) (s : ι → Finset J) (l : Filter ι) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in l, ∑ j ∈ s n, clippedMoment (μ n j) 2 δ ≤ ε

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem clippedMoment_mono {P : Measure E} [IsProbabilityMeasure P] (p : ℕ) {δ δ' : ℝ} (hδ : 0 ≤ δ)
    (h : δ ≤ δ') : clippedMoment P p δ ≤ clippedMoment P p δ' :=
  integral_mono (integrable_min_pow P p hδ) (integrable_min_pow P p (hδ.trans h)) fun x =>
    pow_le_pow_left₀ (le_min (norm_nonneg x) hδ) (min_le_min_left _ h) p

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem LevyIntegrable.integrable_min_sq {ν : Measure E} (hν : LevyIntegrable ν) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) : Integrable (fun x : E => min ‖x‖ δ ^ 2) ν :=
  hν.of_norm_le (by fun_prop) (c := 1) fun x => by
    have h0 : 0 ≤ min ‖x‖ δ := le_min (norm_nonneg x) hδ
    rw [Real.norm_of_nonneg (by positivity), one_mul]
    refine le_min ?_ (pow_le_pow_left₀ h0 (min_le_left _ _) 2)
    exact pow_le_one₀ h0 ((min_le_right _ _).trans hδ1)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Small jumps of a Lévy measure are negligible. -/
theorem LevyIntegrable.exists_clippedMoment_le {ν : Measure E} (hν : LevyIntegrable ν) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ₀ > 0, δ₀ ≤ 1 ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → clippedMoment ν 2 δ ≤ ε := by
  have h1 : Tendsto (fun n : ℕ => clippedMoment ν 2 (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h0 : ∀ n : ℕ, (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := fun n => by positivity
    have h01 : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have := tendsto_integral_of_dominated_convergence (μ := ν)
      (F := fun (n : ℕ) (x : E) => min ‖x‖ (1 / ((n : ℝ) + 1)) ^ 2) (f := fun _ => 0) levyWeight
      (fun n => (hν.integrable_min_sq (h0 n) (h01 n)).aestronglyMeasurable) hν (fun n =>
        Eventually.of_forall fun x => by
          have h2 : 0 ≤ min ‖x‖ (1 / ((n : ℝ) + 1)) := le_min (norm_nonneg x) (h0 n)
          rw [Real.norm_of_nonneg (by positivity)]
          refine le_min ?_ (pow_le_pow_left₀ h2 (min_le_left _ _) 2)
          exact pow_le_one₀ h2 ((min_le_right _ _).trans (h01 n)))
      (Eventually.of_forall fun x => by
        have h2 : Tendsto (fun n : ℕ => min ‖x‖ (1 / ((n : ℝ) + 1))) atTop (𝓝 (min ‖x‖ 0)) :=
          tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat
        rw [min_eq_right (norm_nonneg x)] at h2
        simpa using h2.pow 2)
    simpa [clippedMoment] using this
  obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds hε)).exists
  have hδ1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨1 / ((n : ℝ) + 1), by positivity, hδ1, fun δ hδ hle => le_trans ?_ hn⟩
  exact integral_mono (hν.integrable_min_sq hδ.le (hle.trans hδ1))
    (hν.integrable_min_sq (by positivity) hδ1) fun x =>
      pow_le_pow_left₀ (le_min (norm_nonneg x) hδ.le) (min_le_min_left _ hle) 2

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem norm_radialClip_le_min_add (δ : ℝ) (x : E) :
    ‖radialClip x‖ ≤ min ‖x‖ δ + indicator {x : E | δ < ‖x‖} (fun _ => (1 : ℝ)) x - min 0 δ := by
  by_cases hx : δ < ‖x‖
  · rw [indicator_of_mem (by exact hx), min_eq_right hx.le]
    linarith [norm_radialClip_le_one x, min_le_right 0 δ]
  · rw [indicator_of_notMem (by exact hx), min_eq_left (not_lt.1 hx)]
    linarith [norm_radialClip_le x, min_le_left 0 δ]

omit [FiniteDimensional ℝ E] in
/-- The square of the truncated mean in terms of small and large jumps. -/
theorem norm_clippedMean_sq_le_jumps {P : Measure E} [IsProbabilityMeasure P] {δ : ℝ} (hδ : 0 < δ) :
    ‖clippedMean P‖ ^ 2 ≤ 2 * clippedMoment P 2 δ + 2 * normTailMass P δ ^ 2 := by
  have hi := integrable_min_pow P 1 hδ.le
  simp only [pow_one] at hi
  have hi2 : Integrable (indicator {x : E | δ < ‖x‖} (fun _ => (1 : ℝ))) P :=
    (integrable_const _).indicator (measurableSet_norm_gt δ)
  have h1 : ‖clippedMean P‖ ≤ ∫ x, min ‖x‖ δ ∂P + normTailMass P δ := by
    have h2 : normTailMass P δ = ∫ x, indicator {x : E | δ < ‖x‖} (fun _ => (1 : ℝ)) x ∂P := by
      rw [integral_indicator_const _ (measurableSet_norm_gt δ), smul_eq_mul, mul_one]; rfl
    rw [h2, ← integral_add hi hi2]
    refine norm_integral_le_of_norm_le (hi.add hi2) (Eventually.of_forall fun x => ?_)
    have := norm_radialClip_le_min_add δ x
    rw [min_eq_left hδ.le, sub_zero] at this
    exact this
  have h3 : (∫ x, min ‖x‖ δ ∂P) ^ 2 ≤ clippedMoment P 2 δ := by
    have hL : MemLp (fun x : E => min ‖x‖ δ) 2 P :=
      (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 (integrable_min_pow P 2 hδ.le)
    have := variance_nonneg (fun x : E => min ‖x‖ δ) P
    rw [variance_eq_sub hL] at this
    have e : clippedMoment P 2 δ = P[(fun x : E => min ‖x‖ δ) ^ 2] := rfl
    rw [e]; linarith
  have h4 : 0 ≤ ∫ x, min ‖x‖ δ ∂P := integral_nonneg fun x => le_min (norm_nonneg x) hδ.le
  have h5 := normTailMass_nonneg P δ
  calc ‖clippedMean P‖ ^ 2 ≤ (∫ x, min ‖x‖ δ ∂P + normTailMass P δ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 * (∫ x, min ‖x‖ δ ∂P) ^ 2 + 2 * normTailMass P δ ^ 2 := by
        nlinarith [sq_nonneg (∫ x, min ‖x‖ δ ∂P - normTailMass P δ)]
    _ ≤ _ := by linarith

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem normTailMass_rowSum (ρ : J → Measure E) [∀ j, IsProbabilityMeasure (ρ j)] (s : Finset J)
    (δ : ℝ) : normTailMass (∑ j ∈ s, ρ j) δ = ∑ j ∈ s, normTailMass (ρ j) δ := by
  simp only [normTailMass, measureReal_def, FunLike.coe_sum, Finset.sum_apply]
  exact ENNReal.toReal_sum fun j _ => measure_ne_top _ _

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem clippedMoment_rowSum (ρ : J → Measure E) [∀ j, IsProbabilityMeasure (ρ j)] (s : Finset J)
    (p : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    clippedMoment (∑ j ∈ s, ρ j) p δ = ∑ j ∈ s, clippedMoment (ρ j) p δ :=
  integral_rowSum ρ s (by fun_prop) (c := δ ^ p) fun x => by
    have h0 : 0 ≤ min ‖x‖ δ := le_min (norm_nonneg x) hδ
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ h0 (min_le_right _ _) p

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem TendstoAwayFromZero.eventually_normTailMass_le {κ : ι → Measure E} {ν : Measure E}
    (h : TendstoAwayFromZero κ l ν) (hκ : ∀ n, FiniteTails (κ n)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ n in l, normTailMass (κ n) δ ≤ B := by
  have h1 := h.tendsto_ramp (show 0 < δ / 2 by positivity) (show δ / 2 < δ by linarith)
  have h0 : 0 ≤ ∫ x, ramp (δ / 2) δ x ∂ν := integral_nonneg fun x => ramp_nonneg _ _ x
  refine ⟨∫ x, ramp (δ / 2) δ x ∂ν + 1, by linarith, ?_⟩
  filter_upwards [h1.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  exact (le_integral_ramp (hκ n) (by positivity) (by linarith)).trans hn.le

/-- **Limit theorem without a Gaussian component.** -/
theorem arrayLimitConditions_of_small_jumps {μ : ι → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)]
    {s : ι → Finset J} (hnull : IsNullArray μ s l) {ν : Measure E} (hν : LevyIntegrable ν)
    (haway : TendstoAwayFromZero (fun n => ∑ j ∈ s n, μ n j) l ν) (hsmall : HasNegligibleSmallJumps μ s l) :
    ArrayLimitConditions μ s (fun n => ∑ j ∈ s n, clippedMean (μ n j)) l 0 0 ν where
  drift := by simpa using tendsto_const_nhds
  away := haway
  cov t := by
    have hfin : ∀ n, FiniteTails (∑ j ∈ s n, μ n j) := fun n => finiteTails_of_isFiniteMeasure _
    have hcont : Continuous fun x : E => ⟪radialClip x, t⟫ ^ 2 := by fun_prop
    have hbd : ∀ x : E, |⟪radialClip x, t⟫| ≤ ‖radialClip x‖ * ‖t‖ := fun x => by
      simpa using norm_inner_le_norm (𝕜 := ℝ) (radialClip x) t
    have hbd1 : ∀ x : E, ‖⟪radialClip x, t⟫ ^ 2‖ ≤ ‖t‖ ^ 2 := fun x => by
      rw [norm_pow, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((hbd x).trans ?_) 2
      exact mul_le_of_le_one_left (norm_nonneg t) (norm_radialClip_le_one x)
    -- uncentered second moments
    have h1 : Tendsto (fun n => ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂(∑ j ∈ s n, μ n j)) l
        (𝓝 (∫ x, ⟪radialClip x, t⟫ ^ 2 ∂ν)) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      set ε := η / (4 * (‖t‖ ^ 2 + 1)) with hε
      have hε0 : 0 < ε := by positivity
      obtain ⟨δ₁, hδ₁, hs⟩ := hsmall ε hε0
      obtain ⟨δ₂, hδ₂, hδ₂1, hs'⟩ := hν.exists_clippedMoment_le hε0
      set δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hδ1 : δ ≤ 1 := (min_le_right _ _).trans hδ₂1
      let g : E → ℝ := fun x => ⟪radialClip x, t⟫ ^ 2 * ramp (δ / 2) δ x
      have hgc : Continuous g := hcont.mul (continuous_ramp _ _)
      have hgb : ∀ x, |g x| ≤ ‖t‖ ^ 2 := fun x => by
        rw [abs_mul, abs_of_nonneg (ramp_nonneg _ _ x)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ramp_le_one _ _ x)).trans (hbd1 x)
      have hg0 : ∀ x, ‖x‖ ≤ δ / 2 → g x = 0 := fun x hx => by
        simp only [g]; rw [ramp_eq_zero (by linarith) hx, mul_zero]
      have hg := haway g hgc ⟨_, hgb⟩ ⟨δ / 2, by positivity, fun x hx => hg0 x hx.le⟩
      have hdiff : ∀ x, ‖⟪radialClip x, t⟫ ^ 2 - g x‖ ≤ ‖t‖ ^ 2 * min ‖x‖ δ ^ 2 := by
        intro x
        rcases le_total δ ‖x‖ with hx | hx
        · simp only [g]
          rw [ramp_eq_one (by linarith) hx, mul_one, sub_self, norm_zero]
          have := le_min (norm_nonneg x) hδ.le
          positivity
        · have e : ⟪radialClip x, t⟫ ^ 2 - g x = ⟪radialClip x, t⟫ ^ 2 * (1 - ramp (δ / 2) δ x) := by
            simp only [g]; ring
          have hr1 := ramp_le_one (δ / 2) δ x
          have hr0 := ramp_nonneg (δ / 2) δ x
          rw [e, norm_mul, Real.norm_of_nonneg (sub_nonneg.2 hr1), norm_pow, Real.norm_eq_abs,
            min_eq_left hx]
          calc _ ≤ |⟪radialClip x, t⟫| ^ 2 * 1 := by gcongr; linarith
            _ ≤ (‖x‖ * ‖t‖) ^ 2 := by
              rw [mul_one]
              refine pow_le_pow_left₀ (abs_nonneg _) ((hbd x).trans ?_) 2
              gcongr; exact norm_radialClip_le x
            _ = _ := by ring
      have hd1 : ∀ κ : Measure E, Integrable (fun x : E => ⟪radialClip x, t⟫ ^ 2) κ → Integrable g κ →
          Integrable (fun x : E => min ‖x‖ δ ^ 2) κ → clippedMoment κ 2 δ ≤ ε →
          |∫ x, ⟪radialClip x, t⟫ ^ 2 ∂κ - ∫ x, g x ∂κ| ≤ η / 4 := by
        intro κ i1 i2 i3 hle
        rw [← integral_sub i1 i2]
        calc _ ≤ ∫ x, ‖t‖ ^ 2 * min ‖x‖ δ ^ 2 ∂κ :=
              norm_integral_le_of_norm_le (i3.const_mul _) (Eventually.of_forall hdiff)
          _ = ‖t‖ ^ 2 * clippedMoment κ 2 δ := integral_const_mul _ _
          _ ≤ ‖t‖ ^ 2 * ε := by gcongr
          _ ≤ η / 4 := by
              rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [sq_nonneg ‖t‖]
      have hbig := hd1 ν (hν.of_norm_le hcont (c := ‖t‖ ^ 2) fun x => by
          rw [norm_pow, Real.norm_eq_abs, ← norm_radialClip_sq]
          calc _ ≤ (‖radialClip x‖ * ‖t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hbd x) 2
            _ = _ := by ring)
        (integrable_of_vanishing hν.finiteTails hgc.aestronglyMeasurable (by positivity) hgb hg0)
        (hν.integrable_min_sq hδ.le hδ1) (hs' δ hδ (min_le_right _ _))
      filter_upwards [hs, Metric.tendsto_nhds.1 hg (η / 4) (by positivity)] with n hn1 hn2
      have hsm : clippedMoment (∑ j ∈ s n, μ n j) 2 δ ≤ ε := by
        rw [clippedMoment_rowSum _ _ _ hδ.le]
        exact (Finset.sum_le_sum fun j _ => clippedMoment_mono 2 hδ.le (min_le_left _ _)).trans hn1
      have i3 : Integrable (fun x : E => min ‖x‖ δ ^ 2) (∑ j ∈ s n, μ n j) :=
        integrable_finsetSum_measure.2 fun j _ => integrable_min_pow _ 2 hδ.le
      have hsmn := hd1 (∑ j ∈ s n, μ n j)
        (Integrable.of_bound hcont.aestronglyMeasurable _ (Eventually.of_forall hbd1))
        (Integrable.of_bound hgc.aestronglyMeasurable _ (Eventually.of_forall hgb)) i3 hsm
      rw [Real.dist_eq] at hn2 ⊢
      rw [abs_le] at hbig hsmn
      rw [abs_lt] at hn2 ⊢
      constructor <;> linarith [hbig.1, hbig.2, hsmn.1, hsmn.2, hn2.1, hn2.2]
    -- squares of the truncated means
    have h2 : Tendsto (fun n => ∑ j ∈ s n, ⟪clippedMean (μ n j), t⟫ ^ 2) l (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      set ε := η / (8 * (‖t‖ ^ 2 + 1)) with hε
      have hε0 : 0 < ε := by positivity
      obtain ⟨δ, hδ, hs⟩ := hsmall ε hε0
      obtain ⟨B, hB0, hB⟩ := haway.eventually_normTailMass_le hfin hδ
      filter_upwards [hs, hB, hnull (min δ (ε / (B + 1))) (by positivity)] with n hn1 hn2 hn3
      have hsum : ∑ j ∈ s n, normTailMass (μ n j) δ ^ 2 ≤ ε := by
        calc _ ≤ ∑ j ∈ s n, ε / (B + 1) * normTailMass (μ n j) δ := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [pow_two]
              refine mul_le_mul_of_nonneg_right ?_ (normTailMass_nonneg _ _)
              refine le_trans (measureReal_mono fun x hx => ?_) ((hn3 j hj).trans (min_le_right _ _))
              have hx : δ < ‖x‖ := hx
              exact (min_le_left _ _).trans hx.le
          _ = ε / (B + 1) * normTailMass (∑ j ∈ s n, μ n j) δ := by
              rw [← Finset.mul_sum, normTailMass_rowSum]
          _ ≤ ε / (B + 1) * B := by gcongr
          _ ≤ ε := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      have h0 : 0 ≤ ∑ j ∈ s n, ⟪clippedMean (μ n j), t⟫ ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
      calc _ ≤ ∑ j ∈ s n, ‖t‖ ^ 2 * (2 * clippedMoment (μ n j) 2 δ + 2 * normTailMass (μ n j) δ ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h3 : |⟪clippedMean (μ n j), t⟫| ≤ ‖clippedMean (μ n j)‖ * ‖t‖ := by
              simpa using norm_inner_le_norm (𝕜 := ℝ) (clippedMean (μ n j)) t
            calc _ = |⟪clippedMean (μ n j), t⟫| ^ 2 := (sq_abs _).symm
              _ ≤ (‖clippedMean (μ n j)‖ * ‖t‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
              _ = ‖t‖ ^ 2 * ‖clippedMean (μ n j)‖ ^ 2 := by ring
              _ ≤ _ := by gcongr; exact norm_clippedMean_sq_le_jumps hδ
        _ = ‖t‖ ^ 2 * (2 * ∑ j ∈ s n, clippedMoment (μ n j) 2 δ +
              2 * ∑ j ∈ s n, normTailMass (μ n j) δ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ ‖t‖ ^ 2 * (2 * ε + 2 * ε) := by gcongr
        _ = ‖t‖ ^ 2 * η / (2 * (‖t‖ ^ 2 + 1)) := by rw [hε]; field_simp; ring
        _ < η := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖t‖]
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    have e0 : modifiedCovariance (0 : E →L[ℝ] E →L[ℝ] ℝ) ν t t = ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂ν := by
      simp [modifiedCovariance, pow_two]
    rw [e0]
    refine h3.congr fun n => ?_
    rw [integral_rowSum _ _ hcont hbd1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hL : MemLp (fun x : E => ⟪radialClip x, t⟫) 2 (μ n j) :=
      (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by fun_prop))).2
        (integrable_of_continuous_bounded _ hcont hbd1)
    rw [variance_eq_sub hL]
    have e1 : ∫ x, ⟪radialClip x, t⟫ ∂(μ n j) = ⟪clippedMean (μ n j), t⟫ := by
      rw [clippedMean, real_inner_comm, ← integral_inner (integrable_radialClip _)]
      simp only [real_inner_comm]
    rw [e1]; rfl

end InfinitelyDivisible
