/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.StableCharFun

/-!
# Regular variation of tails

* `normTailMass κ r = κ {‖x‖ > r}` as a real number, and `TendstoAwayFromZero.tendsto_normTailMass`: convergence away
  from the origin implies convergence of tails at continuity points.
* `IsRegularlyVarying V ρ`: the function `V` is eventually positive and `V(λ x) / V(x) → λ^ρ` for `λ > 0`.
* `isRegularlyVarying_of_sequence`: if `n V(a_n r) → N r^(-α)` for every `r > 0`, then `V` is regularly varying
  with index `-α`.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {ι : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Tails and convergence away from the origin -/

/-- The mass outside the closed ball of radius `r`. -/
noncomputable def normTailMass (κ : Measure E) (r : ℝ) : ℝ := κ.real {x | r < ‖x‖}

/-- Measures with finite mass outside every ball around the origin. -/
def FiniteTails (κ : Measure E) : Prop := ∀ r : ℝ, 0 < r → κ {x | r < ‖x‖} ≠ ∞

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem LevyIntegrable.finiteTails {ν : Measure E} (h : LevyIntegrable ν) : FiniteTails ν :=
  fun _ hr => (h.measure_norm_gt_lt_top hr).ne

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem finiteTails_of_isFiniteMeasure (κ : Measure E) [IsFiniteMeasure κ] : FiniteTails κ :=
  fun _ _ => measure_ne_top _ _

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem measurableSet_norm_gt (r : ℝ) : MeasurableSet {x : E | r < ‖x‖} :=
  measurableSet_lt measurable_const measurable_norm

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem normTailMass_nonneg (κ : Measure E) (r : ℝ) : 0 ≤ normTailMass κ r := measureReal_nonneg

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem normTailMass_anti {κ : Measure E} (h : FiniteTails κ) {r r' : ℝ} (hr : 0 < r) (hrr : r ≤ r') :
    normTailMass κ r' ≤ normTailMass κ r :=
  measureReal_mono (fun _ hx => lt_of_le_of_lt hrr hx) (h r hr)

/-- A continuous function between the indicators of `{‖x‖ > r'}` and `{‖x‖ > r}`. -/
noncomputable def ramp (r r' : ℝ) (x : E) : ℝ := max 0 (min 1 ((‖x‖ - r) / (r' - r)))

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem continuous_ramp (r r' : ℝ) : Continuous (ramp r r' : E → ℝ) := by unfold ramp; fun_prop

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem ramp_nonneg (r r' : ℝ) (x : E) : 0 ≤ ramp r r' x := le_max_left _ _

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem ramp_le_one (r r' : ℝ) (x : E) : ramp r r' x ≤ 1 := max_le zero_le_one (min_le_left _ _)

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem ramp_eq_zero {r r' : ℝ} (hrr : r < r') {x : E} (hx : ‖x‖ ≤ r) : ramp r r' x = 0 := by
  have : (‖x‖ - r) / (r' - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  exact max_eq_left ((min_le_right _ _).trans this)

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem ramp_eq_one {r r' : ℝ} (hrr : r < r') {x : E} (hx : r' ≤ ‖x‖) : ramp r r' x = 1 := by
  have : 1 ≤ (‖x‖ - r) / (r' - r) := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [ramp, min_eq_left this, max_eq_right zero_le_one]

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem integrable_of_vanishing {κ : Measure E} (hκ : FiniteTails κ) {F : Type*}
    [NormedAddCommGroup F] {f : E → F} (hf : AEStronglyMeasurable f κ) {c r : ℝ} (hr : 0 < r)
    (hc : ∀ x, ‖f x‖ ≤ c) (h0 : ∀ x, ‖x‖ ≤ r → f x = 0) : Integrable f κ := by
  have h1 : IntegrableOn f {x | r < ‖x‖} κ := by
    have : IsFiniteMeasure (κ.restrict {x : E | r < ‖x‖}) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hκ r hr).lt_top⟩
    exact Integrable.of_bound hf.restrict c (Eventually.of_forall hc)
  exact (integrableOn_iff_integrable_of_support_subset fun x hx => by
    by_contra hcon; exact hx (h0 x (not_lt.1 hcon))).1 h1

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integrable_ramp {κ : Measure E} (hκ : FiniteTails κ) {r r' : ℝ} (hr : 0 < r)
    (hrr : r < r') : Integrable (ramp r r' : E → ℝ) κ :=
  integrable_of_vanishing hκ (continuous_ramp r r').aestronglyMeasurable hr
    (fun x => by rw [Real.norm_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ x)
    fun _ hx => ramp_eq_zero hrr hx

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integral_ramp_le {κ : Measure E} (hκ : FiniteTails κ) {r r' : ℝ} (hr : 0 < r)
    (hrr : r < r') : ∫ x, ramp r r' x ∂κ ≤ normTailMass κ r := by
  rw [normTailMass, ← integral_indicator_one (measurableSet_norm_gt r)]
  refine integral_mono (integrable_ramp hκ hr hrr)
    ((integrable_indicator_iff (measurableSet_norm_gt r)).2 (integrableOn_const (hκ r hr))) fun x => ?_
  by_cases hx : r < ‖x‖
  · rw [indicator_of_mem (by exact hx)]; exact ramp_le_one _ _ x
  · rw [indicator_of_notMem (by exact hx), ramp_eq_zero hrr (not_lt.1 hx)]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem le_integral_ramp {κ : Measure E} (hκ : FiniteTails κ) {r r' : ℝ} (hr : 0 < r)
    (hrr : r < r') : normTailMass κ r' ≤ ∫ x, ramp r r' x ∂κ := by
  rw [normTailMass, ← integral_indicator_one (measurableSet_norm_gt r')]
  refine integral_mono ((integrable_indicator_iff (measurableSet_norm_gt r')).2
    (integrableOn_const (hκ r' (hr.trans hrr)))) (integrable_ramp hκ hr hrr) fun x => ?_
  by_cases hx : r' < ‖x‖
  · rw [indicator_of_mem (by exact hx), ramp_eq_one hrr (le_of_lt hx)]; exact le_rfl
  · rw [indicator_of_notMem (by exact hx)]; exact ramp_nonneg _ _ x

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem TendstoAwayFromZero.tendsto_ramp {κ : ι → Measure E} {ν : Measure E} (h : TendstoAwayFromZero κ l ν)
    {r r' : ℝ} (hr : 0 < r) (hrr : r < r') :
    Tendsto (fun n => ∫ x, ramp r r' x ∂(κ n)) l (𝓝 (∫ x, ramp r r' x ∂ν)) :=
  h _ (continuous_ramp r r')
    ⟨1, fun x => by rw [abs_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ x⟩
    ⟨r, hr, fun _ hx => ramp_eq_zero hrr hx.le⟩

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- Tails converge at continuity points of the limit. -/
theorem TendstoAwayFromZero.tendsto_normTailMass {κ : ι → Measure E} {ν : Measure E} (h : TendstoAwayFromZero κ l ν)
    (hκ : ∀ n, FiniteTails (κ n)) (hν : FiniteTails ν) {r : ℝ} (hr : 0 < r)
    (hc : ContinuousAt (normTailMass ν) r) :
    Tendsto (fun n => normTailMass (κ n) r) l (𝓝 (normTailMass ν r)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  set η := min (δ / 2) (r / 2)
  have hη : 0 < η := by positivity
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηr : η < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have c1 := hδc (x := r - η) (by rw [Real.dist_eq]; simpa [abs_of_pos hη] using hηδ)
  have c2 := hδc (x := r + η) (by rw [Real.dist_eq]; simpa [abs_of_pos hη] using hηδ)
  have l1 := h.tendsto_ramp (show 0 < r - η by linarith) (show r - η < r by linarith)
  have l2 := h.tendsto_ramp hr (show r < r + η by linarith)
  filter_upwards [(Metric.tendsto_nhds.1 l1) (ε / 2) (by positivity),
    (Metric.tendsto_nhds.1 l2) (ε / 2) (by positivity)] with n h1 h2
  have a1 := le_integral_ramp (hκ n) (show 0 < r - η by linarith) (show r - η < r by linarith)
  have a2 := integral_ramp_le (hκ n) hr (show r < r + η by linarith)
  have a3 := integral_ramp_le hν (show 0 < r - η by linarith) (show r - η < r by linarith)
  have a4 := le_integral_ramp hν hr (show r < r + η by linarith)
  rw [Real.dist_eq, abs_lt] at *
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, h1.1, h1.2, h2.1, h2.2]

omit [FiniteDimensional ℝ E] in
theorem finiteTails_map_smul {κ : Measure E} (h : FiniteTails κ) {r : ℝ} (hr : 0 < r) :
    FiniteTails (κ.map (r • ·)) := by
  intro s hs
  rw [Measure.map_apply (measurable_smul_const r) (measurableSet_norm_gt s)]
  convert h (s / r) (by positivity) using 3
  ext x
  change s < ‖r • x‖ ↔ s / r < ‖x‖
  rw [norm_smul, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem normTailMass_map_smul (κ : Measure E) {r : ℝ} (hr : 0 < r) (s : ℝ) :
    normTailMass (κ.map (r • ·)) s = normTailMass κ (s / r) := by
  rw [normTailMass, normTailMass, map_measureReal_apply (measurable_smul_const r) (measurableSet_norm_gt s)]
  congr 1
  ext x
  change s < ‖r • x‖ ↔ s / r < ‖x‖
  rw [norm_smul, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr, mul_comm]

omit [FiniteDimensional ℝ E] in
theorem IsHomogeneous.normTailMass_eq {α : ℝ} {ν : Measure E} (h : IsHomogeneous α ν) {r : ℝ}
    (hr : 0 < r) : normTailMass ν r = r ^ (-α) * normTailMass ν 1 := by
  have h1 := normTailMass_map_smul ν (inv_pos.2 hr) 1
  rw [one_div, inv_inv, h _ (inv_pos.2 hr), Real.inv_rpow hr.le, ← Real.rpow_neg hr.le] at h1
  rw [← h1, normTailMass, normTailMass, measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  rfl

omit [FiniteDimensional ℝ E] in
theorem IsHomogeneous.continuousAt_normTailMass {α : ℝ} {ν : Measure E} (h : IsHomogeneous α ν) {r : ℝ}
    (hr : 0 < r) : ContinuousAt (normTailMass ν) r := by
  have h1 : (fun s => s ^ (-α) * normTailMass ν 1) =ᶠ[𝓝 r] normTailMass ν := by
    filter_upwards [Ioi_mem_nhds hr] with s hs using (h.normTailMass_eq hs).symm
  exact ((Real.continuousAt_rpow_const r (-α) (Or.inl hr.ne')).mul continuousAt_const).congr h1

omit [FiniteDimensional ℝ E] in
theorem IsHomogeneous.normTailMass_one_pos {α : ℝ} {ν : Measure E} (h : IsHomogeneous α ν)
    (hν : FiniteTails ν) (h0 : ν {0} = 0) (hne : ν ≠ 0) : 0 < normTailMass ν 1 := by
  refine lt_of_le_of_ne (normTailMass_nonneg _ _) fun h1 => hne ?_
  have h2 : ∀ n : ℕ, ν {x : E | 1 / ((n : ℝ) + 1) < ‖x‖} = 0 := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have h3 := h.normTailMass_eq hn
    rw [← h1, mul_zero, normTailMass, measureReal_eq_zero_iff (hν _ hn)] at h3
    exact h3
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun x _ => ?_) (measure_union_null h0 (measure_iUnion_null h2))
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr (mem_iUnion.2 (exists_nat_one_div_lt (norm_pos_iff.2 hx)))

/-- Convergence away from the origin is compatible with convergent scales. -/
theorem TendstoAwayFromZero.scale {κ : ι → Measure E} {ν : Measure E} (h : TendstoAwayFromZero κ l ν)
    (hκ : ∀ n, FiniteTails (κ n)) (hν : FiniteTails ν)
    (hinf : Tendsto (normTailMass ν) atTop (𝓝 0)) {u : ι → ℝ} {u₀ : ℝ} (hu₀ : 0 < u₀)
    (hu : Tendsto u l (𝓝 u₀)) :
    TendstoAwayFromZero (fun n => (κ n).map (u n • ·)) l (ν.map (u₀ • ·)) := by
  rintro f hf ⟨c, hc⟩ ⟨ε, hε, h0⟩
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  have hmap : ∀ (v : ℝ) (ρ : Measure E), ∫ x, f x ∂(ρ.map (v • ·)) = ∫ x, f (v • x) ∂ρ := fun v ρ =>
    integral_map (measurable_smul_const v).aemeasurable hf.aestronglyMeasurable
  simp only [hmap]
  have hvan : ∀ v : ℝ, 0 ≤ v → v ≤ 2 * u₀ → ∀ x : E, ‖x‖ ≤ ε / (4 * u₀) → f (v • x) = 0 := by
    intro v hv hv2 x hx
    refine h0 _ ?_
    rw [norm_smul, Real.norm_of_nonneg hv]
    calc v * ‖x‖ ≤ 2 * u₀ * (ε / (4 * u₀)) := by gcongr
      _ = ε / 2 := by field_simp; ring
      _ < ε := by linarith
  have hεu : 0 < ε / (4 * u₀) := by positivity
  have hmain := h (fun x => f (u₀ • x)) (by fun_prop) ⟨c, fun x => hc _⟩
    ⟨ε / (4 * u₀), hεu, fun x hx => hvan u₀ hu₀.le (by linarith) x hx.le⟩
  suffices hdiff : Tendsto (fun n => ∫ x, f (u n • x) ∂(κ n) - ∫ x, f (u₀ • x) ∂(κ n)) l (𝓝 0) by
    have := hdiff.add hmain
    simpa using this
  rw [Metric.tendsto_nhds]
  intro η hη
  -- tightness at infinity
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ normTailMass ν R < η / (8 * (c + 1)) :=
    ((eventually_ge_atTop 1).and (hinf.eventually (gt_mem_nhds (by positivity)))).exists
  have t1 := h.tendsto_ramp (show (0 : ℝ) < R by linarith) (show R < R + 1 by linarith)
  have t2 := h.tendsto_ramp (show 0 < ε / (4 * u₀) / 2 by positivity)
    (show ε / (4 * u₀) / 2 < ε / (4 * u₀) by linarith)
  set B := ∫ x, ramp (ε / (4 * u₀) / 2) (ε / (4 * u₀)) x ∂ν with hB
  have hB0 : 0 ≤ B := integral_nonneg fun x => ramp_nonneg _ _ x
  -- uniform continuity on a ball
  have huc := (isCompact_closedBall (0 : E) (2 * u₀ * (R + 1))).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1 huc (η / (4 * (B + 1))) (by positivity)
  filter_upwards [hu.eventually (Metric.ball_mem_nhds u₀ (show 0 < min u₀ (δ / (R + 1)) by positivity)),
    t1.eventually (gt_mem_nhds (lt_of_le_of_lt (integral_ramp_le hν (by linarith) (by linarith)) hR)),
    t2.eventually (gt_mem_nhds (show B < B + 1 by linarith))] with n hn h1 h2
  have hn' : |u n - u₀| < min u₀ (δ / (R + 1)) := hn
  have hn1 := lt_of_lt_of_le hn' (min_le_left _ _)
  have hn2 := lt_of_lt_of_le hn' (min_le_right _ _)
  have hun0 : 0 ≤ u n := by linarith [(abs_lt.1 hn1).1]
  have hun2 : u n ≤ 2 * u₀ := by linarith [(abs_lt.1 hn1).2]
  have i1 : Integrable (fun x => f (u n • x)) (κ n) :=
    integrable_of_vanishing (hκ n) (Continuous.aestronglyMeasurable (by fun_prop)) hεu
      (fun x => hc _) (hvan _ hun0 hun2)
  have i2 : Integrable (fun x => f (u₀ • x)) (κ n) :=
    integrable_of_vanishing (hκ n) (Continuous.aestronglyMeasurable (by fun_prop)) hεu
      (fun x => hc _) (hvan _ hu₀.le (by linarith))
  have j1 := integrable_ramp (hκ n) (show (0 : ℝ) < R by linarith) (show R < R + 1 by linarith)
  have j2 := integrable_ramp (hκ n) (show 0 < ε / (4 * u₀) / 2 by positivity)
    (show ε / (4 * u₀) / 2 < ε / (4 * u₀) by linarith)
  rw [dist_zero_right, ← integral_sub i1 i2]
  have hpt : ∀ x, ‖f (u n • x) - f (u₀ • x)‖ ≤
      η / (4 * (B + 1)) * ramp (ε / (4 * u₀) / 2) (ε / (4 * u₀)) x + 2 * c * ramp R (R + 1) x := by
    intro x
    have g1 : 0 ≤ η / (4 * (B + 1)) * ramp (ε / (4 * u₀) / 2) (ε / (4 * u₀)) x :=
      mul_nonneg (by positivity) (ramp_nonneg _ _ x)
    have g2 : 0 ≤ 2 * c * ramp R (R + 1) x := mul_nonneg (by positivity) (ramp_nonneg _ _ x)
    rcases le_total ‖x‖ (ε / (4 * u₀)) with hx | hx
    · rw [hvan _ hun0 hun2 x hx, hvan _ hu₀.le (by linarith) x hx, sub_self, norm_zero]
      linarith
    rcases le_total ‖x‖ (R + 1) with hx' | hx'
    · rw [ramp_eq_one (r := ε / (4 * u₀) / 2) (by linarith) hx, mul_one]
      have hball : ∀ v : ℝ, 0 ≤ v → v ≤ 2 * u₀ → v • x ∈ Metric.closedBall (0 : E) (2 * u₀ * (R + 1)) := by
        intro v hv hv2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hv]
        gcongr
      have := hδu _ (hball _ hun0 hun2) _ (hball _ hu₀.le (by linarith)) (by
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        calc |u n - u₀| * ‖x‖ ≤ |u n - u₀| * (R + 1) := by gcongr
          _ < δ / (R + 1) * (R + 1) := by gcongr
          _ = δ := by field_simp)
      rw [dist_eq_norm] at this
      linarith
    · rw [ramp_eq_one (r := R) (by linarith) hx', mul_one]
      have := (norm_sub_le (f (u n • x)) (f (u₀ • x))).trans (add_le_add (hc _) (hc _))
      linarith
  have hB' : 0 < B + 1 := by linarith
  calc _ ≤ ∫ x, (η / (4 * (B + 1)) * ramp (ε / (4 * u₀) / 2) (ε / (4 * u₀)) x +
        2 * c * ramp R (R + 1) x) ∂(κ n) :=
        norm_integral_le_of_norm_le ((j2.const_mul _).add (j1.const_mul _)) (Eventually.of_forall hpt)
    _ = η / (4 * (B + 1)) * ∫ x, ramp (ε / (4 * u₀) / 2) (ε / (4 * u₀)) x ∂(κ n) +
        2 * c * ∫ x, ramp R (R + 1) x ∂(κ n) := by
        rw [integral_add (j2.const_mul _) (j1.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ η / (4 * (B + 1)) * (B + 1) + 2 * c * (η / (8 * (c + 1))) := by gcongr
    _ ≤ η / 4 + η / 4 := by
        gcongr
        · apply le_of_eq; field_simp
        · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [mul_nonneg hc0 hη.le]
    _ < η := by linarith

/-! ### Regularly varying functions -/

/-- `V` is eventually positive and `V(λ x) / V(x) → λ^ρ` for every `λ > 0`. -/
structure IsRegularlyVarying (V : ℝ → ℝ) (ρ : ℝ) : Prop where
  pos : ∀ᶠ x in atTop, 0 < V x
  tendsto : ∀ u : ℝ, 0 < u → Tendsto (fun x => V (u * x) / V x) atTop (𝓝 (u ^ ρ))

/-- The integer `⌈1 / V(x)⌉`, for which `n V(x) → 1` when `V(x) → 0`. -/
theorem tendsto_ceil_inv_mul {V : ℝ → ℝ} (hpos : ∀ᶠ x in atTop, 0 < V x)
    (h0 : Tendsto V atTop (𝓝 0)) :
    Tendsto (fun x => ⌈(V x)⁻¹⌉₊) atTop atTop ∧
      Tendsto (fun x => (⌈(V x)⁻¹⌉₊ : ℝ) * V x) atTop (𝓝 1) := by
  constructor
  · refine tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.comp ?_)
    exact tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun x => 1 + V x) atTop (𝓝 1) by simpa using h0.const_add 1) ?_ ?_
    · filter_upwards [hpos] with x hx
      have := Nat.le_ceil (V x)⁻¹
      calc 1 = (V x)⁻¹ * V x := by field_simp
        _ ≤ _ := by gcongr
    · filter_upwards [hpos] with x hx
      have := (Nat.ceil_lt_add_one (inv_nonneg.2 hx.le)).le
      calc _ ≤ ((V x)⁻¹ + 1) * V x := by gcongr
        _ = 1 + V x := by field_simp

/-- The data extracted from a normalizing sequence. -/
theorem sequence_facts {V : ℝ → ℝ} (hanti : ∀ x y, 0 < x → x ≤ y → V y ≤ V x)
    (hnn : ∀ x, 0 ≤ V x) (h0 : Tendsto V atTop (𝓝 0)) {α N : ℝ} (hα : 0 < α) (hN : 0 < N)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ => n * V (a n * r)) atTop (𝓝 (r ^ (-α) * N))) :
    Tendsto a atTop atTop ∧ (∀ x, 0 < x → 0 < V x) ∧
      Tendsto (fun x => a ⌈(V x)⁻¹⌉₊ / x) atTop (𝓝 (N ^ (-1 / α))) := by
  have hVz : ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ => V (a n * r)) atTop (𝓝 0) := fun r hr => by
    have := (h r hr).mul tendsto_inv_atTop_nhds_zero_nat
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    field_simp
  have hposr : ∀ r : ℝ, 0 < r → ∀ᶠ n : ℕ in atTop, 0 < V (a n * r) := fun r hr => by
    have h1 : 0 < r ^ (-α) * N := by positivity
    filter_upwards [(h r hr).eventually (lt_mem_nhds h1)] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg n)
  have hatop : Tendsto a atTop atTop := by
    rw [tendsto_atTop]
    intro M
    by_contra hcon
    have hfr : ∃ᶠ n in atTop, a n ≤ max M 1 :=
      (not_eventually.1 hcon).mono fun n hn => (not_le.1 hn).le.trans (le_max_left _ _)
    have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
    have hzero : ∀ y, 0 < y → V y = 0 := fun y hy => by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (hnn y)
      obtain ⟨n, hn1, hn2⟩ := (hfr.and_eventually
        ((hVz (y / max M 1) (by positivity)).eventually (gt_mem_nhds hε))).exists
      have : a n * (y / max M 1) ≤ y := by
        rw [mul_div_assoc', div_le_iff₀ hM, mul_comm]; gcongr
      linarith [hanti _ _ (mul_pos (ha n) (show 0 < y / max M 1 by positivity)) this]
    obtain ⟨n, hn⟩ := (hposr 1 one_pos).exists
    rw [hzero _ (mul_pos (ha n) one_pos)] at hn
    exact lt_irrefl _ hn
  have hpos : ∀ x, 0 < x → 0 < V x := fun x hx => by
    obtain ⟨n, hn1, hn2⟩ := ((hposr 1 one_pos).and (hatop.eventually_ge_atTop x)).exists
    rw [mul_one] at hn1
    exact hn1.trans_le (hanti _ _ hx hn2)
  refine ⟨hatop, hpos, ?_⟩
  obtain ⟨hn, hn1⟩ := tendsto_ceil_inv_mul
    ((eventually_gt_atTop 0).mono fun x hx => hpos x hx) h0
  -- comparison of `a_n r` with `x`
  have hub : ∀ r : ℝ, 0 < r → 1 < r ^ (-α) * N → ∀ᶠ x in atTop, a ⌈(V x)⁻¹⌉₊ * r < x := by
    intro r hr hr1
    filter_upwards [((h r hr).comp hn).eventually_const_lt
      (show (1 + r ^ (-α) * N) / 2 < r ^ (-α) * N by linarith),
      hn1.eventually_lt_const (show 1 < (1 + r ^ (-α) * N) / 2 by linarith),
      eventually_gt_atTop 0] with x h1 h2 hx
    by_contra hcon
    have h3 := hanti _ _ hx (not_lt.1 hcon)
    simp only [Function.comp_apply] at h1
    have h4 : (⌈(V x)⁻¹⌉₊ : ℝ) * V (a ⌈(V x)⁻¹⌉₊ * r) ≤ ⌈(V x)⁻¹⌉₊ * V x := by gcongr
    linarith
  have hlb : ∀ r : ℝ, 0 < r → r ^ (-α) * N < 1 → ∀ᶠ x in atTop, x < a ⌈(V x)⁻¹⌉₊ * r := by
    intro r hr hr1
    filter_upwards [((h r hr).comp hn).eventually_lt_const
      (show r ^ (-α) * N < (1 + r ^ (-α) * N) / 2 by linarith),
      hn1.eventually_const_lt (show (1 + r ^ (-α) * N) / 2 < 1 by linarith),
      eventually_gt_atTop 0] with x h1 h2 hx
    by_contra hcon
    have h3 := hanti _ _ (mul_pos (ha _) hr) (not_lt.1 hcon)
    simp only [Function.comp_apply] at h1
    have h4 : (⌈(V x)⁻¹⌉₊ : ℝ) * V x ≤ ⌈(V x)⁻¹⌉₊ * V (a ⌈(V x)⁻¹⌉₊ * r) := by gcongr
    linarith
  set ρ := N ^ (-1 / α) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρN : ρ ^ α * N = 1 := by
    rw [hρ, ← Real.rpow_mul hN.le, div_mul_cancel₀ _ hα.ne', Real.rpow_neg_one,
      inv_mul_cancel₀ hN.ne']
  have hpw : ∀ v : ℝ, 0 < v → (v⁻¹) ^ (-α) * N = v ^ α * N := fun v hv => by
    rw [Real.inv_rpow hv.le, Real.rpow_neg hv.le, inv_inv]
  refine tendsto_order.2 ⟨fun v hv => ?_, fun v hv => ?_⟩
  · rcases le_or_gt v 0 with hv0 | hv0
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact lt_of_le_of_lt hv0 (div_pos (ha _) hx)
    · filter_upwards [hlb v⁻¹ (inv_pos.2 hv0) (by
        rw [hpw v hv0, ← hρN]
        exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hv0.le hv hα) hN),
        eventually_gt_atTop 0] with x h1 hx
      rw [lt_div_iff₀ hx]
      rwa [← div_eq_mul_inv, lt_div_iff₀ hv0, mul_comm] at h1
  · have hv0 : 0 < v := hρ0.trans hv
    filter_upwards [hub v⁻¹ (inv_pos.2 hv0) (by
      rw [hpw v hv0, ← hρN]
      exact mul_lt_mul_of_pos_right (Real.rpow_lt_rpow hρ0.le hv hα) hN),
      eventually_gt_atTop 0] with x h1 hx
    rw [div_lt_iff₀ hx]
    rwa [← div_eq_mul_inv, div_lt_iff₀ hv0, mul_comm] at h1

/-- **Regular variation from a normalizing sequence.** -/
theorem isRegularlyVarying_of_sequence {V : ℝ → ℝ} (hanti : ∀ x y, 0 < x → x ≤ y → V y ≤ V x)
    (hnn : ∀ x, 0 ≤ V x) (h0 : Tendsto V atTop (𝓝 0)) {α N : ℝ} (hα : 0 < α) (hN : 0 < N)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (h : ∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ => n * V (a n * r)) atTop (𝓝 (r ^ (-α) * N))) :
    IsRegularlyVarying V (-α) := by
  obtain ⟨-, hpos, hratio⟩ := sequence_facts hanti hnn h0 hα hN ha h
  have hev : ∀ᶠ x in atTop, 0 < V x := (eventually_gt_atTop 0).mono fun x hx => hpos x hx
  refine ⟨hev, fun u hu => ?_⟩
  obtain ⟨hn, hn1⟩ := tendsto_ceil_inv_mul hev h0
  set ρ := N ^ (-1 / α) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρN : ρ ^ α * N = 1 := by
    rw [hρ, ← Real.rpow_mul hN.le, div_mul_cancel₀ _ hα.ne', Real.rpow_neg_one,
      inv_mul_cancel₀ hN.ne']
  -- bounds for `n V(u x)`
  have hval : ∀ v : ℝ, 0 < v → (u / v) ^ (-α) * N = u ^ (-α) * (v ^ α * N) := fun v hv => by
    rw [Real.div_rpow hu.le hv.le, Real.rpow_neg hv.le, div_inv_eq_mul]; ring
  have hcont : Tendsto (fun v : ℝ => u ^ (-α) * (v ^ α * N)) (𝓝 ρ) (𝓝 (u ^ (-α))) := by
    have := ((Real.continuousAt_rpow_const ρ α (Or.inl hρ0.ne')).tendsto.mul_const N).const_mul
      (u ^ (-α))
    rwa [hρN, mul_one] at this
  have hmain : Tendsto (fun x => (⌈(V x)⁻¹⌉₊ : ℝ) * V (u * x)) atTop (𝓝 (u ^ (-α))) := by
    refine tendsto_order.2 ⟨fun w hw => ?_, fun w hw => ?_⟩
    · -- choose `v` slightly smaller than `ρ`
      obtain ⟨v, ⟨hv1, hv2⟩, hv3⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually
        (lt_mem_nhds hw)).and (Ioo_mem_nhdsLT hρ0)).exists |>.imp fun v h => (show (_ ∧ _) ∧ _ from
          ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
      filter_upwards [((h (u / v) (by positivity)).comp hn).eventually_const_lt
        (by rw [hval v hv2]; exact hv1), hratio.eventually_const_lt hv3, eventually_gt_atTop 0]
        with x h1 h2 hx
      refine lt_of_lt_of_le h1 ?_
      simp only [Function.comp_apply]
      gcongr
      refine hanti _ _ (by positivity) ?_
      rw [lt_div_iff₀ hx] at h2
      rw [mul_div_assoc', le_div_iff₀ hv2]
      nlinarith
    · obtain ⟨v, hv1, hv2⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds hw)).and (self_mem_nhdsWithin (s := Ioi ρ))).exists
      have hv2 : ρ < v := hv2
      have hv0 : 0 < v := hρ0.trans hv2
      filter_upwards [((h (u / v) (by positivity)).comp hn).eventually_lt_const
        (by rw [hval v hv0]; exact hv1), hratio.eventually_lt_const hv2, eventually_gt_atTop 0]
        with x h1 h2 hx
      refine lt_of_le_of_lt ?_ h1
      simp only [Function.comp_apply]
      gcongr
      refine hanti _ _ (mul_pos (ha _) (by positivity)) ?_
      rw [div_lt_iff₀ hx] at h2
      rw [mul_div_assoc', div_le_iff₀ hv0]
      nlinarith
  have := hmain.div hn1 one_ne_zero
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [hev, hn.eventually_gt_atTop 0] with x hx hnx
  have : (0 : ℝ) < ⌈(V x)⁻¹⌉₊ := Nat.cast_pos.2 hnx
  simp only [Pi.div_apply]
  field_simp

end InfinitelyDivisible
