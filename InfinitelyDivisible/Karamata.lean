/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.RegularVariation

/-!
# Moment bounds from regularly varying tails

Let `V(y) = P(‖X‖ > y)` be regularly varying with index `-α`.

* `exists_bound_truncated_moment`: `E min(‖X‖, y)^p ≤ K y^p V(y)` for large `y` if `p > α`.
* `exists_bound_tail_moment`: `E ‖X‖ 1{‖X‖ > y} ≤ K y V(y)` for large `y` if `α > 1`; in particular
  `X` is integrable.

These are the parts of Karamata's theorem that control small and large jumps in limit theorems.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The truncated moment `E min(‖X‖, y)^p`. -/
noncomputable def clippedMoment (P : Measure E) (p : ℕ) (y : ℝ) : ℝ := ∫ x, min ‖x‖ y ^ p ∂P

variable {P : Measure E} [IsProbabilityMeasure P]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem tendsto_normTailMass_atTop (P : Measure E) [IsFiniteMeasure P] :
    Tendsto (normTailMass P) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ => P {x | r < ‖x‖}) atTop (𝓝 (P (⋂ r : ℝ, {x : E | r < ‖x‖}))) :=
    tendsto_measure_iInter_atTop (fun r => (measurableSet_norm_gt r).nullMeasurableSet)
      (fun r s hrs x hx => lt_of_le_of_lt hrs hx) ⟨0, measure_ne_top _ _⟩
  have h2 : (⋂ r : ℝ, {x : E | r < ‖x‖}) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    exact lt_irrefl ‖x‖ (mem_iInter.1 hx ‖x‖)
  rw [h2, measure_empty] at h1
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem integrable_min_pow (P : Measure E) [IsProbabilityMeasure P] (p : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun x : E => min ‖x‖ y ^ p) P :=
  integrable_of_continuous_bounded P (c := y ^ p) (by fun_prop) fun x => by
    have : 0 ≤ min ‖x‖ y := le_min (norm_nonneg x) hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ this (min_le_right _ _) p

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem clippedMoment_nonneg (P : Measure E) (p : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ clippedMoment P p y :=
  integral_nonneg fun x => pow_nonneg (le_min (norm_nonneg x) hy) p

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem clippedMoment_le (p : ℕ) {y : ℝ} (hy : 0 ≤ y) : clippedMoment P p y ≤ y ^ p := by
  calc _ ≤ ∫ _, y ^ p ∂P := integral_mono (integrable_min_pow P p hy) (integrable_const _) fun x =>
        pow_le_pow_left₀ (le_min (norm_nonneg x) hy) (min_le_right _ _) p
    _ = y ^ p := by simp

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem clippedMoment_le_half (p : ℕ) {y : ℝ} (hy : 0 < y) :
    clippedMoment P p y ≤ clippedMoment P p (y / 2) + y ^ p * normTailMass P (y / 2) := by
  have hi : Integrable (indicator {x : E | y / 2 < ‖x‖} fun _ => y ^ p) P :=
    (integrable_const _).indicator (measurableSet_norm_gt _)
  have h1 : ∫ x, indicator {x : E | y / 2 < ‖x‖} (fun _ => y ^ p) x ∂P =
      y ^ p * normTailMass P (y / 2) := by
    rw [integral_indicator_const _ (measurableSet_norm_gt _), smul_eq_mul, mul_comm]; rfl
  rw [← h1, clippedMoment, clippedMoment, ← integral_add (integrable_min_pow P p (by positivity)) hi]
  refine integral_mono (integrable_min_pow P p hy.le)
    ((integrable_min_pow P p (by positivity)).add hi) fun x => ?_
  have h0 : 0 ≤ min ‖x‖ (y / 2) := le_min (norm_nonneg x) (by positivity)
  by_cases hx : y / 2 < ‖x‖
  · rw [indicator_of_mem (by exact hx)]
    have := pow_le_pow_left₀ (le_min (norm_nonneg x) hy.le) (min_le_right ‖x‖ y) p
    have := pow_nonneg h0 p
    linarith
  · rw [indicator_of_notMem (by exact hx), add_zero, min_eq_left ((not_lt.1 hx).trans (by linarith)),
      min_eq_left (not_lt.1 hx)]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- **Truncated moments of order larger than the index.** -/
theorem exists_bound_truncated_moment {α : ℝ} (h : IsRegularlyVarying (normTailMass P) (-α)) {p : ℕ}
    (hαp : α < p) : ∃ K x₀ : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ ∀ y, x₀ ≤ y →
      clippedMoment P p y ≤ K * (y ^ p * normTailMass P y) := by
  have h2 : (2 : ℝ) ^ α < 2 ^ p := by
    rw [← Real.rpow_natCast]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hαp
  obtain ⟨D, hD1, hD2⟩ := exists_between h2
  have hD0 : 0 < D := (Real.rpow_pos_of_pos two_pos α).trans hD1
  have hlim := h.tendsto (1 / 2) (by norm_num)
  have he : ((1 : ℝ) / 2) ^ (-α) = 2 ^ α := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  rw [he] at hlim
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((h.pos.and (hlim.eventually_lt_const hD1)).and
    (eventually_gt_atTop 0))
  have hx0 : 0 < x₀ := (hx₀ x₀ le_rfl).2
  have hV : ∀ y, x₀ ≤ y → 0 < normTailMass P y := fun y hy => (hx₀ y hy).1.1
  have hhalf : ∀ y, x₀ ≤ y → normTailMass P (y / 2) ≤ D * normTailMass P y := fun y hy => by
    have h3 := (hx₀ y hy).1.2
    rw [div_lt_iff₀ (hV y hy), one_div, ← div_eq_inv_mul] at h3
    exact h3.le
  have hθ : 0 < 1 - D / 2 ^ p := by rw [sub_pos, div_lt_one (by positivity)]; exact hD2
  set K := max (1 / normTailMass P (2 * x₀)) (D / (1 - D / 2 ^ p)) with hK
  have hK0 : 0 ≤ K := le_max_of_le_right (by positivity)
  have hKD : D * (K / 2 ^ p + 1) ≤ K := by
    have := (div_le_iff₀ hθ).1 (le_max_right (1 / normTailMass P (2 * x₀)) (D / (1 - D / 2 ^ p)))
    rw [← hK] at this
    have e : D * (K / 2 ^ p + 1) = K * (D / 2 ^ p) + D := by ring
    rw [e]; linarith
  refine ⟨K, x₀, hx0, hK0, ?_⟩
  have key : ∀ n : ℕ, ∀ y, x₀ ≤ y → y ≤ 2 ^ (n + 1) * x₀ →
      clippedMoment P p y ≤ K * (y ^ p * normTailMass P y) := by
    intro n
    induction n with
    | zero =>
      intro y hy hy2
      have hy0 : 0 < y := hx0.trans_le hy
      rw [zero_add, pow_one] at hy2
      have h2x : 0 < normTailMass P (2 * x₀) := hV _ (by linarith)
      have h3 : 1 ≤ K * normTailMass P y := by
        calc 1 = 1 / normTailMass P (2 * x₀) * normTailMass P (2 * x₀) := by field_simp
          _ ≤ K * normTailMass P y := by
            gcongr
            · exact le_max_left _ _
            · exact normTailMass_anti (finiteTails_of_isFiniteMeasure P) hy0 hy2
      calc clippedMoment P p y ≤ y ^ p * 1 := by rw [mul_one]; exact clippedMoment_le p hy0.le
        _ ≤ y ^ p * (K * normTailMass P y) := by gcongr
        _ = _ := by ring
    | succ n ih =>
      intro y hy hy2
      rcases le_total y (2 * x₀) with hle | hle
      · refine ih y hy (hle.trans ?_)
        have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
        rw [pow_succ]; nlinarith
      · have hy0 : 0 < y := hx0.trans_le hy
        have h3 := ih (y / 2) (by linarith) (by rw [pow_succ] at hy2; linarith)
        have hV2 := hhalf y hy
        have hVn := normTailMass_nonneg P y
        calc clippedMoment P p y ≤ clippedMoment P p (y / 2) + y ^ p * normTailMass P (y / 2) :=
              clippedMoment_le_half p hy0
          _ ≤ K * ((y / 2) ^ p * normTailMass P (y / 2)) + y ^ p * normTailMass P (y / 2) := by gcongr
          _ = y ^ p * (K / 2 ^ p + 1) * normTailMass P (y / 2) := by rw [div_pow]; ring
          _ ≤ y ^ p * (K / 2 ^ p + 1) * (D * normTailMass P y) := by gcongr
          _ = D * (K / 2 ^ p + 1) * (y ^ p * normTailMass P y) := by ring
          _ ≤ K * (y ^ p * normTailMass P y) := by gcongr
  intro y hy
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (y / x₀) one_lt_two
  refine key n y hy ?_
  rw [div_lt_iff₀ hx0] at hn
  have : (0 : ℝ) < 2 ^ n * x₀ := by positivity
  rw [pow_succ]; linarith

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- **First moment beyond a large level.** -/
theorem exists_bound_tail_moment {α : ℝ} (h : IsRegularlyVarying (normTailMass P) (-α)) (hα : 1 < α) :
    ∃ K x₀ : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ ∀ y, x₀ ≤ y →
      IntegrableOn (fun x : E => ‖x‖) {x | y < ‖x‖} P ∧
        ∫ x in {x | y < ‖x‖}, ‖x‖ ∂P ≤ K * (y * normTailMass P y) := by
  have h2 : (2 : ℝ) ^ (-α) < 1 / 2 := by
    calc (2 : ℝ) ^ (-α) < 2 ^ (-1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one, one_div]
  obtain ⟨D, hD1, hD2⟩ := exists_between h2
  have hD0 : 0 < D := (Real.rpow_pos_of_pos two_pos _).trans hD1
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 ((h.pos.and
    ((h.tendsto 2 two_pos).eventually_lt_const hD1)).and (eventually_gt_atTop 0))
  have hx0 : 0 < x₀ := (hx₀ x₀ le_rfl).2
  have hdouble : ∀ y, x₀ ≤ y → normTailMass P (2 * y) ≤ D * normTailMass P y := fun y hy =>
    ((div_lt_iff₀ (hx₀ y hy).1.1).1 (hx₀ y hy).1.2).le
  set K := 2 / (1 - 2 * D) with hK
  have hK0 : 0 ≤ K := div_nonneg two_pos.le (by linarith)
  have hKD : 2 + 2 * K * D ≤ K := by
    have : K * (1 - 2 * D) = 2 := div_mul_cancel₀ _ (by linarith)
    linarith
  have hint : ∀ y M : ℝ, IntegrableOn (fun x : E => ‖x‖) {x | y < ‖x‖ ∧ ‖x‖ ≤ M} P := by
    intro y M
    refine Measure.integrableOn_of_bounded (M := |M|) (measure_ne_top _ _)
      continuous_norm.aestronglyMeasurable ?_
    refine (ae_restrict_iff' ((measurableSet_norm_gt y).inter
      (measurableSet_le measurable_norm measurable_const))).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_norm]; exact hx.2.trans (le_abs_self M)
  have key : ∀ n : ℕ, ∀ y, x₀ ≤ y →
      ∫ x in {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 ^ n * y}, ‖x‖ ∂P ≤ K * (y * normTailMass P y) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hy0 : 0 < y := hx0.trans_le hy
      have : {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 ^ 0 * y} = ∅ := by
        ext x; simp
      rw [this, Measure.restrict_empty, integral_zero_measure]
      have := normTailMass_nonneg P y
      positivity
    | succ n ih =>
      intro y hy
      have hy0 : 0 < y := hx0.trans_le hy
      have hVn := normTailMass_nonneg P y
      have hsub : {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 ^ (n + 1) * y} ⊆
          {x | y < ‖x‖ ∧ ‖x‖ ≤ 2 * y} ∪ {x | 2 * y < ‖x‖ ∧ ‖x‖ ≤ 2 ^ n * (2 * y)} := by
        rintro x ⟨h1, h3⟩
        rcases le_or_gt ‖x‖ (2 * y) with h4 | h4
        · exact Or.inl ⟨h1, h4⟩
        · exact Or.inr ⟨h4, h3.trans (le_of_eq (by rw [pow_succ]; ring))⟩
      have h3 : ∫ x in {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 * y}, ‖x‖ ∂P ≤ 2 * y * normTailMass P y := by
        have hm : MeasurableSet {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 * y} :=
          (measurableSet_norm_gt y).inter (measurableSet_le measurable_norm measurable_const)
        calc _ ≤ ∫ _ in {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 * y}, 2 * y ∂P :=
              setIntegral_mono_on (hint _ _) (integrableOn_const (measure_ne_top _ _)) hm
                fun x hx => hx.2
          _ = 2 * y * P.real {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 * y} := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ _ := by
              gcongr
              exact measureReal_mono fun x hx => hx.1
      calc _ ≤ ∫ x in {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 * y} ∪
              {x | 2 * y < ‖x‖ ∧ ‖x‖ ≤ 2 ^ n * (2 * y)}, ‖x‖ ∂P :=
            setIntegral_mono_set ((hint _ _).union (hint _ _))
              (Eventually.of_forall fun x => norm_nonneg x) (Eventually.of_forall hsub)
        _ ≤ ∫ x in {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 * y}, ‖x‖ ∂P +
              ∫ x in {x : E | 2 * y < ‖x‖ ∧ ‖x‖ ≤ 2 ^ n * (2 * y)}, ‖x‖ ∂P := by
            refine le_of_eq (setIntegral_union (disjoint_left.2 fun x hx hx' => ?_)
              ((measurableSet_norm_gt _).inter (measurableSet_le measurable_norm measurable_const))
              (hint _ _) (hint _ _))
            exact absurd hx.2 (not_le.2 hx'.1)
        _ ≤ 2 * y * normTailMass P y + K * (2 * y * normTailMass P (2 * y)) :=
            add_le_add h3 (ih (2 * y) (by linarith))
        _ ≤ 2 * y * normTailMass P y + K * (2 * y * (D * normTailMass P y)) := by
            gcongr; exact hdouble y hy
        _ = (2 + 2 * K * D) * (y * normTailMass P y) := by ring
        _ ≤ _ := by gcongr
  refine ⟨K, x₀, hx0, hK0, fun y hy => ?_⟩
  have hy0 : 0 < y := hx0.trans_le hy
  have hcov : AECover (P.restrict {x : E | y < ‖x‖}) atTop
      fun n : ℕ => {x : E | ‖x‖ ≤ 2 ^ n * y} :=
    ⟨Eventually.of_forall fun x => by
      have : Tendsto (fun n : ℕ => (2 : ℝ) ^ n * y) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hy0
      exact this.eventually_ge_atTop ‖x‖,
      fun n => measurableSet_le measurable_norm measurable_const⟩
  have hres : ∀ n : ℕ, (P.restrict {x : E | y < ‖x‖}).restrict {x : E | ‖x‖ ≤ 2 ^ n * y} =
      P.restrict {x : E | y < ‖x‖ ∧ ‖x‖ ≤ 2 ^ n * y} := fun n => by
    rw [Measure.restrict_restrict (measurableSet_le measurable_norm measurable_const), inter_comm]
    rfl
  have hI : Integrable (fun x : E => ‖x‖) (P.restrict {x : E | y < ‖x‖}) := by
    refine hcov.integrable_of_integral_norm_bounded (K * (y * normTailMass P y)) (fun n => ?_)
      (Eventually.of_forall fun n => ?_)
    · rw [IntegrableOn, hres]; exact hint _ _
    · simp only [norm_norm]; rw [hres]; exact key n y hy
  refine ⟨hI, le_of_tendsto (hcov.integral_tendsto_of_countably_generated hI)
    (Eventually.of_forall fun n => ?_)⟩
  rw [hres]; exact key n y hy

/-- With tails of index `-α`, `α > 1`, the random vector is integrable. -/
theorem integrable_of_isRegularlyVarying {α : ℝ} (h : IsRegularlyVarying (normTailMass P) (-α)) (hα : 1 < α) :
    Integrable (fun x : E => x) P := by
  obtain ⟨K, x₀, hx0, -, hb⟩ := exists_bound_tail_moment h hα
  have h1 : IntegrableOn (fun x : E => x) {x | x₀ < ‖x‖} P :=
    (integrable_norm_iff continuous_id.aestronglyMeasurable).1 (hb x₀ le_rfl).1
  have h2 : IntegrableOn (fun x : E => x) {x | x₀ < ‖x‖}ᶜ P := by
    refine Measure.integrableOn_of_bounded (M := x₀) (measure_ne_top _ _)
      continuous_id.aestronglyMeasurable ?_
    exact (ae_restrict_iff' (measurableSet_norm_gt x₀).compl).2
      (Eventually.of_forall fun x hx => not_lt.1 hx)
  rw [← integrableOn_univ, ← union_compl_self {x : E | x₀ < ‖x‖}]
  exact h1.union h2

end InfinitelyDivisible
