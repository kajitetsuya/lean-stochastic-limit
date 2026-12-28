/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.SmallJumps

/-!
# Domains of attraction

Let `P` be a probability measure on a finite-dimensional inner product space, and let
`affineLaw (convPow P n) (r n) (c n)` be the law of `r n • (X₁ + ⋯ + Xₙ) + c n` for independent `Xᵢ`
with law `P`.

* `AttractedTo P Q r c`: these laws converge weakly to `Q`. `InDomainOfAttraction P Q`: this holds
  for some `r n > 0` and `c n`.
* `AttractedTo.tendsto_zero`: if `Q` is nondegenerate, then `r n → 0`.
* `attractedTo_iff_arrayLimitConditions`: the general criterion for a limit with triplet `(b, C, ν)`.
* `attractedTo_iff_tendstoAwayFromZero`: for a homogeneous Lévy measure `ν` of index `α ∈ (0, 2)`, the laws
  converge for a suitable centering if and only if `n P(r n • X ∈ ·) → ν` away from the origin.
* `inDomainOfAttraction_iff`: `P` is in the domain of attraction of a stable law with Lévy measure
  `ν` if and only if `P` is regularly varying with limit `ν`:
  `P(X / x ∈ ·) / P(‖X‖ > x) → ν / ν{‖y‖ > 1}` away from the origin as `x → ∞`.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The laws of the normalized sums `r n • (X₁ + ⋯ + Xₙ) + c n` converge weakly to `Q`, stated with
characteristic functions. -/
def AttractedTo (P Q : Measure E) (r : ℕ → ℝ) (c : ℕ → E) : Prop :=
  ∀ t, Tendsto (fun n => charFun (affineLaw (convPow P n) (r n) (c n)) t) atTop (𝓝 (charFun Q t))

/-- Some normalized sums of independent copies converge weakly to `Q`. -/
def InDomainOfAttraction (P Q : Measure E) : Prop :=
  ∃ r : ℕ → ℝ, ∃ c : ℕ → E, (∀ n, 0 < r n) ∧ AttractedTo P Q r c

/-- The array of the law of `r n • X`, repeated `n` times. -/
noncomputable def iidArray (P : Measure E) (r : ℕ → ℝ) (n _j : ℕ) : Measure E := P.map (r n • ·)

variable {P : Measure E} [IsProbabilityMeasure P] {Q : Measure E} {r : ℕ → ℝ} {c : ℕ → E}

instance isProbabilityMeasure_iidArray (P : Measure E) [IsProbabilityMeasure P] (r : ℕ → ℝ)
    (n j : ℕ) : IsProbabilityMeasure (iidArray P r n j) := by unfold iidArray; infer_instance

theorem charFun_affineLaw_convPow (P : Measure E) [IsProbabilityMeasure P] (r : ℝ) (c : E) (n : ℕ)
    (t : E) : charFun (affineLaw (convPow P n) r c) t = exp (⟪c, t⟫ * I) * charFun P (r • t) ^ n := by
  rw [charFun_affineLaw, charFun_convPow]

theorem attractedTo_iff_prod : AttractedTo P Q r c ↔ ∀ t, Tendsto (fun n =>
    (∏ j ∈ Finset.range n, charFun (iidArray P r n j) t) * exp (-(⟪-c n, t⟫ * I))) atTop
      (𝓝 (charFun Q t)) := by
  refine forall_congr' fun t => tendsto_congr fun n => ?_
  rw [charFun_affineLaw_convPow]
  simp only [iidArray, charFun_map_smul, Finset.prod_const, Finset.card_range, inner_neg_left,
    Complex.ofReal_neg, neg_mul, neg_neg]
  ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem sum_iidArray (P : Measure E) (r : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, iidArray P r n j = (n : ℝ≥0) • P.map (r n • ·) := by
  simp only [iidArray, Finset.sum_const, Finset.card_range]
  ext s _
  simp [ENNReal.smul_def]

omit [FiniteDimensional ℝ E] in
theorem isNullArray_iidArray (hr : ∀ n, 0 < r n) (h0 : Tendsto r atTop (𝓝 0)) {S : ℕ → Finset ℕ} :
    IsNullArray (iidArray P r) S atTop := by
  intro ε hε
  have h1 : Tendsto (fun n => ε / 2 / r n) atTop atTop :=
    Tendsto.const_mul_atTop (show 0 < ε / 2 by positivity) (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hr⟩)) |>.congr fun n => by
        simp only [Function.comp_apply, div_eq_mul_inv]
  filter_upwards [((tendsto_normTailMass_atTop P).comp h1).eventually (ge_mem_nhds hε)] with n hn j _
  refine le_trans ?_ hn
  simp only [Function.comp_apply]
  rw [← normTailMass_map_smul P (hr n)]
  refine measureReal_mono fun x hx => ?_
  have hx : ε ≤ ‖x‖ := hx
  change ε / 2 < ‖x‖
  linarith

/-! ### The scale tends to zero -/

theorem one_sub_norm_charFun_sq_two_smul_le (P : Measure E) [IsProbabilityMeasure P] (t : E) :
    1 - ‖charFun P ((2 : ℝ) • t)‖ ^ 2 ≤ 4 * (1 - ‖charFun P t‖ ^ 2) := by
  have hσ := levyIntegrable_of_isFiniteMeasure (symmetrizedLaw P)
  rw [← integral_one_sub_cos_symmetrizedLaw, ← integral_one_sub_cos_symmetrizedLaw, ← integral_const_mul]
  refine integral_mono (hσ.one_sub_cos _) ((hσ.one_sub_cos _).const_mul 4) fun x => ?_
  simp only [real_inner_smul_right]
  exact one_sub_cos_two_mul_le _

/-- A law whose characteristic function has modulus one near zero is a point mass. -/
theorem exists_eq_dirac_of_norm_charFun_eq_one_ball {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : E, ‖t‖ ≤ δ → ‖charFun P t‖ = 1) : ∃ x, P = Measure.dirac x := by
  have key : ∀ (n : ℕ) (t : E), ‖t‖ ≤ 2 ^ n * δ → ‖charFun P t‖ = 1 := by
    intro n
    induction n with
    | zero => intro t ht; exact h t (by simpa using ht)
    | succ n ih =>
      intro t ht
      have h1 := ih ((2 : ℝ)⁻¹ • t) (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg two_pos.le, inv_mul_le_iff₀ two_pos]
        rwa [pow_succ, mul_comm (2 ^ n) 2, mul_assoc] at ht)
      have h2 := one_sub_norm_charFun_sq_two_smul_le P ((2 : ℝ)⁻¹ • t)
      rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, h1] at h2
      have h3 := norm_charFun_le_one (μ := P) (t := t)
      nlinarith [norm_nonneg (charFun P t)]
  refine exists_eq_dirac_of_norm_charFun_eq_one fun t => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖t‖ / δ) one_lt_two
  exact key n t ((div_lt_iff₀ hδ).1 hn).le

/-- **The scale of normalized sums with a nondegenerate limit tends to zero.** -/
theorem AttractedTo.tendsto_zero [IsProbabilityMeasure Q] (hQ : IsNondegenerate Q)
    (hr : ∀ n, 0 < r n) (h : AttractedTo P Q r c) : Tendsto r atTop (𝓝 0) := by
  by_contra hcon
  obtain ⟨η, hη, hfr⟩ : ∃ η > 0, ∃ᶠ n in atTop, η ≤ r n := by
    rw [Metric.tendsto_nhds] at hcon
    push Not at hcon
    obtain ⟨η, hη, h1⟩ := hcon
    refine ⟨η, hη, h1.mono fun n hn => ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr n)] at hn
  -- a ball on which the limit is bounded away from zero
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff_ball.1
    ((continuous_charFun (μ := Q)).norm.continuousAt.eventually_const_lt
      (show 1 / 2 < ‖charFun Q 0‖ by simp; norm_num))
  let P' : ℕ → ProbabilityMeasure E := fun n => ⟨affineLaw (convPow P n) (r n) (c n), inferInstance⟩
  let Q' : ProbabilityMeasure E := ⟨Q, inferInstance⟩
  have hu := tendstoUniformlyOn_charFun (P := P') (Q := Q') h (isCompact_closedBall (0 : E) (δ / 2))
  rw [Metric.tendstoUniformlyOn_iff] at hu
  have hlow : ∀ᶠ n in atTop, ∀ t : E, ‖t‖ ≤ δ / 2 → 1 / 4 < ‖charFun P (r n • t)‖ ^ n := by
    filter_upwards [hu (1 / 4) (by norm_num)] with n hn t ht
    have h1 := hn t (by simpa using ht)
    have h2 := hδQ t (by rw [mem_ball_zero_iff]; linarith)
    have h3 : ‖charFun (P' n : Measure E) t‖ = ‖charFun P (r n • t)‖ ^ n := by
      change ‖charFun (affineLaw _ _ _) t‖ = _
      rw [norm_charFun_affineLaw, charFun_convPow, norm_pow]
    rw [← h3]
    rw [dist_eq_norm] at h1
    have h4 := norm_sub_norm_le (charFun Q t) (charFun (P' n : Measure E) t)
    change ‖charFun Q t - _‖ < 1 / 4 at h1
    linarith
  obtain ⟨x, hx⟩ := exists_eq_dirac_of_norm_charFun_eq_one_ball (P := P)
    (show 0 < η * (δ / 2) by positivity) fun s hs => by
      by_contra hne
      have hlt : ‖charFun P s‖ < 1 := lt_of_le_of_ne (norm_charFun_le_one s) hne
      have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt
      obtain ⟨n, hn1, hn2, hn3⟩ := (hfr.and_eventually (hlow.and
        (h1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)))).exists
      have h2 := hn2 ((r n)⁻¹ • s) (by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg (hr n).le, inv_mul_le_iff₀ (hr n)]
        exact hs.trans (by gcongr))
      rw [smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul] at h2
      exact lt_asymm h2 hn3
  obtain ⟨y, hy⟩ := exists_eq_dirac_of_norm_charFun_eq_one (μ := Q) fun t => by
    refine tendsto_nhds_unique (h t).norm (tendsto_const_nhds.congr fun n => ?_)
    rw [norm_charFun_affineLaw, charFun_convPow, norm_pow, hx, charFun_dirac,
      Complex.norm_exp_ofReal_mul_I, one_pow]
  exact hQ y hy

/-- **General criterion for the convergence of normalized sums.** -/
theorem attractedTo_iff_arrayLimitConditions (hr : ∀ n, 0 < r n) (h0 : Tendsto r atTop (𝓝 0)) {b : E}
    {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E} (hQ : HasLevyTriplet Q b C ν) :
    AttractedTo P Q r c ↔ ArrayLimitConditions (iidArray P r) (fun n => Finset.range n)
      (fun n => -c n) atTop b C ν :=
  attractedTo_iff_prod.trans (tendsto_prod_charFun_iff (isNullArray_iidArray hr h0) hQ)

/-! ### Limits with a homogeneous Lévy measure -/

section Homogeneous

variable {α : ℝ} {ν : Measure E}

omit [FiniteDimensional ℝ E] in
/-- The facts about the scale that follow from convergence away from the origin. -/
theorem tendsto_mul_normTailMass (hr : ∀ n, 0 < r n) (hν : LevyIntegrable ν) (hhom : IsHomogeneous α ν)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop ν) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => n * normTailMass P ((r n)⁻¹ * s)) atTop
      (𝓝 (s ^ (-α) * normTailMass ν 1)) := by
  have h1 := h.tendsto_normTailMass (fun n => finiteTails_of_isFiniteMeasure _) hν.finiteTails hs
    (hhom.continuousAt_normTailMass hs)
  rw [hhom.normTailMass_eq hs] at h1
  refine h1.congr fun n => ?_
  rw [show (r n)⁻¹ * s = s / r n by ring, ← normTailMass_map_smul P (hr n)]
  simp only [normTailMass]
  rw [measureReal_nnreal_smul_apply]
  simp

omit [FiniteDimensional ℝ E] in
theorem isRegularlyVarying_of_tendstoAwayFromZero (hα : 0 < α) (hr : ∀ n, 0 < r n) (hν : LevyIntegrable ν)
    (h0 : ν {0} = 0) (hne : ν ≠ 0) (hhom : IsHomogeneous α ν)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop ν) :
    IsRegularlyVarying (normTailMass P) (-α) :=
  isRegularlyVarying_of_sequence (fun _ _ hx hxy => normTailMass_anti (finiteTails_of_isFiniteMeasure P) hx hxy)
    (normTailMass_nonneg P) (tendsto_normTailMass_atTop P) hα
    (hhom.normTailMass_one_pos hν.finiteTails h0 hne) (fun n => inv_pos.2 (hr n))
    fun _ hs => tendsto_mul_normTailMass hr hν hhom h hs

omit [FiniteDimensional ℝ E] in
theorem tendsto_scale_of_tendstoAwayFromZero (hα : 0 < α) (hr : ∀ n, 0 < r n) (hν : LevyIntegrable ν)
    (h0 : ν {0} = 0) (hne : ν ≠ 0) (hhom : IsHomogeneous α ν)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop ν) :
    Tendsto r atTop (𝓝 0) := by
  have h1 := (sequence_facts (fun _ _ hx hxy => normTailMass_anti (finiteTails_of_isFiniteMeasure P)
    hx hxy) (normTailMass_nonneg P) (tendsto_normTailMass_atTop P) hα
    (hhom.normTailMass_one_pos hν.finiteTails h0 hne) (fun n => inv_pos.2 (hr n))
    fun _ hs => tendsto_mul_normTailMass hr hν hhom h hs).1
  exact h1.inv_tendsto_atTop.congr fun n => by simp

omit [FiniteDimensional ℝ E] in
/-- A bound for truncated moments of the normalized summands. -/
theorem exists_clippedMoment_iid_le (hα : 0 < α) (hr : ∀ n, 0 < r n) (hν : LevyIntegrable ν)
    (h0 : ν {0} = 0) (hne : ν ≠ 0) (hhom : IsHomogeneous α ν)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop ν) {p : ℕ} (hp : α < p) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ᶠ n : ℕ in atTop, n * clippedMoment (P.map (r n • ·)) p δ ≤ ε := by
  intro ε hε
  have hrv := isRegularlyVarying_of_tendstoAwayFromZero hα hr hν h0 hne hhom h
  have hr0 := tendsto_scale_of_tendstoAwayFromZero hα hr hν h0 hne hhom h
  obtain ⟨K, x₀, hx₀, hK, hb⟩ := exists_bound_truncated_moment hrv hp
  set N := normTailMass ν 1
  have hN : 0 < N := hhom.normTailMass_one_pos hν.finiteTails h0 hne
  have hlim : Tendsto (fun δ : ℝ => K * N * δ ^ ((p : ℝ) - α)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_zero_right (show 0 < (p : ℝ) - α by linarith)).const_mul (K * N)
  obtain ⟨δ₀, hδ₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨δ₀, hδ₀, fun δ hδ hle => ?_⟩
  have hδε : K * N * δ ^ ((p : ℝ) - α) < ε := hsub ⟨hδ, hle⟩
  have h1 := (tendsto_mul_normTailMass hr hν hhom h hδ).const_mul (K * δ ^ p)
  have h2 : K * δ ^ p * (δ ^ (-α) * N) = K * N * δ ^ ((p : ℝ) - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hδ, Real.rpow_natCast]; ring
  rw [h2] at h1
  have h3 : Tendsto (fun n => (r n)⁻¹ * δ) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hr0, Eventually.of_forall hr⟩)).atTop_mul_const hδ
  filter_upwards [h1.eventually (gt_mem_nhds hδε), h3.eventually_ge_atTop x₀] with n hn1 hn2
  refine le_trans ?_ hn1.le
  have h4 : clippedMoment (P.map (r n • ·)) p δ = r n ^ p * clippedMoment P p ((r n)⁻¹ * δ) := by
    rw [clippedMoment, integral_map (measurable_smul_const _).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), clippedMoment, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [norm_smul, Real.norm_of_nonneg (hr n).le, ← mul_pow, mul_min_of_nonneg _ _ (hr n).le,
      ← mul_assoc, mul_inv_cancel₀ (hr n).ne', one_mul]
  rw [h4]
  have hrn := hr n
  calc _ ≤ n * (r n ^ p * (K * (((r n)⁻¹ * δ) ^ p * normTailMass P ((r n)⁻¹ * δ)))) := by
        gcongr; exact hb _ hn2
    _ = _ := by rw [mul_pow, inv_pow]; field_simp

/-- **Sufficient condition for a stable limit**, with the truncated means as centering. -/
theorem arrayLimitConditions_of_tendstoAwayFromZero (hα : α ∈ Ioo (0 : ℝ) 2) (hr : ∀ n, 0 < r n)
    (hν : LevyIntegrable ν) (h0 : ν {0} = 0) (hne : ν ≠ 0) (hhom : IsHomogeneous α ν)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop ν) :
    ArrayLimitConditions (iidArray P r) (fun n => Finset.range n)
      (fun n => (n : ℝ) • clippedMean (P.map (r n • ·))) atTop 0 0 ν := by
  have h1 := arrayLimitConditions_of_small_jumps (μ := iidArray P r) (s := fun n => Finset.range n)
    (isNullArray_iidArray hr (tendsto_scale_of_tendstoAwayFromZero hα.1 hr hν h0 hne hhom h)) hν
    (by simpa only [sum_iidArray] using h) (fun ε hε => by
      obtain ⟨δ₀, hδ₀, hb⟩ := exists_clippedMoment_iid_le hα.1 hr hν h0 hne hhom h (p := 2)
        (by exact_mod_cast hα.2) ε hε
      refine ⟨δ₀, hδ₀, ?_⟩
      filter_upwards [hb δ₀ hδ₀ le_rfl] with n hn
      simpa [iidArray] using hn)
  convert h1 using 2 with n
  simp [iidArray, Nat.cast_smul_eq_nsmul]

/-- **Convergence to a law with a homogeneous Lévy measure.** Normalized sums converge for a suitable
centering if and only if `n P(r n • X ∈ ·) → ν` away from the origin. -/
theorem attractedTo_iff_tendstoAwayFromZero (hα : α ∈ Ioo (0 : ℝ) 2) (hr : ∀ n, 0 < r n) (hne : ν ≠ 0)
    (hhom : IsHomogeneous α ν) {b : E} (hQ : HasLevyTriplet Q b 0 ν) :
    (∃ c, AttractedTo P Q r c) ↔
      TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop ν := by
  have hQp := hQ.isProbabilityMeasure
  constructor
  · rintro ⟨c, hc⟩
    have hr0 := hc.tendsto_zero (hQ.isNondegenerate_iff.2 fun h => hne h.2) hr
    have := ((attractedTo_iff_arrayLimitConditions hr hr0 hQ).1 hc).away
    simpa only [sum_iidArray] using this
  · intro h
    have hr0 := tendsto_scale_of_tendstoAwayFromZero hα.1 hr hQ.levyIntegrable hQ.singleton_zero hne hhom h
    have h1 := arrayLimitConditions_of_tendstoAwayFromZero hα hr hQ.levyIntegrable hQ.singleton_zero hne hhom h
    refine ⟨fun n => b - (n : ℝ) • clippedMean (P.map (r n • ·)),
      (attractedTo_iff_arrayLimitConditions hr hr0 hQ).2 ⟨?_, h1.cov, h1.away⟩⟩
    have h2 := h1.drift.add_const b
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    abel

/-! ### Regular variation of the law -/

/-- The law `P` is regularly varying with limit measure `ν`: the laws of `X / x`, divided by
`P(‖X‖ > x)`, converge to `ν` away from the origin as `x → ∞`. This is meant for limits
`ν ≠ 0` with finite tails, as in all theorems below. For bounded `P` the normalizing factor is eventually `0⁻¹ = 0`, so that
`IsRegularlyVaryingLaw P 0` holds. -/
def IsRegularlyVaryingLaw (P : Measure E) (ν : Measure E) : Prop :=
  TendstoAwayFromZero (fun x : ℝ => (normTailMass P x)⁻¹.toNNReal • P.map (x⁻¹ • ·)) atTop ν

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem TendstoAwayFromZero.smul {ι : Type*} {l : Filter ι} {κ : ι → Measure E} {ν : Measure E}
    (h : TendstoAwayFromZero κ l ν) {u : ι → ℝ≥0} {u₀ : ℝ≥0} (hu : Tendsto u l (𝓝 u₀)) :
    TendstoAwayFromZero (fun n => u n • κ n) l (u₀ • ν) := by
  intro f hf hb h0
  simp only [integral_smul_nnreal_measure, NNReal.smul_def]
  exact ((NNReal.continuous_coe.tendsto _).comp hu).smul (h f hf hb h0)

omit [FiniteDimensional ℝ E] in
theorem IsHomogeneous.tendsto_normTailMass_zero (hα : 0 < α) (hhom : IsHomogeneous α ν) :
    Tendsto (normTailMass ν) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_neg_atTop hα).mul_const (normTailMass ν 1)
  rw [zero_mul] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx using (hhom.normTailMass_eq hx).symm

theorem isRegularlyVaryingLaw_of_tendstoAwayFromZero (hα : 0 < α) (hr : ∀ n, 0 < r n) (hν : LevyIntegrable ν)
    (h0 : ν {0} = 0) (hne : ν ≠ 0) (hhom : IsHomogeneous α ν)
    (h : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map (r n • ·)) atTop ν) :
    IsRegularlyVaryingLaw P ((normTailMass ν 1)⁻¹.toNNReal • ν) := by
  set N := normTailMass ν 1 with hNdef
  have hN : 0 < N := hhom.normTailMass_one_pos hν.finiteTails h0 hne
  have hanti : ∀ x y, 0 < x → x ≤ y → normTailMass P y ≤ normTailMass P x := fun _ _ hx hxy =>
    normTailMass_anti (finiteTails_of_isFiniteMeasure P) hx hxy
  obtain ⟨-, hpos, hratio⟩ := sequence_facts hanti (normTailMass_nonneg P) (tendsto_normTailMass_atTop P) hα
    hN (fun n => inv_pos.2 (hr n)) fun _ hs => tendsto_mul_normTailMass hr hν hhom h hs
  obtain ⟨hn, hn1⟩ := tendsto_ceil_inv_mul ((eventually_gt_atTop 0).mono fun x hx => hpos x hx)
    (tendsto_normTailMass_atTop P)
  set m : ℝ → ℕ := fun x => ⌈(normTailMass P x)⁻¹⌉₊
  have hρ : 0 < N ^ (-1 / α) := by positivity
  have h1 : TendstoAwayFromZero (fun x => (m x : ℝ≥0) • P.map (r (m x) • ·)) atTop ν :=
    fun f hf hb h0 => (h f hf hb h0).comp hn
  have h2 := h1.scale (fun x => finiteTails_of_isFiniteMeasure _) hν.finiteTails
    (hhom.tendsto_normTailMass_zero hα) hρ hratio
  have h3 : Tendsto (fun x => ((m x : ℝ) * normTailMass P x)⁻¹.toNNReal) atTop (𝓝 1) := by
    have := (continuous_real_toNNReal.tendsto _).comp (hn1.inv₀ one_ne_zero)
    simpa only [inv_one, Real.toNNReal_one, Function.comp_def] using this
  have h4 := h2.smul h3
  have e0 : ν.map (N ^ (-1 / α) • ·) = N⁻¹.toNNReal • ν := by
    rw [hhom _ hρ, ← Real.rpow_mul hN.le, div_mul_cancel₀ _ hα.ne', Real.rpow_neg_one]; rfl
  rw [e0, one_smul] at h4
  intro f hf hb hf0
  refine (h4 f hf hb hf0).congr' ?_
  filter_upwards [eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with x hx hm
  have hV := hpos x hx
  have hm' : (0 : ℝ) < m x := Nat.cast_pos.2 hm
  congr 1
  rw [Measure.map_smul _ (measurable_smul_const _).aemeasurable, map_smul_map_smul, smul_smul]
  congr 1
  · rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), NNReal.coe_natCast]
    field_simp
  · congr 1; funext y; congr 1
    change (r (m x))⁻¹ / x * r (m x) = x⁻¹
    have := (hr (m x)).ne'
    field_simp

/-- **Norming constants**: if `V` is regularly varying, positive, nonincreasing, and tends to zero,
then `n V(a n) → 1` for some `a n → ∞`. -/
theorem exists_norming {V : ℝ → ℝ} (hanti : ∀ x y, 0 < x → x ≤ y → V y ≤ V x)
    (hpos : ∀ x, 0 < x → 0 < V x) (h0 : Tendsto V atTop (𝓝 0)) (h : IsRegularlyVarying V (-α)) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Tendsto a atTop atTop ∧
      Tendsto (fun n : ℕ => n * V (a n)) atTop (𝓝 1) := by
  have hex : ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧ (1 < n * V 1 → n * V a ≤ 1 ∧
      1 < n * V (a * (1 - 1 / ((n : ℝ) + 2)))) := by
    intro n
    by_cases hn : 1 < n * V 1
    swap
    · exact ⟨1, one_pos, fun h => absurd h hn⟩
    set S := {x : ℝ | 0 < x ∧ n * V x ≤ 1} with hS
    have hbdd : ∀ x ∈ S, 1 ≤ x := fun x hx => by
      by_contra hcon
      have h1 := hanti x 1 hx.1 (not_le.1 hcon).le
      have h2 : (n : ℝ) * V 1 ≤ n * V x := by gcongr
      linarith [hx.2]
    have hne : S.Nonempty := by
      have h1 := h0.const_mul (n : ℝ)
      rw [mul_zero] at h1
      obtain ⟨x, hx1, hx2⟩ := ((h1.eventually (ge_mem_nhds one_pos)).and
        (eventually_gt_atTop 0)).exists
      exact ⟨x, hx2, hx1⟩
    have hi : 1 ≤ sInf S := le_csInf hne hbdd
    have hq0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hq1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    obtain ⟨a, haS, ha⟩ := exists_lt_of_csInf_lt hne
      (show sInf S < sInf S / (1 - 1 / ((n : ℝ) + 2)) by
        rw [lt_div_iff₀ hq0]; nlinarith)
    refine ⟨a, haS.1, fun _ => ⟨haS.2, ?_⟩⟩
    by_contra hcon
    have hmem : a * (1 - 1 / ((n : ℝ) + 2)) ∈ S := ⟨mul_pos haS.1 hq0, not_lt.1 hcon⟩
    exact absurd (csInf_le ⟨1, hbdd⟩ hmem) (not_le.2 ((lt_div_iff₀ hq0).1 ha))
  choose a ha hprop using hex
  have hev : ∀ᶠ n : ℕ in atTop, 1 < n * V 1 :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (hpos 1 one_pos)).eventually_gt_atTop 1
  have hatop : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun M => ?_
    have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
    filter_upwards [hev, (tendsto_natCast_atTop_atTop.atTop_mul_const
      (hpos _ hM)).eventually_gt_atTop 1] with n h1 h2
    by_contra hcon
    have h3 := hanti _ _ (ha n) ((not_le.1 hcon).le.trans (le_max_left M 1))
    have h4 : (n : ℝ) * V (max M 1) ≤ n * V (a n) := by gcongr
    linarith [(hprop n h1).1]
  refine ⟨a, ha, hatop, tendsto_order.2 ⟨fun w hw => ?_, fun w hw => ?_⟩⟩
  · -- lower bound through a fixed factor close to one
    have hcont : Tendsto (fun v : ℝ => (v ^ (-α))⁻¹) (𝓝 1) (𝓝 1) := by
      have h1 := (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at h1
      simpa using h1.inv₀ one_ne_zero
    obtain ⟨v, hv1, hv0, hv⟩ := (((hcont.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds hw)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
    have h1 := (((h.tendsto v hv0).comp hatop).inv₀ (Real.rpow_pos_of_pos hv0 _).ne')
    have h2 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using this.const_sub 1
    filter_upwards [h1.eventually_const_lt hv1, h2.eventually_const_lt hv, hev] with n e1 e2 e3
    refine e1.trans_le ?_
    simp only [Function.comp_apply]
    have hva := hpos _ (mul_pos hv0 (ha n))
    rw [inv_div, div_le_iff₀ hva]
    have e4 := (hprop n e3).2
    have e5 := hanti _ _ (mul_pos hv0 (ha n))
      (show v * a n ≤ a n * (1 - 1 / ((n : ℝ) + 2)) by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left e2.le (ha n).le)
    have e6 : (n : ℝ) * V (a n * (1 - 1 / ((n : ℝ) + 2))) ≤ n * V (v * a n) := by gcongr
    have e7 := hpos _ (ha n)
    calc V (a n) = 1 * V (a n) := (one_mul _).symm
      _ ≤ n * V (v * a n) * V (a n) := by gcongr; linarith
      _ = _ := by ring
  · filter_upwards [hev] with n h1
    exact lt_of_le_of_lt (hprop n h1).1 hw

omit [FiniteDimensional ℝ E] in
/-- The tail of a regularly varying law. -/
theorem IsRegularlyVaryingLaw.isRegularlyVarying (h : IsRegularlyVaryingLaw P ν) (hν : FiniteTails ν) (h0 : ν {0} = 0)
    (hne : ν ≠ 0) (hhom : IsHomogeneous α ν) :
    IsRegularlyVarying (normTailMass P) (-α) ∧ (∀ x, 0 < x → 0 < normTailMass P x) ∧ normTailMass ν 1 = 1 := by
  have hN := hhom.normTailMass_one_pos hν h0 hne
  have hlim : ∀ s : ℝ, 0 < s → Tendsto (fun x => normTailMass P (s * x) / normTailMass P x) atTop
      (𝓝 (s ^ (-α) * normTailMass ν 1)) := fun s hs => by
    have h1 := h.tendsto_normTailMass (fun n => finiteTails_of_isFiniteMeasure _) hν hs
      (hhom.continuousAt_normTailMass hs)
    rw [hhom.normTailMass_eq hs] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have e1 := normTailMass_map_smul P (inv_pos.2 hx) s
    rw [div_inv_eq_mul] at e1
    rw [← e1]
    simp only [normTailMass]
    rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ (inv_nonneg.2 measureReal_nonneg)]
    field_simp
  have hpos : ∀ x, 0 < x → 0 < normTailMass P x := fun x hx => by
    have h1 := hlim 1 one_pos
    rw [Real.one_rpow, one_mul] at h1
    obtain ⟨y, hy1, hy2⟩ := ((h1.eventually (lt_mem_nhds hN)).and (eventually_ge_atTop x)).exists
    refine lt_of_lt_of_le ?_ (normTailMass_anti (finiteTails_of_isFiniteMeasure P) hx hy2)
    refine lt_of_le_of_ne (normTailMass_nonneg _ _) fun hzero => ?_
    rw [← hzero, div_zero] at hy1
    exact lt_irrefl _ hy1
  have hone : normTailMass ν 1 = 1 := by
    have h1 := hlim 1 one_pos
    rw [Real.one_rpow, one_mul] at h1
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [one_mul, div_self (hpos x hx).ne']
  refine ⟨⟨(eventually_gt_atTop 0).mono fun x hx => hpos x hx, fun s hs => ?_⟩, hpos, hone⟩
  have := hlim s hs
  rwa [hone, mul_one] at this

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Convergence along norming constants: if `a n → ∞` and `n P(‖X‖ > a n) → 1`, then
`n P(X / a n ∈ ·)` converges to the limit measure. -/
theorem IsRegularlyVaryingLaw.tendstoAwayFromZero_of_norming (h : IsRegularlyVaryingLaw P ν) {a : ℕ → ℝ}
    (hatop : Tendsto a atTop atTop)
    (han : Tendsto (fun n : ℕ => n * normTailMass P (a n)) atTop (𝓝 1)) :
    TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) • P.map ((a n)⁻¹ • ·)) atTop ν := by
  have h2 : TendstoAwayFromZero (fun n : ℕ => (normTailMass P (a n))⁻¹.toNNReal • P.map ((a n)⁻¹ • ·)) atTop
      ν := fun f hf hb hf0 => (h f hf hb hf0).comp hatop
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ) * normTailMass P (a n)).toNNReal) atTop (𝓝 1) := by
    have := (continuous_real_toNNReal.tendsto _).comp han
    simpa only [Real.toNNReal_one, Function.comp_def] using this
  have h4 := h2.smul h3
  rw [one_smul] at h4
  intro f hf hb hf0
  refine (h4 f hf hb hf0).congr' ?_
  filter_upwards [han.eventually_const_lt zero_lt_one] with n hn
  congr 1
  rw [smul_smul]
  congr 1
  have hV : 0 < normTailMass P (a n) := pos_of_mul_pos_right hn (Nat.cast_nonneg n)
  rw [← NNReal.coe_inj, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ (by positivity), NNReal.coe_natCast]
  field_simp

/-- **Domains of attraction of stable laws with index `α ∈ (0, 2)`.** The law `P` is in the domain of
attraction of a law with triplet `(b, 0, ν)`, `ν` homogeneous of index `α`, if and only if `P` is
regularly varying with limit measure proportional to `ν`. -/
theorem inDomainOfAttraction_iff (hα : α ∈ Ioo (0 : ℝ) 2) (hne : ν ≠ 0) (hhom : IsHomogeneous α ν)
    {b : E} (hQ : HasLevyTriplet Q b 0 ν) :
    InDomainOfAttraction P Q ↔ IsRegularlyVaryingLaw P ((normTailMass ν 1)⁻¹.toNNReal • ν) := by
  have hν := hQ.levyIntegrable
  have h0 := hQ.singleton_zero
  constructor
  · rintro ⟨r, c, hr, hc⟩
    exact isRegularlyVaryingLaw_of_tendstoAwayFromZero hα.1 hr hν h0 hne hhom
      ((attractedTo_iff_tendstoAwayFromZero hα hr hne hhom hQ).1 ⟨c, hc⟩)
  · intro h
    set N := normTailMass ν 1 with hNdef
    have hN : 0 < N := hhom.normTailMass_one_pos hν.finiteTails h0 hne
    set ν' := N⁻¹.toNNReal • ν with hν'
    have hNN : N⁻¹.toNNReal ≠ 0 := by
      rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
    have g1 : LevyIntegrable ν' := hν.smul _
    have g2 : ν' {0} = 0 := by simp [hν', h0]
    have g3 : ν' ≠ 0 := fun h3 => hne (by
      have := congrArg (fun ρ => (N⁻¹.toNNReal)⁻¹ • ρ) h3
      simpa [hν', smul_smul, inv_mul_cancel₀ hNN] using this)
    have g4 : IsHomogeneous α ν' := fun s hs => by
      rw [hν', Measure.map_smul _ (measurable_smul_const _).aemeasurable, hhom s hs, smul_comm]
    obtain ⟨hrv, hpos, -⟩ := h.isRegularlyVarying g1.finiteTails g2 g3 g4
    obtain ⟨a, ha, hatop, han⟩ := exists_norming (fun _ _ hx hxy =>
      normTailMass_anti (finiteTails_of_isFiniteMeasure P) hx hxy) hpos (tendsto_normTailMass_atTop P) hrv
    have h1 := h.tendstoAwayFromZero_of_norming hatop han
    have hκ : 0 < N ^ (1 / α) := by positivity
    have h2 := h1.scale (fun n => finiteTails_of_isFiniteMeasure _) g1.finiteTails
      (g4.tendsto_normTailMass_zero hα.1) hκ tendsto_const_nhds
    have e0 : ν'.map (N ^ (1 / α) • ·) = ν := by
      rw [g4 _ hκ, ← Real.rpow_mul hN.le, one_div_mul_cancel hα.1.ne', Real.rpow_one, hν']
      change N.toNNReal • (N⁻¹.toNNReal • ν) = ν
      rw [smul_smul, ← Real.toNNReal_mul hN.le, mul_inv_cancel₀ hN.ne', Real.toNNReal_one, one_smul]
    rw [e0] at h2
    have hr : ∀ n, 0 < N ^ (1 / α) * (a n)⁻¹ := fun n => mul_pos hκ (inv_pos.2 (ha n))
    obtain ⟨c, hc⟩ := (attractedTo_iff_tendstoAwayFromZero (P := P) (r := fun n => N ^ (1 / α) * (a n)⁻¹) hα
      hr hne hhom hQ).2 (by
        convert h2 using 2 with n
        rw [Measure.map_smul _ (measurable_smul_const _).aemeasurable, map_smul_map_smul])
    exact ⟨_, c, hr, hc⟩

end Homogeneous

end InfinitelyDivisible
