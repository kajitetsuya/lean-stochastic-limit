/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Scaling

/-!
# Stable laws

A law `μ` on a finite-dimensional inner product space is *stable* if for every `n ≥ 1` the law of the
sum of `n` independent copies is an affine image `x ↦ a • x + c`, `a > 0`, of `μ`.

* `isStable_of_tendsto`: limits of affinely normalized sums of independent copies of a
  random vector are stable.
* `IsHomogeneous α ν`: the measure `ν` satisfies `ν(r⁻¹ B) = r^α ν(B)` for all `r > 0`.
* `isStable_iff`: a nondegenerate law is stable if and only if it is Gaussian or it has no Gaussian
  part and its Lévy measure is homogeneous with an index `α ∈ (0, 2)`.
* `HasLevyTriplet.convPow_eq_affineLaw`, `HasLevyTriplet.convPow_gaussian`: the scaling constants are
  `n^(1/α)` and `n^(1/2)`.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A law such that sums of independent copies are affine images of one copy. -/
structure IsStable (μ : Measure E) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  exists_affine : ∀ n : ℕ, n ≠ 0 → ∃ a : ℝ, 0 < a ∧ ∃ c : E, convPow μ n = affineLaw μ a c

/-- Point masses are stable. -/
theorem isStable_dirac (x : E) : IsStable (Measure.dirac x) := by
  refine ⟨inferInstance, fun n _ => ⟨1, one_pos, ((n : ℝ) - 1) • x, ?_⟩⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_convPow, affineLaw, Measure.map_dirac' (by fun_prop), charFun_dirac, charFun_dirac,
    ← Complex.exp_natCast_mul]
  congr 1
  simp only [inner_add_left, real_inner_smul_left]
  push_cast; ring

/-- **Limits of normalized sums are stable.** -/
theorem isStable_of_tendsto {P : Measure E} [IsProbabilityMeasure P] {Q : ProbabilityMeasure E}
    {r : ℕ → ℝ} {c : ℕ → E} (hr : ∀ n, 0 < r n)
    (h : ∀ t, Tendsto (fun n => charFun (affineLaw (convPow P n) (r n) (c n)) t) atTop
      (𝓝 (charFun (Q : Measure E) t))) : IsStable (Q : Measure E) := by
  by_cases hQ : IsNondegenerate (Q : Measure E)
  swap
  · simp only [IsNondegenerate, not_forall, not_not] at hQ
    obtain ⟨x, hx⟩ := hQ
    rw [hx]
    exact isStable_dirac x
  refine ⟨inferInstance, fun k hk => ?_⟩
  have hsub : Tendsto (fun n : ℕ => n * k) atTop atTop :=
    tendsto_id.atTop_mul_const' (Nat.pos_of_ne_zero hk)
  let R : ℕ → ProbabilityMeasure E := fun n =>
    ⟨affineLaw (convPow P (n * k)) (r (n * k)) (c (n * k)), inferInstance⟩
  let Q' : ProbabilityMeasure E := ⟨convPow (Q : Measure E) k, inferInstance⟩
  have h1 : ∀ n, affineLaw (R n : Measure E) (r n * (r (n * k))⁻¹)
      ((k : ℝ) • c n - (r n * (r (n * k))⁻¹) • c (n * k)) =
      convPow (affineLaw (convPow P n) (r n) (c n)) k := fun n => by
    change affineLaw (affineLaw _ _ _) _ _ = _
    rw [affineLaw_affineLaw, convPow_affineLaw, convPow_mul, mul_assoc,
      inv_mul_cancel₀ (hr _).ne', mul_one, add_sub_cancel]
  have h2 : ∀ t, Tendsto (fun n => charFun (affineLaw (R n : Measure E) (r n * (r (n * k))⁻¹)
      ((k : ℝ) • c n - (r n * (r (n * k))⁻¹) • c (n * k))) t) atTop
      (𝓝 (charFun (Q' : Measure E) t)) := fun t => by
    simp only [h1, charFun_convPow]
    change Tendsto _ _ (𝓝 (charFun (convPow (Q : Measure E) k) t))
    rw [charFun_convPow]
    exact (h t).pow k
  obtain ⟨a, ha, d, -, -, hd⟩ := convergence_of_types (P := R) (Q := Q) (Q' := Q')
    (fun n => mul_pos (hr _) (inv_pos.2 (hr _))) (fun t => (h t).comp hsub) h2 hQ
    (isNondegenerate_convPow hQ hk)
  exact ⟨a, ha, d, hd⟩

/-- A stable law is infinitely divisible. -/
theorem IsStable.isInfinitelyDivisible {μ : Measure E} (h : IsStable μ) :
    IsInfinitelyDivisible μ := by
  have hμ := h.isProbabilityMeasure
  refine ⟨hμ, fun n hn => ?_⟩
  obtain ⟨a, ha, c, hc⟩ := h.exists_affine n hn
  refine ⟨affineLaw μ a⁻¹ (-((n : ℝ)⁻¹ • a⁻¹ • c)), inferInstance, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [convPow_affineLaw, hc, affineLaw_affineLaw, inv_mul_cancel₀ ha.ne', smul_neg, smul_smul,
    mul_inv_cancel₀ hn', one_smul, add_neg_cancel, affineLaw_one_zero]

/-- A measure that is homogeneous of index `α`: the image under `x ↦ r • x` is `r^α` times the
measure. -/
def IsHomogeneous (α : ℝ) (ν : Measure E) : Prop :=
  ∀ r : ℝ, 0 < r → ν.map (r • ·) = ENNReal.ofReal (r ^ α) • ν

/-! ### Multiplicative sequences -/

/-- A function on the positive integers that is additive over products and nondecreasing is a multiple
of the logarithm. -/
theorem eq_log_of_mul_add {f : ℕ → ℝ} (hmul : ∀ m n, m ≠ 0 → n ≠ 0 → f (m * n) = f m + f n)
    (hmono : ∀ m n, m ≠ 0 → m ≤ n → f m ≤ f n) {n : ℕ} (hn : n ≠ 0) :
    f n * Real.log 2 = f 2 * Real.log n := by
  have hpow : ∀ (m : ℕ), m ≠ 0 → ∀ k : ℕ, f (m ^ k) = k * f m := by
    intro m hm k
    induction k with
    | zero =>
      have := hmul 1 1 one_ne_zero one_ne_zero
      simp only [mul_one] at this
      simp; linarith
    | succ k ih => rw [pow_succ, hmul _ _ (pow_ne_zero _ hm) hm, ih]; push_cast; ring
  have hf2 : 0 ≤ f 2 := by
    have h1 := hmul 1 1 one_ne_zero one_ne_zero
    have h2 := hmono 1 2 one_ne_zero one_le_two
    simp only [mul_one] at h1
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ k : ℕ, k * |f n * Real.log 2 - f 2 * Real.log n| ≤ f 2 * Real.log 2 := by
    intro k
    have hnk : n ^ k ≠ 0 := pow_ne_zero _ hn
    set j := Nat.log 2 (n ^ k)
    have h1 : 2 ^ j ≤ n ^ k := Nat.pow_log_le_self 2 hnk
    have h2 : n ^ k ≤ 2 ^ (j + 1) := (Nat.lt_pow_succ_log_self one_lt_two _).le
    have a1 := hmono _ _ (pow_ne_zero j two_ne_zero) h1
    have a2 := hmono _ _ hnk h2
    rw [hpow 2 two_ne_zero, hpow n hn] at a1 a2
    have h1' : ((2 : ℝ) ^ j) ≤ (n : ℝ) ^ k := by exact_mod_cast h1
    have h2' : (n : ℝ) ^ k ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast h2
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have b1 := Real.log_le_log (by positivity) h1'
    have b2 := Real.log_le_log (by positivity) h2'
    rw [Real.log_pow, Real.log_pow] at b1 b2
    push_cast at a2 b2
    have h3 : (k : ℝ) * |f n * Real.log 2 - f 2 * Real.log n| =
        |(k * f n) * Real.log 2 - f 2 * (k * Real.log n)| := by
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
      ring_nf
    rw [h3, abs_le]
    constructor <;> nlinarith
  by_contra hne
  have hpos : 0 < |f n * Real.log 2 - f 2 * Real.log n| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (f 2 * Real.log 2 / |f n * Real.log 2 - f 2 * Real.log n|)
  rw [div_lt_iff₀ hpos] at hk
  exact absurd (key k) (not_le.2 hk)

/-! ### The Lévy measure of a stable law -/

section LevyMeasure

variable {ν : Measure E}

omit [FiniteDimensional ℝ E] in
theorem integral_levyWeight_map_smul (ν : Measure E) (r : ℝ) :
    ∫ x, levyWeight x ∂(ν.map (r • ·)) = ∫ x, levyWeight (r • x) ∂ν :=
  integral_map (measurable_smul_const r).aemeasurable continuous_levyWeight.aestronglyMeasurable

omit [FiniteDimensional ℝ E] in
theorem LevyIntegrable.integrable_levyWeight_smul (h : LevyIntegrable ν) (r : ℝ) :
    Integrable (fun x : E => levyWeight (r • x)) ν :=
  h.of_norm_le (by fun_prop) (c := 1 + r ^ 2) fun x => by
    simpa [abs_of_nonneg (levyWeight_nonneg _)] using levyWeight_smul_le r x

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem LevyIntegrable.integral_levyWeight_pos (h : LevyIntegrable ν) (h0 : ν {0} = 0)
    (hν : ν ≠ 0) : 0 < ∫ x, levyWeight x ∂ν := by
  refine lt_of_le_of_ne (integral_nonneg levyWeight_nonneg) fun h1 => hν ?_
  have h2 := (integral_eq_zero_iff_of_nonneg levyWeight_nonneg h).1 h1.symm
  rw [← Measure.measure_univ_eq_zero]
  refine measure_mono_null (fun x _ => ?_) (measure_union_null h2 h0)
  by_cases hx : x = 0
  · exact Or.inr hx
  · exact Or.inl (levyWeight_pos hx).ne'

omit [FiniteDimensional ℝ E] in
/-- If the Lévy measure scales like `n^(1/2)`, then it vanishes. -/
theorem eq_zero_of_sqrt_scaling (h : LevyIntegrable ν) (h0 : ν {0} = 0)
    (hs : ∀ n : ℕ, n ≠ 0 → ∀ a : ℝ, 0 < a → a ^ 2 = n →
      n * ∫ x, levyWeight x ∂ν ≤ ∫ x, levyWeight (a • x) ∂ν) : ν = 0 := by
  have h1 : ∀ n : ℕ, ∀ᵐ x ∂ν, n ≠ 0 → levyWeight (√n • x) = n * levyWeight x := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
    have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
    have hle : ∀ x : E, 0 ≤ n * levyWeight x - levyWeight (√n • x) := fun x => by
      have := levyWeight_smul_le_sq (Real.one_le_sqrt.2 hn1) x
      rw [hsq] at this; linarith
    have hi := h.integrable_levyWeight_smul √n
    have hint : ∫ x, ((n : ℝ) * levyWeight x - levyWeight (√n • x)) ∂ν = 0 := by
      refine le_antisymm ?_ (integral_nonneg hle)
      rw [integral_sub (Integrable.const_mul h _) hi, integral_const_mul]
      linarith [hs n hn √n (Real.sqrt_pos.2 (by linarith)) hsq]
    filter_upwards [(integral_eq_zero_iff_of_nonneg hle
      (integrable_fun_sub (Integrable.const_mul h _) hi)).1 hint] with x hx _
    simp only [Pi.zero_apply] at hx; linarith
  rw [← Measure.measure_univ_eq_zero]
  have h2 : ∀ᵐ x ∂ν, ∀ n : ℕ, n ≠ 0 → levyWeight (√n • x) = n * levyWeight x := ae_all_iff.2 h1
  refine measure_mono_null (fun x _ => ?_) (measure_union_null (ae_iff.1 h2) h0)
  by_cases hx : x = 0
  · exact Or.inr hx
  refine Or.inl fun hall => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖x‖ ^ 2 + 1 / levyWeight x)
  have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.2 hx) 2
  have hw := levyWeight_pos hx
  have hn0 : n ≠ 0 := by
    rintro rfl
    have : 0 < 1 / ‖x‖ ^ 2 + 1 / levyWeight x := by positivity
    simp only [Nat.cast_zero] at hn; linarith
  have h3 := hall n hn0
  have h4 : 1 < n * levyWeight x := by
    rw [← div_lt_iff₀ hw]; linarith [show 0 < 1 / ‖x‖ ^ 2 by positivity]
  linarith [levyWeight_le_one (√n • x)]

omit [FiniteDimensional ℝ E] in
theorem tendsto_integral_levyWeight_smul_zero (h : LevyIntegrable ν) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, levyWeight (u n • x) ∂ν) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ x, levyWeight (u n • x) ∂ν) atTop (𝓝 (∫ _, 0 ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (1 + 1) * levyWeight x)
      (Eventually.of_forall fun n => (h.integrable_levyWeight_smul _).aestronglyMeasurable) ?_
      (Integrable.const_mul h _) (Eventually.of_forall fun x => ?_)
    · filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 one_pos)] with n hn
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (levyWeight_nonneg _)]
      refine (levyWeight_smul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (levyWeight_nonneg _))
      rw [dist_zero_right, Real.norm_eq_abs] at hn
      have : u n ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hn.le
      linarith
    · have := (continuous_levyWeight.tendsto ((0 : ℝ) • x)).comp (hu.smul_const x)
      simpa [Function.comp_def] using this
  simpa using h1

omit [FiniteDimensional ℝ E] in
theorem map_smul_map_smul (ν : Measure E) (r s : ℝ) :
    (ν.map (r • ·)).map (s • ·) = ν.map ((s * r) • ·) := by
  rw [Measure.map_map (measurable_smul_const s) (measurable_smul_const r)]
  congr 1; funext x; simp [smul_smul]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem map_one_smul (ν : Measure E) : ν.map ((1 : ℝ) • ·) = ν := by simp

omit [FiniteDimensional ℝ E] in
/-- The scale of a nonzero Lévy measure is determined by the image measure. -/
theorem scale_unique (h : LevyIntegrable ν) (h0 : ν {0} = 0) (hν : ν ≠ 0) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hrs : ν.map (r • ·) = ν.map (s • ·)) : r = s := by
  have key : ∀ r s : ℝ, 0 < r → 0 < s → ν.map (r • ·) = ν.map (s • ·) → ¬ r < s := by
    intro r s hr hs hrs hlt
    set q := r / s
    have hq1 : q < 1 := (div_lt_one hs).2 hlt
    have hq0 : 0 ≤ q := by positivity
    have h1 : ν.map (q • ·) = ν := by
      have h2 := congrArg (fun ρ => ρ.map (s⁻¹ • ·)) hrs
      simp only [map_smul_map_smul, inv_mul_cancel₀ hs.ne', map_one_smul] at h2
      rw [← h2]; congr 1; funext x; congr 1; simp only [q]; ring
    have h2 : ∀ n : ℕ, ν.map ((q ^ n) • ·) = ν := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← map_smul_map_smul, h1, ih]
    have h3 := tendsto_integral_levyWeight_smul_zero h
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    have h4 : ∀ n : ℕ, ∫ x, levyWeight (q ^ n • x) ∂ν = ∫ x, levyWeight x ∂ν := fun n => by
      rw [← integral_levyWeight_map_smul, h2]
    simp only [h4] at h3
    exact (h.integral_levyWeight_pos h0 hν).ne' (tendsto_nhds_unique tendsto_const_nhds h3)
  exact le_antisymm (not_lt.1 (key s r hs hr hrs.symm)) (not_lt.1 (key r s hr hs hrs))

omit [FiniteDimensional ℝ E] in
/-- The integral of a test function against the scaled measure is continuous in the scale. -/
theorem continuous_integral_scaled (h : LevyIntegrable ν) (f : E →ᵇ ℝ) :
    Continuous fun r : ℝ => ∫ x, gaussWeight (r • x) * f (r • x) ∂ν := by
  rw [continuous_iff_continuousAt]
  intro r₀
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (1 + (|r₀| + 1) ^ 2) * ‖f‖ * levyWeight x)
    (Eventually.of_forall fun r => (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    (Integrable.const_mul h _) (Eventually.of_forall fun x => ?_)
  · filter_upwards [Metric.ball_mem_nhds r₀ one_pos] with r hr
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (gaussWeight_nonneg _)]
    have h1 : |r| ≤ |r₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hr
      have := abs_sub_abs_le_abs_sub r r₀; linarith
    have h2 : r ^ 2 ≤ (|r₀| + 1) ^ 2 := by
      rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : gaussWeight (r • x) ≤ (1 + (|r₀| + 1) ^ 2) * levyWeight x :=
      (gaussWeight_le_levyWeight _).trans ((levyWeight_smul_le r x).trans
        (mul_le_mul_of_nonneg_right (by linarith) (levyWeight_nonneg _)))
    calc _ ≤ (1 + (|r₀| + 1) ^ 2) * levyWeight x * ‖f‖ :=
          mul_le_mul h3 (f.norm_coe_le_norm _) (norm_nonneg _)
            (mul_nonneg (by positivity) (levyWeight_nonneg _))
      _ = _ := by ring
  · exact Continuous.tendsto (f := fun r : ℝ => gaussWeight (r • x) * f (r • x)) (by fun_prop) r₀

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
theorem natCast_nnreal_smul (n : ℕ) (ν : Measure E) : (n : ℝ≥0) • ν = (n : ℝ≥0∞) • ν := by
  ext s _; simp [ENNReal.smul_def]

/-- **The scaling dichotomy.** A nonzero Lévy measure that has a scale for each `n ≥ 1` is
homogeneous of an index in `(0, 2)`, and the scales are `n^(1/α)`. -/
theorem exists_isHomogeneous (h : LevyIntegrable ν) (h0 : ν {0} = 0) (hν : ν ≠ 0)
    (hs : ∀ n : ℕ, n ≠ 0 → ∃ a : ℝ, 0 < a ∧ ν.map (a • ·) = (n : ℝ≥0) • ν) :
    ∃ α ∈ Ioo (0 : ℝ) 2, IsHomogeneous α ν := by
  choose! a ha hmap using hs
  set G := ∫ x, levyWeight x ∂ν with hG
  have hGpos : 0 < G := h.integral_levyWeight_pos h0 hν
  have hint : ∀ n : ℕ, n ≠ 0 → ∫ x, levyWeight (a n • x) ∂ν = n * G := fun n hn => by
    rw [← integral_levyWeight_map_smul, hmap n hn, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
      NNReal.coe_natCast]
  have hmono : ∀ m n, m ≠ 0 → n ≠ 0 → m < n → a m < a n := by
    intro m n hm hn hmn
    by_contra hcon
    have h1 := integral_mono (h.integrable_levyWeight_smul (a n)) (h.integrable_levyWeight_smul (a m))
      fun x => levyWeight_smul_mono (ha n hn).le (not_lt.1 hcon) x
    rw [hint m hm, hint n hn] at h1
    have h2 : (m : ℝ) < n := Nat.cast_lt.2 hmn
    nlinarith
  have hmul : ∀ m n, m ≠ 0 → n ≠ 0 → a (m * n) = a m * a n := by
    intro m n hm hn
    refine scale_unique h h0 hν (ha _ (mul_ne_zero hm hn)) (mul_pos (ha m hm) (ha n hn)) ?_
    rw [hmap _ (mul_ne_zero hm hn), ← map_smul_map_smul, hmap n hn,
      Measure.map_smul _ (measurable_smul_const _).aemeasurable, hmap m hm, smul_smul]
    push_cast; rw [mul_comm]
  have ha1 : a 1 = 1 := by
    have h1 := hmul 1 1 one_ne_zero one_ne_zero
    have h2 := ha 1 one_ne_zero
    rw [mul_one] at h1
    exact (mul_right_cancel₀ h2.ne' (by rw [one_mul]; exact h1)).symm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set β := Real.log (a 2) / Real.log 2 with hβ
  have hβ0 : 0 < β := div_pos (Real.log_pos (by
    rw [← ha1]; exact hmono 1 2 one_ne_zero two_ne_zero one_lt_two)) hlog2
  have hpow : ∀ n : ℕ, n ≠ 0 → a n = (n : ℝ) ^ β := by
    intro n hn
    have h1 := eq_log_of_mul_add (f := fun n => Real.log (a n))
      (fun m n hm hn => by
        rw [hmul m n hm hn, Real.log_mul (ha m hm).ne' (ha n hn).ne'])
      (fun m n hm hmn => by
        rcases hmn.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact Real.log_le_log (ha m hm) (hmono m n hm (by omega) hlt).le) hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Real.rpow_def_of_pos hn0, ← Real.exp_log (ha n hn)]
    congr 1
    rw [hβ]; field_simp; linarith
  have hβhalf : 1 / 2 < β := by
    by_contra hcon
    refine hν (eq_zero_of_sqrt_scaling h h0 fun n hn s hs hsq => ?_)
    rw [← hint n hn]
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hn)
    refine integral_mono (h.integrable_levyWeight_smul _) (h.integrable_levyWeight_smul _)
      fun x => levyWeight_smul_mono (ha n hn).le ?_ x
    have h1 : s = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
    rw [hpow n hn, h1]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (not_lt.1 hcon)
  -- all positive real scales
  have hrat : ∀ (f : E →ᵇ ℝ) (m n : ℕ), m ≠ 0 → n ≠ 0 →
      ∫ x, gaussWeight ((((m : ℝ) / n) ^ β) • x) * f ((((m : ℝ) / n) ^ β) • x) ∂ν =
        (m : ℝ) / n * ∫ x, gaussWeight x * f x ∂ν := by
    intro f m n hm hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
    have hc : ∀ r : ℝ, ∀ ρ : Measure E, ∫ x, gaussWeight x * f x ∂(ρ.map (r • ·)) =
        ∫ x, gaussWeight (r • x) * f (r • x) ∂ρ := fun r ρ =>
      integral_map (measurable_smul_const r).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))
    have h1 : (n : ℝ≥0) • ν.map ((((m : ℝ) / n) ^ β) • ·) = (m : ℝ≥0) • ν := by
      rw [← Measure.map_smul _ (measurable_smul_const _).aemeasurable, ← hmap n hn, map_smul_map_smul,
        ← hmap m hm, hpow m hm, hpow n hn,
        ← Real.mul_rpow (by positivity) hn0.le, div_mul_cancel₀ _ hn0.ne']
    have h2 := congrArg (fun ρ => ∫ x, gaussWeight x * f x ∂ρ) h1
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hc,
      NNReal.coe_natCast] at h2
    field_simp
    linarith
  have hreal : ∀ (f : E →ᵇ ℝ) (s : ℝ), 0 < s →
      ∫ x, gaussWeight ((s ^ β) • x) * f ((s ^ β) • x) ∂ν = s * ∫ x, gaussWeight x * f x ∂ν := by
    intro f s hs
    let u : ℕ → ℝ := fun k => ((⌊s * k⌋₊ + 1 : ℕ) : ℝ) / k
    have hu : Tendsto u atTop (𝓝 s) := by
      have h1 : Tendsto (fun k : ℕ => (⌊s * k⌋₊ : ℝ) / k + 1 / k) atTop (𝓝 (s + 0)) :=
        ((tendsto_nat_floor_mul_div_atTop hs.le).comp tendsto_natCast_atTop_atTop).add
          tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at h1
      refine h1.congr fun k => ?_
      simp only [u]; push_cast; ring
    have h1 : Tendsto (fun k => ∫ x, gaussWeight ((u k ^ β) • x) * f ((u k ^ β) • x) ∂ν) atTop
        (𝓝 (∫ x, gaussWeight ((s ^ β) • x) * f ((s ^ β) • x) ∂ν)) :=
      ((continuous_integral_scaled h f).tendsto _).comp
        ((Real.continuousAt_rpow_const s β (Or.inl hs.ne')).tendsto.comp hu)
    refine tendsto_nhds_unique h1 ((hu.mul_const _).congr' ?_)
    filter_upwards [eventually_ne_atTop 0] with k hk
    exact (hrat f _ k (Nat.succ_ne_zero _) hk).symm
  refine ⟨1 / β, ⟨by positivity, by rw [div_lt_iff₀ hβ0]; linarith⟩, fun r hr => ?_⟩
  have hrα : 0 < r ^ (1 / β) := Real.rpow_pos_of_pos hr _
  have hfin : LevyIntegrable (ENNReal.ofReal (r ^ (1 / β)) • ν) := by
    have := LevyIntegrable.smul h (r ^ (1 / β)).toNNReal
    exact this
  refine (h.map_smul r).ext_of_gaussWeight hfin (map_smul_singleton_zero hr.ne' h0)
    (by simp [h0]) fun f => ?_
  rw [integral_map (measurable_smul_const r).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), integral_smul_measure,
    ENNReal.toReal_ofReal hrα.le, smul_eq_mul, ← hreal f _ hrα, ← Real.rpow_mul hr.le,
    one_div_mul_cancel hβ0.ne', Real.rpow_one]

end LevyMeasure

/-! ### Characterization of stable laws -/

variable {μ : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E}

/-- For a stable law with a homogeneous Lévy measure the scale of the `n`-fold sum is `n^(1/α)`. -/
theorem HasLevyTriplet.convPow_eq_affineLaw {α : ℝ} (hα : 0 < α) (h : HasLevyTriplet μ b 0 ν)
    (hν : IsHomogeneous α ν) {n : ℕ} (hn : n ≠ 0) :
    ∃ c, InfinitelyDivisible.convPow μ n = InfinitelyDivisible.affineLaw μ ((n : ℝ) ^ (1 / α)) c := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have ha : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos hn0 _
  refine ⟨(n : ℝ) • b - (n : ℝ) ^ (1 / α) • b - scaleDrift ν ((n : ℝ) ^ (1 / α)), ?_⟩
  have h1 := h.convPow n
  have h2 := h.affineLaw ha.ne' ((n : ℝ) • b - (n : ℝ) ^ (1 / α) • b - scaleDrift ν ((n : ℝ) ^ (1 / α)))
  have h3 : ν.map ((n : ℝ) ^ (1 / α) • ·) = (n : ℝ≥0) • ν := by
    rw [hν _ ha, ← Real.rpow_mul hn0.le, one_div_mul_cancel hα.ne', Real.rpow_one,
      ENNReal.ofReal_natCast, natCast_nnreal_smul]
  rw [h3] at h2
  convert h1.measure_eq ?_ using 1
  convert h2 using 1
  · abel
  · ext s t; simp

/-- For a Gaussian law the scale of the `n`-fold sum is `n^(1/2)`. -/
theorem HasLevyTriplet.convPow_gaussian (h : HasLevyTriplet μ b C 0) {n : ℕ} (hn : n ≠ 0) :
    ∃ c, InfinitelyDivisible.convPow μ n = InfinitelyDivisible.affineLaw μ √n c := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have ha : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0
  refine ⟨(n : ℝ) • b - √(n : ℝ) • b, ?_⟩
  have h1 := h.convPow n
  have h2 := h.affineLaw ha.ne' ((n : ℝ) • b - √(n : ℝ) • b)
  refine h1.measure_eq ?_
  convert h2 using 1
  · simp [scaleDrift]
  · rw [Real.sq_sqrt hn0.le]
  · simp

theorem HasLevyTriplet.isStable_of_isHomogeneous {α : ℝ} (hα : 0 < α) (h : HasLevyTriplet μ b 0 ν)
    (hν : IsHomogeneous α ν) : IsStable μ :=
  ⟨h.isProbabilityMeasure, fun _ hn =>
    ⟨_, Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) _,
      h.convPow_eq_affineLaw hα hν hn⟩⟩

theorem HasLevyTriplet.isStable_gaussian (h : HasLevyTriplet μ b C 0) : IsStable μ :=
  ⟨h.isProbabilityMeasure, fun _ hn =>
    ⟨_, Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)), h.convPow_gaussian hn⟩⟩

/-- **The triplet of a stable law**: either there is no jump part, or there is no Gaussian part and
the Lévy measure is homogeneous with an index in `(0, 2)`. -/
theorem IsStable.triplet (h : IsStable μ) (hμ : HasLevyTriplet μ b C ν) :
    ν = 0 ∨ C = 0 ∧ ∃ α ∈ Ioo (0 : ℝ) 2, IsHomogeneous α ν := by
  have hscale : ∀ n : ℕ, n ≠ 0 → ∃ a : ℝ, 0 < a ∧ (n : ℝ) • C = a ^ 2 • C ∧
      ν.map (a • ·) = (n : ℝ≥0) • ν := fun n hn => by
    obtain ⟨a, ha, c, hc⟩ := h.exists_affine n hn
    obtain ⟨-, h2, h3⟩ := (hμ.convPow n).unique (hc ▸ hμ.affineLaw ha.ne' c)
    exact ⟨a, ha, h2, h3.symm⟩
  by_cases hC : C = 0
  · by_cases hν : ν = 0
    · exact Or.inl hν
    · exact Or.inr ⟨hC, exists_isHomogeneous hμ.levyIntegrable hμ.singleton_zero hν fun n hn => by
        obtain ⟨a, ha, -, h3⟩ := hscale n hn
        exact ⟨a, ha, h3⟩⟩
  · obtain ⟨t, ht⟩ : ∃ t, C t t ≠ 0 := by
      by_contra hcon; push Not at hcon
      exact hC (hμ.toIsLevyPair.eq_zero_of_diag hcon)
    refine Or.inl (eq_zero_of_sqrt_scaling hμ.levyIntegrable hμ.singleton_zero
      fun n hn s hs hsq => ?_)
    obtain ⟨a, ha, h2, h3⟩ := hscale n hn
    have h4 := congrArg (fun D : E →L[ℝ] E →L[ℝ] ℝ => D t t) h2
    simp only [smul_apply, smul_eq_mul] at h4
    have h5 : a = s := by
      have : a ^ 2 = s ^ 2 := by rw [hsq]; exact (mul_right_cancel₀ ht h4).symm
      exact (pow_left_inj₀ ha.le hs.le two_ne_zero).1 this
    rw [← h5, ← integral_levyWeight_map_smul, h3, integral_smul_nnreal_measure]
    simp [NNReal.smul_def]

/-- **Characterization of stable laws.** -/
theorem isStable_iff : IsStable μ ↔ ∃ b C ν, HasLevyTriplet μ b C ν ∧
    (ν = 0 ∨ C = 0 ∧ ∃ α ∈ Ioo (0 : ℝ) 2, IsHomogeneous α ν) := by
  constructor
  · intro h
    obtain ⟨b, C, ν, hμ⟩ := isInfinitelyDivisible_iff.1 h.isInfinitelyDivisible
    exact ⟨b, C, ν, hμ, h.triplet hμ⟩
  · rintro ⟨b, C, ν, hμ, rfl | ⟨rfl, α, hα, hν⟩⟩
    · exact hμ.isStable_gaussian
    · exact hμ.isStable_of_isHomogeneous hα.1 hν

end InfinitelyDivisible
