/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.NormalReal

/-!
# Normal, degenerate, and Poisson limits

Consequences of the general limit theorem for null arrays of independent variables.

* `tendsto_prod_charFun_gaussian_iff`, `levyMeasure_eq_zero_iff`: a limit is Gaussian iff
  `∑ P(‖X‖ > ε) → 0` for every `ε`;
* `lindeberg_feller`: for centered variables with converging covariances, asymptotic normality is
  equivalent to Lindeberg's condition (Lindeberg, Feller);
* `lindeberg`, `lindeberg_sum`: Lindeberg's theorem, without assuming that the array is null, for
  laws and for random vectors;
* `tendsto_prod_charFun_dirac_iff`: the law of large numbers for arrays.

See Gnedenko and Kolmogorov (1968), §§21, 22, 26, and 27.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {ι J : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Tails of row sums -/

section Tails

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem tendstoAwayFromZero_zero_iff {κ : ι → Measure E} [∀ n, IsFiniteMeasure (κ n)] :
    TendstoAwayFromZero κ l 0 ↔ ∀ ε > 0, Tendsto (fun n => normTailMass (κ n) ε) l (𝓝 0) := by
  refine ⟨fun h ε hε => ?_, tendstoAwayFromZero_zero_of_normTailMass⟩
  have h0 : normTailMass (0 : Measure E) = fun _ => 0 := by funext r; simp [normTailMass]
  have := h.tendsto_normTailMass (fun n => finiteTails_of_isFiniteMeasure _)
    (finiteTails_of_isFiniteMeasure 0) hε (by rw [h0]; exact continuousAt_const)
  simpa [h0] using this

variable {μ : ι → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)] {s : ι → Finset J}
  {a : ι → E} {Q : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem tendstoAwayFromZero_rowSum_zero_iff : TendstoAwayFromZero (fun n => ∑ j ∈ s n, μ n j) l 0 ↔
    ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, normTailMass (μ n j) ε) l (𝓝 0) := by
  rw [tendstoAwayFromZero_zero_iff]
  simp only [normTailMass_rowSum]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If large values become unlikely for the whole row, then the array is null. -/
theorem isNullArray_of_tail
    (h : ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, normTailMass (μ n j) ε) l (𝓝 0)) : IsNullArray μ s l := by
  intro ε hε
  filter_upwards [(h (ε / 2) (by positivity)).eventually_le_const hε] with n hn j hj
  refine le_trans (measureReal_mono fun x (hx : ε ≤ ‖x‖) => ?_) ((Finset.single_le_sum
    (f := fun j => normTailMass (μ n j) (ε / 2)) (fun j _ => measureReal_nonneg) hj).trans hn)
  exact (half_lt_self hε).trans_le hx

/-- **Normal limits of null arrays.** -/
theorem tendsto_prod_charFun_gaussian_iff [l.IsCountablyGenerated] (hnull : IsNullArray μ s l)
    (hQ : HasLevyTriplet Q b C 0) :
    (∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I))) l
      (𝓝 (charFun Q t))) ↔
    (∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, normTailMass (μ n j) ε) l (𝓝 0)) ∧
      (∀ t, Tendsto (fun n => ∑ j ∈ s n, clippedVarianceAlong (μ n j) t) l (𝓝 (C t t))) ∧
      Tendsto (fun n => ∑ j ∈ s n, clippedMean (μ n j) - a n) l (𝓝 b) := by
  rw [tendsto_prod_charFun_iff hnull hQ]
  constructor
  · intro h
    exact ⟨tendstoAwayFromZero_rowSum_zero_iff.1 h.away, fun t => by simpa only [modifiedCovariance_zero, clippedVarianceAlong] using h.cov t,
      h.drift⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h3, fun t => by simpa only [modifiedCovariance_zero, clippedVarianceAlong] using h2 t, tendstoAwayFromZero_rowSum_zero_iff.2 h1⟩

/-- **A limit of a null array is Gaussian iff no single variable matters.** -/
theorem levyMeasure_eq_zero_iff [l.NeBot] [l.IsCountablyGenerated] (hnull : IsNullArray μ s l)
    (hQ : HasLevyTriplet Q b C ν)
    (h : ∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I))) l
      (𝓝 (charFun Q t))) :
    ν = 0 ↔ ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, normTailMass (μ n j) ε) l (𝓝 0) := by
  have haway := ((tendsto_prod_charFun_iff hnull hQ).1 h).away
  rw [← tendstoAwayFromZero_rowSum_zero_iff]
  refine ⟨fun h0 => h0 ▸ haway, fun h0 => ?_⟩
  have hfin := hQ.levyIntegrable.finiteTails
  have htail : ∀ k : ℕ, ν {x | 1 / ((k : ℝ) + 1) < ‖x‖} = 0 := fun k => by
    set r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by positivity
    have h1 := tendsto_nhds_unique (haway.tendsto_ramp (half_pos hr) (half_lt_self hr))
      (h0.tendsto_ramp (half_pos hr) (half_lt_self hr))
    rw [integral_zero_measure] at h1
    have h2 := le_integral_ramp hfin (half_pos hr) (half_lt_self hr)
    rw [h1] at h2
    exact (measureReal_eq_zero_iff (hfin r hr)).1 (le_antisymm h2 measureReal_nonneg)
  refine Measure.measure_univ_eq_zero.1 (measure_mono_null (t := {0} ∪ ⋃ k : ℕ,
    {x : E | 1 / ((k : ℝ) + 1) < ‖x‖}) (fun x _ => ?_)
    (measure_union_null hQ.singleton_zero (measure_iUnion_null htail)))
  rcases eq_or_ne x 0 with rfl | hx
  · exact Or.inl rfl
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
    exact Or.inr (mem_iUnion.2 ⟨k, hk⟩)

theorem clippedVarianceAlong_le (κ : Measure E) [IsProbabilityMeasure κ] (t : E) :
    clippedVarianceAlong κ t ≤ ‖t‖ ^ 2 * clippedVariance κ := by
  have h1 : clippedVarianceAlong κ t = ∫ x, ⟪radialClip x - clippedMean κ, t⟫ ^ 2 ∂κ := by
    rw [clippedVarianceAlong, variance_eq_integral (by fun_prop), ← inner_clippedMean]
    simp only [inner_sub_left]
  have hi : Integrable (fun x : E => ‖radialClip x - clippedMean κ‖ ^ 2) κ :=
    integrable_of_continuous_bounded κ (c := (1 + ‖clippedMean κ‖) ^ 2) (by fun_prop) fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add_left (norm_radialClip_le_one x) _)) 2
  rw [h1, clippedVariance_eq_integral, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hi.const_mul _)
    (ae_of_all _ fun x => ?_)
  simp only
  rw [← sq_abs, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- **The law of large numbers for null arrays.** -/
theorem tendsto_prod_charFun_dirac_iff [l.IsCountablyGenerated] (hnull : IsNullArray μ s l) :
    (∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) * exp (-(⟪a n, t⟫ * I))) l
      (𝓝 (charFun (Measure.dirac b) t))) ↔
    (∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, normTailMass (μ n j) ε) l (𝓝 0)) ∧
      Tendsto (fun n => ∑ j ∈ s n, clippedVariance (μ n j)) l (𝓝 0) ∧
      Tendsto (fun n => ∑ j ∈ s n, clippedMean (μ n j) - a n) l (𝓝 b) := by
  rw [tendsto_prod_charFun_gaussian_iff hnull (hasLevyTriplet_dirac b)]
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun h => ?_, fun h t => ?_⟩
  · simp only [clippedVariance_eq_sum]
    simp_rw [Finset.sum_comm (s := s _)]
    have := tendsto_finsetSum Finset.univ fun i _ => h (stdOrthonormalBasis ℝ E i)
    simpa using this
  · refine squeeze_zero (fun n => Finset.sum_nonneg fun j _ => variance_nonneg _ _) (fun n =>
      (Finset.sum_le_sum fun j _ => clippedVarianceAlong_le (μ n j) t).trans_eq (Finset.mul_sum _ _ _).symm) ?_
    simpa using h.const_mul (‖t‖ ^ 2)

end Tails

/-! ### The Lindeberg–Feller theorem -/

section Lindeberg

variable {κ : Measure E} [IsProbabilityMeasure κ]

/-- The second moment beyond the level `ε`. -/
noncomputable def lindebergTerm (κ : Measure E) (ε : ℝ) : ℝ := ∫ x in {x | ε < ‖x‖}, ‖x‖ ^ 2 ∂κ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem lindebergTerm_nonneg (κ : Measure E) (ε : ℝ) : 0 ≤ lindebergTerm κ ε :=
  integral_nonneg fun _ => by positivity

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem sq_mul_normTailMass_le (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ) {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * normTailMass κ ε ≤ lindebergTerm κ ε := by
  rw [normTailMass, mul_comm, ← smul_eq_mul, ← setIntegral_const, lindebergTerm]
  refine setIntegral_mono_on (integrableOn_const (by simp)) h2.integrableOn (measurableSet_norm_gt ε)
    fun x hx => ?_
  exact pow_le_pow_left₀ hε.le (le_of_lt hx) 2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_levyWeight' (κ : Measure E) [IsProbabilityMeasure κ] : Integrable levyWeight κ :=
  levyIntegrable_of_isFiniteMeasure κ

omit [InnerProductSpace ℝ E] [IsProbabilityMeasure κ] in
/-- The part of the second moment removed by truncation is at most the second moment beyond one. -/
theorem integral_excess_le (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ) :
    ∫ x, (‖x‖ ^ 2 - levyWeight x) ∂κ ≤ lindebergTerm κ 1 := by
  rw [lindebergTerm, ← integral_indicator (measurableSet_norm_gt 1)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sub_nonneg.2 (min_le_right _ _))
    (h2.indicator (measurableSet_norm_gt 1)) (ae_of_all _ fun x => ?_)
  by_cases hx : 1 < ‖x‖
  · rw [indicator_of_mem (by exact hx)]
    linarith [levyWeight_nonneg x]
  · rw [indicator_of_notMem (by exact hx)]
    simp only
    rw [levyWeight_of_norm_le (not_lt.1 hx), sub_self]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Beyond `ε` the second moment is controlled by the part removed by truncation and the tail. -/
theorem lindebergTerm_le (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ) (ε : ℝ) :
    lindebergTerm κ ε ≤ 4 / 3 * ∫ x, (‖x‖ ^ 2 - levyWeight x) ∂κ + 4 * normTailMass κ ε := by
  have hm := measurableSet_norm_gt (E := E) ε
  have hi : Integrable (fun x : E => ‖x‖ ^ 2 - levyWeight x) κ := h2.sub (integrable_levyWeight' κ)
  have hi4 : Integrable (indicator {x : E | ε < ‖x‖} fun _ => (4 : ℝ)) κ :=
    (integrable_const _).indicator hm
  have h3 : ∫ x, indicator {x : E | ε < ‖x‖} (fun _ => (4 : ℝ)) x ∂κ = 4 * normTailMass κ ε := by
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_comm]; rfl
  rw [lindebergTerm, ← integral_indicator hm, ← integral_const_mul, ← h3,
    ← integral_add (hi.const_mul _) hi4]
  refine integral_mono (h2.indicator hm) ((hi.const_mul _).add hi4) fun x => ?_
  have h0 : 0 ≤ ‖x‖ ^ 2 - levyWeight x := sub_nonneg.2 (min_le_right _ _)
  beta_reduce
  by_cases hx : ε < ‖x‖
  · rw [indicator_of_mem (by exact hx), indicator_of_mem (by exact hx)]
    rcases le_or_gt ‖x‖ 2 with h | h
    · nlinarith [norm_nonneg x]
    · rw [levyWeight_of_one_le (by linarith)]
      nlinarith
  · rw [indicator_of_notMem (by exact hx), indicator_of_notMem (by exact hx)]
    linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_radialClip_sq_excess (x t : E) :
    0 ≤ ⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2 ∧
      ⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2 ≤ ‖t‖ ^ 2 * (‖x‖ ^ 2 - levyWeight x) := by
  set m := (max 1 ‖x‖)⁻¹
  have hm0 : 0 ≤ m := inv_nonneg.2 (max_norm_pos x).le
  have hm1 : m ^ 2 ≤ 1 := pow_le_one₀ hm0 (inv_le_one_of_one_le₀ (one_le_max_norm x))
  have h1 : ⟪radialClip x, t⟫ = m * ⟪x, t⟫ := by rw [radialClip, real_inner_smul_left]
  have h2 : levyWeight x = m ^ 2 * ‖x‖ ^ 2 := by rw [← norm_radialClip_sq, norm_radialClip, mul_pow]
  have h3 : ⟪x, t⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖t‖ ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rw [h1, h2, mul_pow]
  constructor
  · nlinarith [sq_nonneg ⟪x, t⟫]
  · nlinarith [sq_nonneg ⟪x, t⟫]

/-- For a centered variable the truncated mean is small. -/
theorem norm_clippedMean_le_lindebergTerm (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ)
    (h1 : Integrable (fun x : E => x) κ) (h0 : ∫ x, x ∂κ = 0) :
    ‖clippedMean κ‖ ≤ lindebergTerm κ 1 := by
  have h3 : clippedMean κ = ∫ x, (radialClip x - x) ∂κ := by
    rw [integral_sub (integrable_radialClip' κ) h1, h0, sub_zero]; rfl
  rw [h3, lindebergTerm, ← integral_indicator (measurableSet_norm_gt 1)]
  refine norm_integral_le_of_norm_le (h2.indicator (measurableSet_norm_gt 1)) (ae_of_all _ fun x => ?_)
  by_cases hx : 1 < ‖x‖
  · rw [indicator_of_mem (by exact hx)]
    have h4 : radialClip x - x = -((1 - ‖x‖⁻¹) • x) := by
      rw [radialClip, max_eq_right hx.le, sub_smul, one_smul, neg_sub]
    have h5 : ‖x‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
    have h6 : 0 < ‖x‖⁻¹ := by positivity
    rw [h4, norm_neg, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  · rw [indicator_of_notMem (by exact hx), radialClip_of_norm_le (not_lt.1 hx), sub_self, norm_zero]

omit [IsProbabilityMeasure κ] in
theorem integrable_inner_sq (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ) (t : E) :
    Integrable (fun x : E => ⟪x, t⟫ ^ 2) κ :=
  (h2.mul_const (‖t‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2)

/-- The covariance of a centered variable and that of the truncated variable. -/
theorem abs_clippedVarianceAlong_sub_le (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ)
    (h1 : Integrable (fun x : E => x) κ) (h0 : ∫ x, x ∂κ = 0) (t : E) :
    |∫ x, ⟪x, t⟫ ^ 2 ∂κ - clippedVarianceAlong κ t| ≤ 2 * ‖t‖ ^ 2 * lindebergTerm κ 1 := by
  have i1 := integrable_inner_sq h2 t
  have i2 := (memLp_inner_radialClip κ t).integrable_sq
  have h3 : clippedVarianceAlong κ t = ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂κ - ⟪clippedMean κ, t⟫ ^ 2 := by
    rw [clippedVarianceAlong, variance_eq_sub (memLp_inner_radialClip κ _), inner_clippedMean]; rfl
  have h4 : ∫ x, ⟪x, t⟫ ^ 2 ∂κ - ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂κ =
      ∫ x, (⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2) ∂κ := (integral_sub i1 i2).symm
  have h5 : ∫ x, (⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2) ∂κ ≤ ‖t‖ ^ 2 * lindebergTerm κ 1 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_excess_le h2) (by positivity))
    rw [← integral_const_mul]
    exact integral_mono (i1.sub i2) ((h2.sub (integrable_levyWeight' κ)).const_mul _) fun x =>
      (inner_radialClip_sq_excess x t).2
  have h6 : 0 ≤ ∫ x, (⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2) ∂κ :=
    integral_nonneg fun x => (inner_radialClip_sq_excess x t).1
  have h7 : ⟪clippedMean κ, t⟫ ^ 2 ≤ ‖t‖ ^ 2 * lindebergTerm κ 1 := by
    have h8 : ‖clippedMean κ‖ ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (μ := κ) (ae_of_all _ norm_radialClip_le_one)
      simpa [clippedMean] using this
    have h9 := norm_clippedMean_le_lindebergTerm h2 h1 h0
    calc ⟪clippedMean κ, t⟫ ^ 2 ≤ (‖clippedMean κ‖ * ‖t‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖t‖ ^ 2 * (‖clippedMean κ‖ * ‖clippedMean κ‖) := by ring
      _ ≤ ‖t‖ ^ 2 * (1 * lindebergTerm κ 1) := by gcongr
      _ = _ := by rw [one_mul]
  rw [h3, abs_le]
  constructor <;> nlinarith [sq_nonneg ⟪clippedMean κ, t⟫, lindebergTerm_nonneg κ 1]

variable {μ : ι → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)] {s : ι → Finset J}
  {Q : Measure E} {C : E →L[ℝ] E →L[ℝ] ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Lindeberg's condition makes large values unlikely. -/
theorem tendsto_tail_of_lindeberg (h2 : ∀ n, ∀ j ∈ s n, Integrable (fun x : E => ‖x‖ ^ 2) (μ n j))
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, lindebergTerm (μ n j) ε) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, normTailMass (μ n j) ε) l (𝓝 0) := by
  intro ε hε
  refine squeeze_zero (g := fun n => (ε ^ 2)⁻¹ * ∑ j ∈ s n, lindebergTerm (μ n j) ε)
    (fun n => Finset.sum_nonneg fun j _ => measureReal_nonneg) (fun n => ?_) (by
      simpa using (hL ε hε).const_mul (ε ^ 2)⁻¹)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [le_inv_mul_iff₀ (by positivity)]
  exact sq_mul_normTailMass_le (h2 n j hj) hε

/-- **The Lindeberg–Feller theorem** in finite dimensions. For a null array of centered variables
whose covariances have sums converging to `C`, the sums are asymptotically normal iff Lindeberg's
condition holds. -/
theorem lindeberg_feller [l.IsCountablyGenerated] (hnull : IsNullArray μ s l)
    (h2 : ∀ n, ∀ j ∈ s n, Integrable (fun x : E => ‖x‖ ^ 2) (μ n j))
    (h1 : ∀ n, ∀ j ∈ s n, Integrable (fun x : E => x) (μ n j))
    (h0 : ∀ n, ∀ j ∈ s n, ∫ x, x ∂(μ n j) = 0)
    (hC : ∀ t, Tendsto (fun n => ∑ j ∈ s n, ∫ x, ⟪x, t⟫ ^ 2 ∂(μ n j)) l (𝓝 (C t t)))
    (hQ : HasLevyTriplet Q 0 C 0) :
    (∀ t, Tendsto (fun n => ∏ j ∈ s n, charFun (μ n j) t) l (𝓝 (charFun Q t))) ↔
      ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, lindebergTerm (μ n j) ε) l (𝓝 0) := by
  have h3 := tendsto_prod_charFun_gaussian_iff (a := fun _ => (0 : E)) hnull hQ
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    sub_zero] at h3
  rw [h3]
  constructor
  · rintro ⟨htail, hvar, -⟩
    -- the truncated second moments have the same limit as the second moments
    have e1 : ∀ n, ∀ j ∈ s n, ∑ i, ∫ x, ⟪x, stdOrthonormalBasis ℝ E i⟫ ^ 2 ∂(μ n j) =
        ∫ x, ‖x‖ ^ 2 ∂(μ n j) := fun n j hj => by
      rw [← integral_finsetSum _ fun i _ => integrable_inner_sq (h2 n j hj) _]
      simp only [(stdOrthonormalBasis ℝ E).sum_sq_inner_left]
    have hlim := tendsto_finsetSum Finset.univ fun i _ =>
      (hC (stdOrthonormalBasis ℝ E i)).sub (hvar (stdOrthonormalBasis ℝ E i))
    simp only [sub_self, Finset.sum_const_zero, Finset.sum_sub_distrib] at hlim
    simp_rw [Finset.sum_comm (s := Finset.univ), ← clippedVariance_eq_sum] at hlim
    have hexc : Tendsto (fun n => ∑ j ∈ s n, ∫ x, (‖x‖ ^ 2 - levyWeight x) ∂(μ n j)) l (𝓝 0) := by
      refine squeeze_zero (fun n => Finset.sum_nonneg fun j _ => integral_nonneg fun x =>
        sub_nonneg.2 (min_le_right _ _)) (fun n => ?_) hlim
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [e1 n j hj, integral_sub (h2 n j hj) (integrable_levyWeight' _), clippedVariance]
      simp only [norm_radialClip_sq]
      linarith [sq_nonneg ‖clippedMean (μ n j)‖]
    intro ε hε
    refine squeeze_zero (fun n => Finset.sum_nonneg fun j _ => lindebergTerm_nonneg _ _)
      (fun n => (Finset.sum_le_sum fun j hj => lindebergTerm_le (h2 n j hj) ε).trans_eq ?_)
      (by simpa using (hexc.const_mul (4 / 3)).add ((htail ε hε).const_mul 4))
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  · intro hL
    refine ⟨tendsto_tail_of_lindeberg h2 hL, fun t => ?_, ?_⟩
    · have h4 : Tendsto (fun n => ∑ j ∈ s n, (∫ x, ⟪x, t⟫ ^ 2 ∂(μ n j) - clippedVarianceAlong (μ n j) t)) l
          (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n => 2 * ‖t‖ ^ 2 * ∑ j ∈ s n, lindebergTerm (μ n j) 1)
          (fun n => ?_) (by simpa using (hL 1 one_pos).const_mul (2 * ‖t‖ ^ 2))
        rw [Finset.mul_sum]
        exact norm_sum_le_of_le _ fun j hj => abs_clippedVarianceAlong_sub_le (h2 n j hj) (h1 n j hj) (h0 n j hj) t
      have h5 := (hC t).sub h4
      simpa [Finset.sum_sub_distrib] using h5
    · refine squeeze_zero_norm (fun n => ?_) (hL 1 one_pos)
      exact norm_sum_le_of_le _ fun j hj =>
        norm_clippedMean_le_lindebergTerm (h2 n j hj) (h1 n j hj) (h0 n j hj)

/-- **Lindeberg's theorem** in finite dimensions. Lindeberg's condition implies that the array is
null, so that this need not be assumed. -/
theorem lindeberg [l.IsCountablyGenerated]
    (h2 : ∀ n, ∀ j ∈ s n, Integrable (fun x : E => ‖x‖ ^ 2) (μ n j))
    (h0 : ∀ n, ∀ j ∈ s n, ∫ x, x ∂(μ n j) = 0)
    (hC : ∀ t, Tendsto (fun n => ∑ j ∈ s n, ∫ x, ⟪x, t⟫ ^ 2 ∂(μ n j)) l (𝓝 (C t t)))
    (hQ : HasLevyTriplet Q 0 C 0)
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, lindebergTerm (μ n j) ε) l (𝓝 0)) (t : E) :
    Tendsto (fun n => ∏ j ∈ s n, charFun (μ n j) t) l (𝓝 (charFun Q t)) :=
  (lindeberg_feller (isNullArray_of_tail (tendsto_tail_of_lindeberg h2 hL)) h2
    (fun n j hj => ((memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
      (h2 n j hj)).integrable one_le_two) h0 hC hQ).2 hL t

/-- **Lindeberg's theorem** for rows of independent random vectors. The limit law is Gaussian with
covariance form `C`. -/
theorem lindeberg_sum [l.IsCountablyGenerated] {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, J → Ω n → E}
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → E}
    (hX : ∀ n j, AEMeasurable (X n j) (P n)) (hind : ∀ n, iIndepFun ((s n).restrict (X n)) (P n))
    (h2 : ∀ n, ∀ j ∈ s n, MemLp (X n j) 2 (P n)) (h0 : ∀ n, ∀ j ∈ s n, ∫ ω, X n j ω ∂(P n) = 0)
    (hC : ∀ t, Tendsto (fun n => ∑ j ∈ s n, ∫ ω, ⟪X n j ω, t⟫ ^ 2 ∂(P n)) l (𝓝 (C t t)))
    (hZm : AEMeasurable Z P') (hZ : HasLevyTriplet (P'.map Z) 0 C 0)
    (hL : ∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂(P n)) l
      (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ j ∈ s n, X n j ω) l Z P P' := by
  have hprob : ∀ n j, IsProbabilityMeasure ((P n).map (X n j)) := fun n j =>
    (Measure.isProbabilityMeasure_map_iff (hX n j)).2 inferInstance
  have h3 := tendstoInDistribution_sum_iff_prod (l := l) (a := fun _ => (0 : E))
    (fun n j _ => hX n j) hind hZm
  simp only [sub_zero, inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one] at h3
  refine h3.2 (lindeberg (l := l) (fun n j hj => ?_) (fun n j hj => ?_) (fun t => ?_) hZ fun ε hε => ?_)
  · rw [integrable_map_measure (by fun_prop) (hX n j)]
    exact (memLp_two_iff_integrable_sq_norm (hX n j).aestronglyMeasurable).1 (h2 n j hj)
  · rw [integral_map (hX n j) (by fun_prop)]
    exact h0 n j hj
  · refine (hC t).congr fun n => Finset.sum_congr rfl fun j _ => ?_
    rw [integral_map (hX n j) (by fun_prop)]
  · refine (hL ε hε).congr fun n => Finset.sum_congr rfl fun j _ => ?_
    rw [lindebergTerm, setIntegral_map (measurableSet_norm_gt ε) (by fun_prop) (hX n j)]
    rfl

end Lindeberg

end InfinitelyDivisible
