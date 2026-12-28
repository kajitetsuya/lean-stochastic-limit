/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Inversion
import InfinitelyDivisible.Domination

/-!
# Local limit theorems for densities

Let `P` be attracted to a full stable law `Q`. If the characteristic function of `P` has an
integrable power, or equivalently if some convolution power of `P` has a bounded density, then the
densities of the normalized sums converge uniformly to the density of `Q`. The Gaussian limit is
included, also with infinite variance. See Gnedenko and Kolmogorov (1968), §§46 and 50, for the
line.
-/

open MeasureTheory Filter Set Module Bornology
open scoped Topology RealInnerProductSpace ENNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Characteristic functions at infinity -/

/-- **Riemann–Lebesgue lemma** for characteristic functions. -/
theorem tendsto_charFun_cocompact {μ : Measure E} [IsFiniteMeasure μ] (hμ : μ ≪ volume) :
    Tendsto (charFun μ) (cocompact E) (𝓝 0) := by
  have h := tendsto_integral_exp_inner_smul_cocompact
    (fun x : E => ((μ.rnDeriv volume x).toReal : ℂ))
  have hc : (-(2 * Real.pi)⁻¹ : ℝ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 := h.comp (Homeomorph.smulOfNeZero _ hc).isClosedEmbedding.tendsto_cocompact
  refine h2.congr fun t => ?_
  rw [charFun_apply, ← integral_rnDeriv_smul hμ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Homeomorph.smulOfNeZero_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    Complex.real_smul, inner_smul_right]
  rw [mul_comm]
  congr 3
  push_cast
  field_simp

/-- **Cramér's condition**: the characteristic function stays away from the unit circle at
infinity. -/
def CramerCondition (μ : Measure E) : Prop :=
  ∃ κ < 1, ∀ᶠ t in cocompact E, ‖charFun μ t‖ ≤ κ

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem CramerCondition.of_tendsto {μ : Measure E} (h : Tendsto (charFun μ) (cocompact E) (𝓝 0)) :
    CramerCondition μ :=
  ⟨1 / 2, by norm_num, ((tendsto_zero_iff_norm_tendsto_zero.1 h).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ => le_of_lt⟩

/-- Under Cramér's condition the characteristic function stays away from the unit circle outside
every neighborhood of the origin. -/
theorem CramerCondition.exists_bound {μ : Measure E} [IsProbabilityMeasure μ]
    (h : CramerCondition μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ, 0 < κ ∧ κ < 1 ∧ ∀ t : E, ε ≤ ‖t‖ → ‖charFun μ t‖ ≤ κ := by
  obtain ⟨κ, hκ, hev⟩ := h
  have hlt : ∀ t : E, t ≠ 0 → ‖charFun μ t‖ < 1 := fun t ht => by
    refine lt_of_le_of_ne (norm_charFun_le_one t) fun h1 => ?_
    have hmem : ∀ k : ℕ, k • t ∈ charFunNormOneSubgroup μ := fun k =>
      AddSubgroup.nsmul_mem _ (show ‖charFun μ t‖ = 1 from h1) k
    have hinf : Tendsto (fun k : ℕ => k • t) atTop (cocompact E) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      have : (fun k : ℕ => ‖k • t‖) = fun k : ℕ => (k : ℝ) * ‖t‖ := by
        ext k; rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
      rw [this]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const (norm_pos_iff.2 ht)
    obtain ⟨k, hk⟩ := (hinf.eventually hev).exists
    have : ‖charFun μ (k • t)‖ = 1 := hmem k
    linarith
  obtain ⟨S, hS, hSκ⟩ := mem_cocompact.1 hev
  have hK : IsCompact (S ∩ {t : E | ε ≤ ‖t‖}) :=
    hS.inter_right (isClosed_le continuous_const continuous_norm)
  rcases (S ∩ {t : E | ε ≤ ‖t‖}).eq_empty_or_nonempty with he | hne
  · refine ⟨max κ (1 / 2), by positivity, max_lt hκ (by norm_num), fun t ht => ?_⟩
    refine le_max_of_le_left (hSκ fun htS => ?_)
    have : t ∈ S ∩ {t : E | ε ≤ ‖t‖} := ⟨htS, ht⟩
    rwa [he] at this
  · obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_charFun (μ := μ)).norm.continuousOn
    have ht0 : t₀ ≠ 0 := norm_pos_iff.1 (hε.trans_le ht₀.2)
    refine ⟨max (max κ (1 / 2)) ‖charFun μ t₀‖, by positivity,
      max_lt (max_lt hκ (by norm_num)) (hlt _ ht0), fun t ht => ?_⟩
    by_cases htS : t ∈ S
    · exact le_max_of_le_right (hmax ⟨htS, ht⟩)
    · exact le_max_of_le_left (le_max_of_le_left (hSκ htS))

/-! ### Scales -/

/-- Norming constants with ratios tending to one decrease more slowly than any geometric
sequence. -/
theorem tendsto_inv_pow_mul_geometric {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hratio : Tendsto (fun n => r (n + 1) / r n) atTop (𝓝 1)) (d : ℕ) {κ : ℝ} (hκ : 0 ≤ κ)
    (hκ1 : κ < 1) : Tendsto (fun n => (r n ^ d)⁻¹ * κ ^ n) atTop (𝓝 0) := by
  rcases hκ.eq_or_lt with rfl | hκ
  · refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    simp [zero_pow hn.ne']
  refine (summable_of_ratio_test_tendsto_lt_one hκ1
    (Eventually.of_forall fun n => ?_) ?_).tendsto_atTop_zero
  · have := hr n; positivity
  · have h1 := ((hratio.inv₀ one_ne_zero).pow d).mul_const κ
    rw [inv_one, one_pow, one_mul] at h1
    refine h1.congr fun n => ?_
    have h2 := hr n
    have h3 := hr (n + 1)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    rw [inv_div, div_pow, pow_succ κ]
    field_simp

/-! ### Convergence of the characteristic functions in mean -/

variable {P Q : Measure E} [IsProbabilityMeasure P] {r : ℕ → ℝ} {c : ℕ → E}

/-- A full stable law has an integrable characteristic function. -/
theorem AttractedTo.integrable_charFun [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) : Integrable (charFun Q) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨ε, hε, K, hK, N, hN⟩ := h.exists_domination hr hQ hf (finrank ℝ E + 1) (by positivity)
  have hint : Integrable fun u : E => K * (1 + ‖u‖) ^ (-(finrank ℝ E + 1 : ℝ)) :=
    (integrable_one_add_norm (by linarith)).const_mul K
  refine hint.mono' continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  have h1 : Tendsto (fun n => ‖charFun P (r n • u)‖ ^ n) atTop (𝓝 ‖charFun Q u‖) :=
    h.tendsto_norm_pow tendsto_id tendsto_const_nhds
  refine le_of_tendsto h1 ?_
  have h2 : Tendsto (fun n => ‖r n • u‖) atTop (𝓝 0) := by
    simpa using ((h.tendsto_zero hf.isNondegenerate hr).smul_const u).norm
  filter_upwards [eventually_ge_atTop N, h2.eventually_lt_const hε] with n hn hn'
  exact hN n hn u hn'.le

omit [IsProbabilityMeasure P] [FiniteDimensional ℝ E] in
/-- A stable law attracts itself. -/
theorem IsStable.exists_attractedTo_self (hQ : IsStable Q) :
    ∃ (r : ℕ → ℝ) (c : ℕ → E), (∀ n, 0 < r n) ∧ AttractedTo Q Q r c := by
  have := hQ.isProbabilityMeasure
  have h : ∀ n : ℕ, ∃ a : ℝ, 0 < a ∧ ∃ c : E, n ≠ 0 → affineLaw (convPow Q n) a c = Q := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨1, one_pos, 0, fun h => absurd rfl h⟩
    obtain ⟨a, ha, c, hc⟩ := hQ.exists_affine n hn
    refine ⟨a⁻¹, inv_pos.2 ha, -(a⁻¹ • c), fun _ => ?_⟩
    rw [hc, affineLaw_affineLaw, inv_mul_cancel₀ ha.ne', add_neg_cancel, affineLaw_one_zero]
  choose r hr c hc using h
  refine ⟨r, c, hr, fun t => tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [hc n hn]

theorem IsStable.integrable_charFun [Nontrivial E] (hQ : IsStable Q) (hf : IsFull Q) :
    Integrable (charFun Q) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨r, c, hr, h⟩ := hQ.exists_attractedTo_self
  exact h.integrable_charFun hr hQ hf

/-- The characteristic functions of the normalized sums, cut off at `‖r n • u‖ ≤ ε`, converge in
mean to the limit. -/
theorem AttractedTo.exists_tendsto_integral_indicator [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → Tendsto (fun n => ∫ u, ‖indicator {u : E | ‖r n • u‖ ≤ ε}
      (charFun (affineLaw (convPow P n) (r n) (c n))) u - charFun Q u‖) atTop (𝓝 0) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨ε₀, hε₀, K, hK, N, hN⟩ := h.exists_domination hr hQ hf (finrank ℝ E + 1) (by positivity)
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  have hint : Integrable fun u : E => K * (1 + ‖u‖) ^ (-(finrank ℝ E + 1 : ℝ)) :=
    (integrable_one_add_norm (by linarith)).const_mul K
  have hSm : ∀ n, MeasurableSet {u : E | ‖r n • u‖ ≤ ε} := fun n =>
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hzero : (0 : ℝ) = ∫ _ : E, (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => K * (1 + ‖u‖) ^ (-(finrank ℝ E + 1 : ℝ)) + ‖charFun Q u‖) ?_ ?_
    (hint.add (h.integrable_charFun hr hQ hf).norm) ?_
  · exact Eventually.of_forall fun n => ((continuous_charFun.aestronglyMeasurable.indicator
      (hSm n)).sub continuous_charFun.aestronglyMeasurable).norm
  · filter_upwards [eventually_ge_atTop N] with n hn
    refine ae_of_all _ fun u => ?_
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
    by_cases hu : u ∈ {u : E | ‖r n • u‖ ≤ ε}
    · rw [indicator_of_mem hu, norm_charFun_normalized]
      exact hN n hn u (le_trans hu hεε)
    · rw [indicator_of_notMem hu, norm_zero]; positivity
  · refine ae_of_all _ fun u => ?_
    have h2 : Tendsto (fun n => ‖r n • u‖) atTop (𝓝 0) := by
      simpa using ((h.tendsto_zero hf.isNondegenerate hr).smul_const u).norm
    have h3 := ((h u).sub_const (charFun Q u)).norm
    rw [sub_self, norm_zero] at h3
    refine h3.congr' ?_
    filter_upwards [h2.eventually_lt_const hε] with n hn
    rw [indicator_of_mem (show u ∈ {u : E | ‖r n • u‖ ≤ ε} from hn.le)]

theorem integrable_charFun_normalized {m n : ℕ} (hm : Integrable fun t => ‖charFun P t‖ ^ m)
    {r : ℝ} (hr : r ≠ 0) (c : E) (hn : m ≤ n) :
    Integrable (charFun (affineLaw (convPow P n) r c)) := by
  refine (hm.comp_smul hr).mono' continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [norm_charFun_normalized]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one _) hn

/-- Cramér's condition holds if some power of the characteristic function is integrable. -/
theorem CramerCondition.of_integrable [Nontrivial E] {m : ℕ}
    (hm : Integrable fun t => ‖charFun P t‖ ^ m) : CramerCondition P := by
  have h1 : Integrable (charFun (convPow P m)) := by
    refine (integrable_norm_iff continuous_charFun.aestronglyMeasurable).1 (hm.congr
      (ae_of_all _ fun t => ?_))
    simp only [charFun_convPow, norm_pow]
  have h2 : convPow P m ≪ volume := by
    rw [eq_withDensity_charFunDensity h1]; exact withDensity_absolutelyContinuous _ _
  have h3 := (tendsto_charFun_cocompact h2).norm
  simp only [charFun_convPow, norm_pow, norm_zero] at h3
  obtain ⟨t, ht⟩ := exists_ne (0 : E)
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [h3.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ m by positivity)] with t ht
  exact (lt_of_pow_lt_pow_left₀ m (by norm_num) ht).le

/-- **Convergence in mean of the characteristic functions** of the normalized sums, if some power of
the characteristic function of the summands is integrable. -/
theorem AttractedTo.tendsto_integral_norm_sub [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) {m : ℕ}
    (hm : Integrable fun t => ‖charFun P t‖ ^ m) :
    Tendsto (fun n => ∫ u, ‖charFun (affineLaw (convPow P n) (r n) (c n)) u - charFun Q u‖) atTop
      (𝓝 0) := by
  have := hQ.isProbabilityMeasure
  have hcr : CramerCondition P := .of_integrable hm
  obtain ⟨ε, hε, hconv⟩ := h.exists_tendsto_integral_indicator hr hQ hf
  replace hconv := hconv ε hε le_rfl
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := hcr.exists_bound hε
  have hgeo := tendsto_inv_pow_mul_geometric hr (h.tendsto_ratio hf.isNondegenerate hr)
    (finrank ℝ E) hκ0.le hκ1
  have hup := hconv.add (hgeo.const_mul ((κ ^ m)⁻¹ * ∫ t, ‖charFun P t‖ ^ m))
  rw [mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  set S := {u : E | ‖r n • u‖ ≤ ε}
  have hS : MeasurableSet S := (isClosed_le (by fun_prop) continuous_const).measurableSet
  set φ := charFun (affineLaw (convPow P n) (r n) (c n))
  have hφc : Continuous φ := continuous_charFun
  have hs : Integrable fun u => ‖charFun P (r n • u)‖ ^ m := hm.comp_smul (hr n).ne'
  have hs' := hs.const_mul (κ ^ (n - m))
  have hout : ∀ u, ‖φ u - S.indicator φ u‖ ≤ κ ^ (n - m) * ‖charFun P (r n • u)‖ ^ m := fun u => by
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, sub_self, norm_zero]; positivity
    · rw [indicator_of_notMem hu, sub_zero, norm_charFun_normalized]
      calc ‖charFun P (r n • u)‖ ^ n
          = ‖charFun P (r n • u)‖ ^ (n - m) * ‖charFun P (r n • u)‖ ^ m := by
            rw [← pow_add, Nat.sub_add_cancel hn]
        _ ≤ _ := by gcongr; exact hκ _ (not_le.1 hu).le
  have hind : AEStronglyMeasurable (S.indicator φ) volume := hφc.aestronglyMeasurable.indicator hS
  have hout' : Integrable fun u => ‖φ u - S.indicator φ u‖ :=
    hs'.mono' (hφc.aestronglyMeasurable.sub hind).norm
      (ae_of_all _ fun u => by rw [norm_norm]; exact hout u)
  have hφi : Integrable φ := integrable_charFun_normalized hm (hr n).ne' (c n) hn
  have hin : Integrable fun u => ‖S.indicator φ u - charFun Q u‖ :=
    ((hφi.indicator hS).sub (h.integrable_charFun hr hQ hf)).norm
  calc ∫ u, ‖φ u - charFun Q u‖
      ≤ ∫ u, (‖S.indicator φ u - charFun Q u‖ + κ ^ (n - m) * ‖charFun P (r n • u)‖ ^ m) := by
        refine integral_mono (hφi.sub (h.integrable_charFun hr hQ hf)).norm (hin.add hs') fun u => ?_
        have h1 : φ u - charFun Q u = (S.indicator φ u - charFun Q u) + (φ u - S.indicator φ u) := by
          ring
        simp only
        rw [h1]
        exact (norm_add_le _ _).trans (by gcongr; exact hout u)
    _ = _ := by
        rw [integral_add hin hs', integral_const_mul,
          Measure.integral_comp_smul_of_nonneg volume (fun t => ‖charFun P t‖ ^ m) (r n)
            (hR := (hr n).le), smul_eq_mul, ← Nat.sub_add_cancel hn, pow_add, Nat.add_sub_cancel]
        field_simp

/-! ### Bounded densities -/

theorem conv_le_smul_volume {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ≥0∞}
    (h : μ ≤ C • volume) : μ.conv ν ≤ (C * ν univ) • volume := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.conv_comm, ← lintegral_indicator_one hA,
    Measure.lintegral_conv (measurable_one.indicator hA)]
  calc ∫⁻ y, ∫⁻ x, A.indicator 1 (y + x) ∂μ ∂ν
      ≤ ∫⁻ _, C * volume A ∂ν := by
        refine lintegral_mono fun y => ?_
        refine (lintegral_mono' h le_rfl).trans ?_
        rw [lintegral_smul_measure, lintegral_add_left_eq_self (fun x => A.indicator 1 x) y,
          lintegral_indicator_one hA, smul_eq_mul]
    _ = _ := by rw [lintegral_const, smul_apply, smul_eq_mul]; ring

theorem integral_charFun_mul {μ : Measure E} [IsFiniteMeasure μ] {g : E → ℂ} (hg : Integrable g) :
    ∫ t, charFun μ t * g t = ∫ x, (∫ t, Complex.exp (⟪x, t⟫ * Complex.I) * g t) ∂μ := by
  simp only [charFun_apply, ← integral_mul_const]
  refine integral_integral_swap (μ := volume) (ν := μ) ?_
  have h1 : Integrable (fun p : E × E => (1 : ℂ) * g p.1) (volume.prod μ) := by
    simpa using hg.comp_fst μ
  refine h1.norm.mono' ?_ (ae_of_all _ fun p => ?_)
  · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
      (hg.1.comp_fst)
  · simp only [Function.uncurry_def, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_one, le_refl]

/-- The characteristic function of a finite measure with a bounded density is square integrable. -/
theorem integrable_norm_charFun_sq {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : μ ≤ C • volume) : Integrable fun t => ‖charFun μ t‖ ^ 2 := by
  set ν := μ.conv (μ.map ((-1 : ℝ) • ·))
  have hν : ∀ t, charFun ν t = (‖charFun μ t‖ ^ 2 : ℝ) := fun t => by
    rw [charFun_conv, charFun_map_smul, neg_one_smul, charFun_neg, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  set C' := C * (μ.map ((-1 : ℝ) • ·)) univ
  have hC' : C' ≠ ⊤ := ENNReal.mul_ne_top hC (measure_ne_top _ _)
  have hle : ν ≤ C' • volume := conv_le_smul_volume h
  set d := (finrank ℝ E / 2 : ℝ)
  set B := C'.toReal * (4 * Real.pi ^ 2) ^ d
  have key : ∀ s : ℝ, 0 < s → ∫ t, ‖charFun μ t‖ ^ 2 * Real.exp (-s * ‖t‖ ^ 2) ≤ B := fun s hs => by
    have hg : Integrable fun t : E => Complex.exp (-(s : ℂ) * ‖t‖ ^ 2) := by
      simpa using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := s) (by simpa using hs) 0 0
    have h1 := integral_charFun_mul (μ := ν) hg
    have h2 : ∀ x : E, ∫ t, Complex.exp (⟪x, t⟫ * Complex.I) * Complex.exp (-(s : ℂ) * ‖t‖ ^ 2) =
        ((Real.pi / s) ^ d * Real.exp (-(4 * s)⁻¹ * ‖x‖ ^ 2) : ℝ) := fun x => by
      have h3 := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := E) (b := s) (by simpa using hs)
        Complex.I x
      calc _ = ∫ t : E, Complex.exp (-(s : ℂ) * ‖t‖ ^ 2 + Complex.I * ⟪x, t⟫) := by
            refine integral_congr_ae (ae_of_all _ fun t => ?_)
            simp only [← Complex.exp_add]; ring_nf
        _ = _ := by
            rw [h3, Complex.I_sq]
            push_cast
            rw [Complex.ofReal_cpow (by positivity)]
            push_cast
            congr 2
            · simp [d]
            · field_simp
    simp only [h2, hν] at h1
    have h4 : ∫ t, ‖charFun μ t‖ ^ 2 * Real.exp (-s * ‖t‖ ^ 2) =
        ∫ x, (Real.pi / s) ^ d * Real.exp (-(4 * s)⁻¹ * ‖x‖ ^ 2) ∂ν := by
      have : (∫ t, ((‖charFun μ t‖ ^ 2 * Real.exp (-s * ‖t‖ ^ 2) : ℝ) : ℂ)) =
          ∫ x, (((Real.pi / s) ^ d * Real.exp (-(4 * s)⁻¹ * ‖x‖ ^ 2) : ℝ) : ℂ) ∂ν := by
        rw [← h1]; refine integral_congr_ae (ae_of_all _ fun t => ?_); push_cast; rfl
      rw [integral_complex_ofReal, integral_complex_ofReal] at this
      exact Complex.ofReal_injective this
    have h5 : Integrable fun x : E => (Real.pi / s) ^ d * Real.exp (-(4 * s)⁻¹ * ‖x‖ ^ 2) := by
      have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := ((4 * s)⁻¹ : ℝ))
        (by rw [Complex.ofReal_re]; positivity) 0 0).norm
      refine (this.congr (ae_of_all _ fun x => ?_)).const_mul _
      simp only [zero_mul, add_zero, Complex.norm_exp]
      congr 1
      rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h4]
    calc _ ≤ ∫ x, (Real.pi / s) ^ d * Real.exp (-(4 * s)⁻¹ * ‖x‖ ^ 2) ∂(C' • volume) :=
          integral_mono_measure hle (ae_of_all _ fun x => by positivity) (h5.smul_measure hC')
      _ = B := by
          rw [integral_smul_measure, integral_const_mul,
            GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity), ← Real.mul_rpow (by positivity)
              (by positivity), smul_eq_mul]
          congr 2; field_simp
  have hmeas : Measurable fun t : E => ENNReal.ofReal (‖charFun μ t‖ ^ 2) :=
    (continuous_charFun.norm.pow 2).measurable.ennreal_ofReal
  refine ⟨(continuous_charFun.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t => by positivity)]
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := B))
  have hs : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : ∀ t : E, Tendsto (fun n : ℕ => ENNReal.ofReal
      (‖charFun μ t‖ ^ 2 * Real.exp (-(1 / ((n : ℝ) + 1)) * ‖t‖ ^ 2))) atTop
      (𝓝 (ENNReal.ofReal (‖charFun μ t‖ ^ 2))) := fun t => by
    refine ENNReal.tendsto_ofReal ?_
    have := ((Real.continuous_exp.tendsto _).comp ((hs.neg).mul_const (‖t‖ ^ 2))).const_mul
      (‖charFun μ t‖ ^ 2)
    simpa using this
  calc ∫⁻ t, ENNReal.ofReal (‖charFun μ t‖ ^ 2)
      = ∫⁻ t, liminf (fun n : ℕ => ENNReal.ofReal
          (‖charFun μ t‖ ^ 2 * Real.exp (-(1 / ((n : ℝ) + 1)) * ‖t‖ ^ 2))) atTop :=
        lintegral_congr fun t => (hlim t).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ t, ENNReal.ofReal
          (‖charFun μ t‖ ^ 2 * Real.exp (-(1 / ((n : ℝ) + 1)) * ‖t‖ ^ 2))) atTop := by
        refine lintegral_liminf_le fun n => ?_
        exact ((continuous_charFun.norm.pow 2).mul (by fun_prop)).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal B := by
        refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
          (liminf_const (ENNReal.ofReal B))
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        rw [← ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun t => by positivity)]
        · exact ENNReal.ofReal_le_ofReal (key _ hp)
        · have hg : Integrable fun t : E => Real.exp (-(1 / ((n : ℝ) + 1)) * ‖t‖ ^ 2) := by
            have := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (1 / ((n : ℝ) + 1) : ℝ))
              (by rw [Complex.ofReal_re]; positivity) 0 0).norm
            refine this.congr (ae_of_all _ fun x => ?_)
            simp only [zero_mul, add_zero, Complex.norm_exp]
            congr 1
            rw [← Complex.ofReal_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
          exact hg.bdd_mul (c := μ.real univ ^ 2)
            (continuous_charFun.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun t => by
              rw [Real.norm_of_nonneg (by positivity)]
              gcongr; exact norm_charFun_le t)

/-! ### Local limit theorems -/

/-- If characteristic functions converge in mean, the densities converge uniformly. -/
theorem tendstoUniformly_charFunDensity_of_tendsto_integral {μ : ℕ → Measure E} {Q : Measure E}
    (hμ : ∀ᶠ n in atTop, Integrable (charFun (μ n))) (hQ : Integrable (charFun Q))
    (h : Tendsto (fun n => ∫ u, ‖charFun (μ n) u - charFun Q u‖) atTop (𝓝 0)) :
    TendstoUniformly (fun n => charFunDensity (μ n)) (charFunDensity Q) atTop := by
  have h1 := h.const_mul ((2 * Real.pi) ^ finrank ℝ E)⁻¹
  rw [mul_zero] at h1
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [h1.eventually_lt_const hε, hμ] with n hn hmn x
  refine lt_of_le_of_lt ?_ hn
  rw [dist_comm, Real.dist_eq, charFunDensity, charFunDensity, ← Complex.sub_re, fourierInversionIntegral_sub hmn hQ]
  exact (Complex.abs_re_le_norm _).trans (norm_fourierInversionIntegral_le _ _)

/-- **Local limit theorem for densities**: if some power of the characteristic function of the
summands is integrable, the densities of the normalized sums converge uniformly. -/
theorem AttractedTo.tendstoUniformly_charFunDensity [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) {m : ℕ}
    (hm : Integrable fun t => ‖charFun P t‖ ^ m) :
    TendstoUniformly (fun n => charFunDensity (affineLaw (convPow P n) (r n) (c n))) (charFunDensity Q)
      atTop := by
  have := hQ.isProbabilityMeasure
  refine tendstoUniformly_charFunDensity_of_tendsto_integral ?_ (h.integrable_charFun hr hQ hf)
    (h.tendsto_integral_norm_sub hr hQ hf hm)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact integrable_charFun_normalized hm (hr n).ne' (c n) hn

theorem affineLaw_le_smul_volume {μ : Measure E} {C : ℝ≥0∞} (h : μ ≤ C • volume) {r : ℝ}
    (hr : r ≠ 0) (c : E) : affineLaw μ r c ≤ (C * ENNReal.ofReal |(r ^ finrank ℝ E)⁻¹|) • volume := by
  refine Measure.le_iff.2 fun A hA => ?_
  rw [affineLaw, Measure.map_apply (measurable_affine r c) hA]
  refine (h _).trans_eq ?_
  have h1 : (fun x : E => r • x + c) ⁻¹' A = (r • ·) ⁻¹' ((· + c) ⁻¹' A) := rfl
  rw [smul_apply, smul_apply, h1, Measure.addHaar_preimage_smul _ hr, measure_preimage_add_right,
    smul_eq_mul, smul_eq_mul, mul_assoc]

/-- **Local limit theorem for densities**, with the necessary and sufficient condition of Gnedenko:
the normalized sums eventually have densities that converge uniformly to the density of the limit
if and only if some convolution power of the summands has a bounded density. -/
theorem AttractedTo.localLimit_iff [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) :
    (∃ f : ℕ → E → ℝ, (∀ᶠ n in atTop, affineLaw (convPow P n) (r n) (c n) =
        volume.withDensity fun x => ENNReal.ofReal (f n x)) ∧
      TendstoUniformly f (charFunDensity Q) atTop) ↔
    ∃ m : ℕ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ convPow P m ≤ C • volume := by
  constructor
  · rintro ⟨f, hd, hu⟩
    rw [Metric.tendstoUniformly_iff] at hu
    obtain ⟨n, hn, hn'⟩ := (hd.and (hu 1 one_pos)).exists
    set B := ((2 * Real.pi) ^ finrank ℝ E)⁻¹ * ∫ t, ‖charFun Q t‖
    have h1 : affineLaw (convPow P n) (r n) (c n) ≤ ENNReal.ofReal (B + 1) • volume := by
      rw [hn, ← withDensity_const]
      refine withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ?_)
      have h2 := hn' x
      have h3 := abs_charFunDensity_le Q x
      rw [Real.dist_eq] at h2
      linarith [abs_lt.1 h2, le_abs_self (charFunDensity Q x)]
    have h2 := affineLaw_le_smul_volume h1 (inv_ne_zero (hr n).ne') (-((r n)⁻¹ • c n))
    rw [affineLaw_affineLaw, inv_mul_cancel₀ (hr n).ne', add_neg_cancel, affineLaw_one_zero] at h2
    exact ⟨n, _, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, h2⟩
  · rintro ⟨m, C, hC, hm⟩
    have h1 : Integrable fun t => ‖charFun P t‖ ^ (m * 2) :=
      (integrable_norm_charFun_sq hC hm).congr (ae_of_all _ fun t => by
        simp only [charFun_convPow, norm_pow, pow_mul])
    refine ⟨_, ?_, h.tendstoUniformly_charFunDensity hr hQ hf h1⟩
    filter_upwards [eventually_ge_atTop (m * 2)] with n hn
    exact eq_withDensity_charFunDensity (integrable_charFun_normalized h1 (hr n).ne' (c n) hn)

end InfinitelyDivisible
