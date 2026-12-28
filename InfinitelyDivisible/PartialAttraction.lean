/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.SelfDecomposableTriplet

/-!
# Domains of partial attraction

A law `P` is partially attracted to `Q` if normalized sums of independent variables with the law `P`
converge to `Q` along some sequence of sample sizes. In finite dimensions:

* `isInfinitelyDivisible_of_tendsto_convPow`: limits of normalized sums of `m k → ∞` independent
  variables with a common law `P k` are infinitely divisible;
* `exists_universal`: there is one law `P` that is partially attracted to every infinitely divisible
  law (Doeblin);
* `isInfinitelyDivisible_iff_exists_partiallyAttractedTo`: the infinitely divisible laws are exactly
  the laws with a nonempty domain of partial attraction (Khintchine).

See Gnedenko and Kolmogorov (1968), §37.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `P` belongs to the domain of partial attraction of `Q`: normalized sums of independent variables
with the law `P` converge to `Q` along a sequence of sample sizes. -/
def PartiallyAttractedTo (P Q : Measure E) : Prop :=
  ∃ (m : ℕ → ℕ) (r : ℕ → ℝ) (c : ℕ → E), Tendsto m atTop atTop ∧ (∀ k, 0 < r k) ∧
    ∀ t, Tendsto (fun k => charFun (affineLaw (convPow P (m k)) (r k) (c k)) t) atTop
      (𝓝 (charFun Q t))

/-! ### Limits are infinitely divisible -/

theorem charFun_symmetrizedLaw (μ : Measure E) [IsProbabilityMeasure μ] (t : E) :
    charFun (symmetrizedLaw μ) t = ((‖charFun μ t‖ ^ 2 : ℝ) : ℂ) := by
  have h2 : ∀ y x : E, exp (⟪x - y, t⟫ * I) = exp (⟪x, t⟫ * I) * exp (⟪y, -t⟫ * I) := by
    intro y x
    rw [← Complex.exp_add, inner_sub_left, inner_neg_right]; push_cast; ring_nf
  rw [charFun_apply, integral_symmetrizedLaw μ (c := 1) (by fun_prop) fun x => by simp]
  simp_rw [h2, integral_mul_const]
  rw [integral_const_mul, ← charFun_apply, ← charFun_apply, charFun_neg, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

/-- Laws whose characteristic functions have modulus tending to one become concentrated. -/
theorem tendsto_symm_of_norm_charFun {R : ℕ → Measure E} [∀ n, IsProbabilityMeasure (R n)]
    (h : ∀ t, Tendsto (fun n => ‖charFun (R n) t‖) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ y, ∫ x, levyWeight (x - y) ∂(R n) ∂(R n)) atTop (𝓝 0) := by
  have h1 := tendsto_integral_levyWeight_of_charFun (R := fun n => symmetrizedLaw (R n)) fun t => by
    simp only [charFun_symmetrizedLaw]
    have h2 := (Complex.continuous_ofReal.tendsto _).comp ((h t).pow 2)
    simpa [Function.comp_def] using h2
  refine h1.congr fun n => integral_symmetrizedLaw (R n) continuous_levyWeight (c := 1) fun x => ?_
  rw [Real.norm_of_nonneg (levyWeight_nonneg _)]; exact levyWeight_le_one _

/-- If a power `a n ^ m n` with `m n → ∞` has a positive limit, then `a n → 1`. -/
theorem tendsto_one_of_tendsto_pow {a : ℕ → ℝ} {m : ℕ → ℕ} (ha0 : ∀ n, 0 ≤ a n) (ha1 : ∀ n, a n ≤ 1)
    (hm : Tendsto m atTop atTop) {L : ℝ} (hL : 0 < L)
    (h : Tendsto (fun n => a n ^ m n) atTop (𝓝 L)) : Tendsto a atTop (𝓝 1) := by
  rw [tendsto_order]
  refine ⟨fun b hb => ?_, fun b hb => Eventually.of_forall fun n => (ha1 n).trans_lt hb⟩
  set b' := max b 0
  have hb' : b' < 1 := max_lt hb one_pos
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right b 0) hb').comp hm
  filter_upwards [h.eventually_const_lt (half_lt_self hL),
    h1.eventually_lt_const (half_pos hL)] with n h2 h3
  by_contra! h4
  have h5 : a n ^ m n ≤ b' ^ m n := pow_le_pow_left₀ (ha0 n) (h4.trans (le_max_left _ _)) _
  simp only [Function.comp_apply] at h3
  linarith

/-- **Limits of normalized sums of many identically distributed variables are infinitely divisible.**
The common law `P k` may change with the row. -/
theorem isInfinitelyDivisible_of_tendsto_convPow {P : ℕ → Measure E} [∀ k, IsProbabilityMeasure (P k)]
    {Q : Measure E} [IsProbabilityMeasure Q] {m : ℕ → ℕ} {r : ℕ → ℝ} {c : ℕ → E}
    (hm : Tendsto m atTop atTop)
    (h : ∀ t, Tendsto (fun k => charFun (affineLaw (convPow (P k) (m k)) (r k) (c k)) t) atTop
      (𝓝 (charFun Q t))) : IsInfinitelyDivisible Q := by
  set R : ℕ → Measure E := fun k => affineLaw (P k) (r k) 0
  have hR : ∀ k t, charFun (R k) t = charFun (P k) (r k • t) := fun k t => by
    rw [charFun_affineLaw]; simp
  have hcf : ∀ k t, charFun (affineLaw (convPow (P k) (m k)) (r k) (c k)) t =
      charFun (R k) t ^ m k * exp (-(⟪-c k, t⟫ * I)) := fun k t => by
    rw [charFun_affineLaw, charFun_convPow, hR, inner_neg_left]
    push_cast; rw [neg_mul, neg_neg, mul_comm]
  have hnorm : ∀ t, Tendsto (fun k => ‖charFun (R k) t‖ ^ m k) atTop (𝓝 ‖charFun Q t‖) := fun t => by
    refine (h t).norm.congr fun k => ?_
    rw [hcf, norm_mul, norm_pow, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  -- the moduli tend to one near the origin, and by doubling everywhere
  obtain ⟨δ, hδ, hball⟩ := exists_ball_charFun_ne_zero Q
  have hsmall : ∀ t ∈ Metric.ball (0 : E) δ, Tendsto (fun k => ‖charFun (R k) t‖) atTop (𝓝 1) :=
    fun t ht => tendsto_one_of_tendsto_pow (fun _ => norm_nonneg _)
      (fun _ => norm_charFun_le_one _) hm (norm_pos_iff.2 (hball t ht)) (hnorm t)
  have hdouble : ∀ t, Tendsto (fun k => ‖charFun (R k) t‖) atTop (𝓝 1) →
      Tendsto (fun k => ‖charFun (R k) ((2 : ℝ) • t)‖) atTop (𝓝 1) := fun t ht => by
    have h1 : Tendsto (fun k => 1 - 4 * (1 - ‖charFun (R k) t‖ ^ 2)) atTop (𝓝 1) := by
      have := ((ht.pow 2).const_sub 1).const_mul 4 |>.const_sub 1
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun k => ?_)
      fun k => norm_charFun_le_one _
    have h2 := one_sub_norm_charFun_sq_two_smul_le (R k) t
    have h3 : ‖charFun (R k) ((2 : ℝ) • t)‖ ≤ 1 := norm_charFun_le_one _
    change 1 - 4 * (1 - ‖charFun (R k) t‖ ^ 2) ≤ ‖charFun (R k) ((2 : ℝ) • t)‖
    nlinarith [norm_nonneg (charFun (R k) ((2 : ℝ) • t))]
  have hall : ∀ t, Tendsto (fun k => ‖charFun (R k) t‖) atTop (𝓝 1) := fun t => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖t‖ / δ) (one_lt_two (α := ℝ))
    have h1 : ∀ i : ℕ, Tendsto (fun k => ‖charFun (R k) ((2 : ℝ) ^ i • ((2 : ℝ) ^ n)⁻¹ • t)‖) atTop
        (𝓝 1) := fun i => by
      induction i with
      | zero =>
        rw [pow_zero]; simp only [one_smul]
        refine hsmall _ ?_
        rw [mem_ball_zero_iff, norm_smul, norm_inv, norm_pow, Real.norm_ofNat, inv_mul_lt_iff₀
          (by positivity)]
        rwa [div_lt_iff₀ hδ] at hn
      | succ i ih =>
        have := hdouble _ ih
        simpa only [pow_succ', mul_smul] using this
    have h2 := h1 n
    simpa only [smul_smul, mul_inv_cancel₀ (pow_ne_zero n (two_ne_zero (α := ℝ))), one_smul] using h2
  have hnull : IsSymmetrizedNullArray (fun k (_ : ℕ) => R k) (fun k => Finset.range (m k)) atTop :=
    fun ε hε => ((tendsto_symm_of_norm_charFun hall).eventually_le_const hε).mono fun k hk j _ => hk
  exact isInfinitelyDivisible_iff.2 (exists_hasLevyTriplet_of_tendsto_prod
    (a := fun k => -c k) hnull (Q := ⟨Q, inferInstance⟩) fun t => (h t).congr fun k => by
      rw [hcf, Finset.prod_const, Finset.card_range])

theorem PartiallyAttractedTo.isInfinitelyDivisible {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : PartiallyAttractedTo P Q) : IsInfinitelyDivisible Q := by
  obtain ⟨m, r, c, hm, -, h1⟩ := h
  exact isInfinitelyDivisible_of_tendsto_convPow (P := fun _ => P) hm h1

/-! ### A law assembled from a sequence of compound Poisson laws -/

/-- **Doeblin's construction.** For any sequence of compound Poisson exponents
`a j * (charFun (ρ j) t - 1)` there is one law whose normalized sums follow the sequence. -/
theorem exists_law_following (ρ : ℕ → Measure E) [∀ j, IsProbabilityMeasure (ρ j)] (a : ℕ → ℝ≥0) :
    ∃ (P : ProbabilityMeasure E) (m : ℕ → ℕ) (r : ℕ → ℝ), Tendsto m atTop atTop ∧ (∀ k, 0 < r k) ∧
      ∀ t, ∃ e : ℕ → ℂ, Tendsto e atTop (𝓝 0) ∧
        ∀ k, charFun (affineLaw (convPow (P : Measure E) (m k)) (r k) 0) t =
          exp (a k * (charFun (ρ k) t - 1) + e k) := by
  -- the sample sizes
  set p : ℕ → ℕ := fun i => ⌈a i⌉₊ * 4 ^ i + 4 ^ i with hp
  have hp1 : ∀ i, 1 ≤ p i := fun i => by
    have : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    simp only [hp]; omega
  have hp2 : ∀ i, (a i : ℝ) * 4 ^ i ≤ p i := fun i => by
    have h1 : (a i : ℝ) ≤ ⌈a i⌉₊ := by exact_mod_cast Nat.le_ceil (a i)
    simp only [hp]; push_cast
    have : (0 : ℝ) < 4 ^ i := by positivity
    nlinarith
  set m : ℕ → ℕ := fun k => ∏ i ∈ Finset.range (k + 1), p i with hm
  have hmpos : ∀ k, 0 < m k := fun k => Finset.prod_pos fun i _ => hp1 i
  have hmR : ∀ k, (0 : ℝ) < m k := fun k => Nat.cast_pos.2 (hmpos k)
  have hmsucc : ∀ k, m (k + 1) = m k * p (k + 1) := fun k => Finset.prod_range_succ _ _
  have hmmono : Monotone m := monotone_nat_of_le_succ fun k => by
    rw [hmsucc]; exact Nat.le_mul_of_pos_right _ (hp1 _)
  -- later terms are negligible
  have hlate : ∀ j k, k < j → (m k : ℝ) * (a j / m j) ≤ (1 / 4) ^ j := fun j k hkj => by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 : (m k : ℝ) ≤ m i := by exact_mod_cast hmmono (by omega : k ≤ i)
    have h2 : (0 : ℝ) < p (i + 1) := by exact_mod_cast hp1 (i + 1)
    have h3 := hp2 (i + 1)
    have h4 := hmR i
    rw [hmsucc, one_div, inv_pow, ← mul_div_assoc, div_le_iff₀ (by push_cast; positivity),
      inv_mul_eq_div, le_div_iff₀ (by positivity)]
    push_cast
    have h5 := (a (i + 1)).2
    calc (m k : ℝ) * a (i + 1) * 4 ^ (i + 1) = m k * (a (i + 1) * 4 ^ (i + 1)) := by ring
      _ ≤ m i * p (i + 1) := by gcongr
  have hmt : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 4))
    have h1 : p k ∣ m k := Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))
    refine le_trans ?_ (Nat.le_of_dvd (hmpos k) h1)
    simp only [hp]; omega
  -- the exponents
  set ψ : ℕ → E → ℂ := fun j t => a j * (charFun (ρ j) t - 1) with hψ
  have hψc : ∀ j, Continuous (ψ j) := fun j =>
    continuous_const.mul (continuous_charFun.sub continuous_const)
  have hψb : ∀ j t, ‖ψ j t‖ ≤ 2 * a j := fun j t => by
    have h1 : ‖charFun (ρ j) t - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one]; linarith [norm_charFun_le_one (μ := ρ j) t]
    simp only [hψ, norm_mul]
    have h2 : ‖((a j : ℝ) : ℂ)‖ = a j := by simp
    rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (a j).2
  -- the scales
  have hδ : ∀ j k : ℕ, ∃ δ > 0, ∀ s : E, ‖s‖ < δ → ‖ψ j s‖ ≤ (1 / 4) ^ k / m k := fun j k => by
    have h1 : ψ j 0 = 0 := by simp [hψ]
    have h2 := (hψc j).tendsto 0
    rw [h1, Metric.tendsto_nhds_nhds] at h2
    obtain ⟨δ, hδ, h3⟩ := h2 ((1 / 4) ^ k / m k) (div_pos (by positivity) (hmR k))
    exact ⟨δ, hδ, fun s hs => by simpa using (h3 (by simpa using hs)).le⟩
  choose δ hδ0 hδ1 using hδ
  have hq : ∀ k : ℕ, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ ∀ j < k, q * k < δ j k := fun k => by
    have h1 : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range k, q * k < δ j k := by
      refine (Finset.eventually_all _).2 fun j _ => ?_
      have h2 : Tendsto (fun q : ℝ => q * k) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun q : ℝ => q * k := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      exact h2.eventually_lt_const (hδ0 j k)
    obtain ⟨q, h2, h3⟩ := (h1.and (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    exact ⟨q, h3.1, h3.2, fun j hj => h2 j (Finset.mem_range.2 hj)⟩
  choose q hq0 hq1 hq2 using hq
  set r : ℕ → ℝ := fun k => ∏ i ∈ Finset.range (k + 1), q i with hr
  have hr0 : ∀ k, 0 < r k := fun k => Finset.prod_pos fun i _ => hq0 i
  have hrsucc : ∀ k, r (k + 1) = r k * q (k + 1) := fun k => Finset.prod_range_succ _ _
  have hranti : Antitone r := antitone_nat_of_succ_le fun k => by
    rw [hrsucc]; exact mul_le_of_le_one_right (hr0 k).le (hq1 _)
  have hrq : ∀ j k, j < k → r k / r j ≤ q k := fun j k hjk => by
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [hrsucc, div_le_iff₀ (hr0 j), mul_comm]
    exact mul_le_mul_of_nonneg_left (hranti (by omega)) (hq0 _).le
  -- the jump measure
  set w : ℕ → ℝ≥0 := fun j => a j / m j with hw
  have hws : Summable fun j => (w j : ℝ) := by
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun j => (w _).2) (fun j => ?_)
      ((summable_nat_add_iff 1).2
        (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))))
    have h1 := hlate (j + 1) 0 (by omega)
    have h2 : (1 : ℝ) ≤ m 0 := by exact_mod_cast hmpos 0
    have h3 : (w (j + 1) : ℝ) = a (j + 1) / m (j + 1) := by simp [hw]
    rw [← h3] at h1
    nlinarith [(w (j + 1)).2]
  set κ : ℕ → Measure E := fun j => w j • affineLaw (ρ j) (r j)⁻¹ 0 with hκ
  have hfin : IsFiniteMeasure (Measure.sum κ) := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have h1 : ∀ j, κ j univ = (w j : ℝ≥0∞) := fun j => by
      simp only [hκ, smul_apply, measure_univ]
      simp [ENNReal.smul_def]
    simp only [h1]
    exact lt_top_iff_ne_top.2 (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hws))⟩
  obtain ⟨P, hP⟩ := exists_charFun_compoundPoisson (Measure.sum κ)
  have hsum : ∀ t, HasSum (fun j => (m j : ℂ)⁻¹ * ψ j ((r j)⁻¹ • t))
      (∫ x, (exp (⟪x, t⟫ * I) - 1) ∂(Measure.sum κ)) := fun t => by
    have hi : ∀ (μ : Measure E) [IsFiniteMeasure μ],
        Integrable (fun x : E => exp (⟪x, t⟫ * I) - 1) μ := fun μ _ =>
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun x => by
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
    refine (hasSum_integral_measure (hi _)).congr_fun fun j => ?_
    have h1 : ∫ x, (exp (⟪x, t⟫ * I) - 1) ∂(affineLaw (ρ j) (r j)⁻¹ 0) =
        charFun (ρ j) ((r j)⁻¹ • t) - 1 := by
      rw [integral_sub (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
        rw [Complex.norm_exp_ofReal_mul_I])) (integrable_const _), ← charFun_apply,
        charFun_affineLaw]
      simp
    simp only [hκ]
    rw [integral_smul_nnreal_measure, h1, NNReal.smul_def, Complex.real_smul]
    simp only [hw, hψ]
    push_cast; ring
  refine ⟨P, m, r, hmt, hr0, fun t => ⟨fun k => m k * ∫ x, (exp (⟪x, r k • t⟫ * I) - 1)
    ∂(Measure.sum κ) - ψ k t, ?_, fun k => ?_⟩⟩
  swap
  · rw [charFun_affineLaw, charFun_convPow, hP, ← Complex.exp_natCast_mul]
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, hψ]
    congr 1; ring
  -- the terms other than the `k`-th are negligible
  have hbound : ∀ k : ℕ, ‖t‖ ≤ k → ∀ j ≠ k,
      ‖(m k : ℂ) * ((m j : ℂ)⁻¹ * ψ j ((r j)⁻¹ • r k • t))‖ ≤ 2 * (1 / 2) ^ k * (1 / 2) ^ j := by
    intro k hk j hj
    have h0 : (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
    have hnn : ‖(m k : ℂ) * ((m j : ℂ)⁻¹ * ψ j ((r j)⁻¹ • r k • t))‖ =
        m k * ((m j : ℝ)⁻¹ * ‖ψ j ((r j)⁻¹ • r k • t)‖) := by simp
    rw [hnn]
    rcases lt_or_gt_of_ne hj with hjk | hjk
    · have h1 : ‖(r j)⁻¹ • r k • t‖ < δ j k := by
        refine lt_of_le_of_lt ?_ (hq2 k j hjk)
        rw [smul_smul, norm_smul, inv_mul_eq_div, Real.norm_of_nonneg (div_pos (hr0 k) (hr0 j)).le]
        exact mul_le_mul (hrq j k hjk) hk (norm_nonneg _) (hq0 k).le
      have h2 := hδ1 j k _ h1
      have h3 : (m j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hmpos j)
      calc (m k : ℝ) * ((m j : ℝ)⁻¹ * ‖ψ j ((r j)⁻¹ • r k • t)‖)
          ≤ m k * (1 * ((1 / 4) ^ k / m k)) := by gcongr
        _ = (1 / 2) ^ k * (1 / 2) ^ k := by
          rw [one_mul, mul_div_cancel₀ _ (hmR k).ne', h0, mul_pow]
        _ ≤ (1 / 2) ^ k * (1 / 2) ^ j := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk.le
        _ ≤ 2 * (1 / 2) ^ k * (1 / 2) ^ j := by
          have : (0 : ℝ) ≤ (1 / 2) ^ k * (1 / 2) ^ j := by positivity
          linarith
    · calc (m k : ℝ) * ((m j : ℝ)⁻¹ * ‖ψ j ((r j)⁻¹ • r k • t)‖)
          ≤ m k * ((m j : ℝ)⁻¹ * (2 * a j)) := by gcongr; exact hψb _ _
        _ = 2 * (m k * (a j / m j)) := by ring
        _ ≤ 2 * (1 / 4) ^ j := by gcongr; exact hlate j k hjk
        _ = 2 * ((1 / 2) ^ j * (1 / 2) ^ j) := by rw [h0, mul_pow]
        _ ≤ 2 * ((1 / 2) ^ k * (1 / 2) ^ j) := by
          gcongr 2 * (?_ * ?_)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk.le
        _ = _ := by ring
  have hlim : Tendsto (fun k : ℕ => 2 * (1 / 2 : ℝ) ^ k * 2) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).mul_const 2
    simpa using this
  obtain ⟨K, hK⟩ := exists_nat_ge ‖t‖
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop K] with k hk
  have h1 := ((hsum (r k • t)).mul_left (m k : ℂ)).sub (hasSum_pi_single k (ψ k t))
  rw [← h1.tsum_eq]
  refine tsum_of_norm_bounded (hasSum_geometric_two.mul_left (2 * (1 / 2) ^ k)) fun j => ?_
  rcases eq_or_ne j k with rfl | hj
  · rw [Pi.single_eq_same, smul_smul, inv_mul_cancel₀ (hr0 j).ne', one_smul, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hmpos j).ne'), one_mul, sub_self, norm_zero]
    positivity
  · rw [Pi.single_eq_of_ne hj, sub_zero]
    exact hbound k (hK.trans (by exact_mod_cast hk)) j hj

/-! ### A universal law -/

/-- The characteristic function as an element of the space of continuous functions. -/
noncomputable def charFunMap (μ : ProbabilityMeasure E) : C(E, ℂ) :=
  ⟨charFun (μ : Measure E), continuous_charFun⟩

/-- Pointwise convergence of characteristic functions is convergence uniformly on compact sets. -/
theorem tendsto_charFunMap {P : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (h : ∀ t, Tendsto (fun n => charFun (P n : Measure E) t) atTop
      (𝓝 (charFun (Q : Measure E) t))) :
    Tendsto (fun n => charFunMap (P n)) atTop (𝓝 (charFunMap Q)) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  by_contra hcon
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have h1 : ∀ n, ∃ x ∈ K, charFun (P (φ n) : Measure E) x ∉ U := fun n => by
    have := hφ' n
    unfold MapsTo at this
    push Not at this
    exact this
  choose x hx hxU using h1
  obtain ⟨y, hy, θ, hθ, hlim⟩ := hK.tendsto_subseq hx
  have h2 := tendsto_charFun_of_tendsto (P := fun n => P (φ (θ n))) (Q := Q)
    (fun t => (h t).comp (hφ.tendsto_atTop.comp hθ.tendsto_atTop)) hlim
  obtain ⟨n, hn⟩ := (h2.eventually (hU.mem_nhds (hKU hy))).exists
  exact hxU (θ n) hn

/-- Infinitely divisible laws are limits of compound Poisson laws. -/
theorem IsInfinitelyDivisible.exists_tendsto_compoundPoisson {Q : Measure E}
    (hQ : IsInfinitelyDivisible Q) : ∃ ρ : ℕ → Measure E, (∀ n, IsProbabilityMeasure (ρ n)) ∧
      ∀ t, Tendsto (fun n : ℕ => exp (((n : ℝ≥0) : ℝ) * (charFun (ρ n) t - 1))) atTop
        (𝓝 (charFun Q t)) := by
  obtain ⟨b, C, ν, h⟩ := isInfinitelyDivisible_iff.1 hQ
  choose ρ hρ using fun n : ℕ => (h.toIsLevyPair.smul (n : ℝ≥0)⁻¹).exists_hasLevyTriplet
    ((((n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) • b)
  refine ⟨ρ, fun n => (hρ n).isProbabilityMeasure, fun t => ?_⟩
  rw [h.charFun_eq]
  refine (Complex.continuous_exp.tendsto _).comp ?_
  set z := levyExponent b C ν t
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_nhds_zero_nat,
      (eventually_gt_atTop 0).mono fun n hn => by
        simp only [mem_compl_iff, mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]; omega⟩
  have h2 : HasDerivAt (fun s : ℝ => exp ((s : ℂ) * z)) z 0 := by
    have h3 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const z
    simpa using h3.cexp
  refine (h2.tendsto_slope_zero.comp h1).congr fun n => ?_
  simp only [Function.comp_apply, zero_add, inv_inv, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  rw [(hρ n).charFun_eq, levyExponent_smul, Complex.real_smul]
  push_cast; rfl

/-- **Doeblin's universal law**: there is one law that is partially attracted to every infinitely
divisible law. -/
theorem exists_universal : ∃ P : ProbabilityMeasure E, ∀ Q : Measure E, IsInfinitelyDivisible Q →
    PartiallyAttractedTo (P : Measure E) Q := by
  -- a countable set of compound Poisson laws that is dense among them
  let A : Set C(E, ℂ) := {f | ∃ (a : ℝ≥0) (ρ : Measure E), IsProbabilityMeasure ρ ∧
    ∀ t, f t = exp ((a : ℝ) * (charFun ρ t - 1))}
  have hA : ∀ (a : ℝ≥0) (ρ : Measure E) [IsProbabilityMeasure ρ], ∃ R : ProbabilityMeasure E,
      ∀ t, charFun (R : Measure E) t = exp ((a : ℝ) * (charFun ρ t - 1)) := fun a ρ _ => by
    obtain ⟨R, hR⟩ := exists_charFun_compoundPoisson (a • ρ)
    refine ⟨R, fun t => ?_⟩
    rw [hR, integral_smul_nnreal_measure, integral_sub (Integrable.of_bound (by fun_prop) 1
      (ae_of_all _ fun x => by rw [Complex.norm_exp_ofReal_mul_I])) (integrable_const _),
      ← charFun_apply, NNReal.smul_def, Complex.real_smul]
    simp
  have hA' : ∀ (a : ℝ≥0) (ρ : Measure E) [IsProbabilityMeasure ρ] (R : ProbabilityMeasure E),
      (∀ t, charFun (R : Measure E) t = exp ((a : ℝ) * (charFun ρ t - 1))) → charFunMap R ∈ A :=
    fun a ρ hρ R hR => ⟨a, ρ, hρ, hR⟩
  have : Nonempty A := by
    obtain ⟨R, hR⟩ := hA 0 (Measure.dirac (0 : E))
    exact ⟨⟨_, hA' _ _ R hR⟩⟩
  let d : ℕ → A := TopologicalSpace.denseSeq A
  have hd : A ⊆ closure (Subtype.val '' range d) := fun f hf => by
    have h1 : (⟨f, hf⟩ : A) ∈ closure (range d) := TopologicalSpace.denseRange_denseSeq A _
    exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, h1, rfl⟩
  choose a ρ hρ hdρ using fun n => (d n).2
  obtain ⟨P, m, r, hm, hr, hP⟩ := exists_law_following (fun k => ρ k.unpair.1) fun k => a k.unpair.1
  refine ⟨P, fun Q hQ => ?_⟩
  have := hQ.isProbabilityMeasure
  -- approximate `Q` along the dense sequence
  obtain ⟨σ, hσ, hlim⟩ := hQ.exists_tendsto_compoundPoisson
  choose R hR using fun n : ℕ => hA (n : ℝ≥0) (σ n)
  have h1 : charFunMap ⟨Q, inferInstance⟩ ∈ closure (Subtype.val '' range d) := by
    refine closure_minimal hd isClosed_closure (mem_closure_of_tendsto (tendsto_charFunMap (P := R)
      (Q := ⟨Q, inferInstance⟩) fun t => (hlim t).congr fun n => (hR n t).symm)
      (Eventually.of_forall fun n => hA' _ _ _ (hR n)))
  obtain ⟨x, hx, hxQ⟩ := mem_closure_iff_seq_limit.1 h1
  choose y hy hyx using hx
  choose n hn using hy
  have hk : Tendsto (fun i => Nat.pair (n i) i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.right_le_pair _ _) tendsto_id
  refine ⟨fun i => m (Nat.pair (n i) i), fun i => r (Nat.pair (n i) i), fun _ => 0, hm.comp hk,
    fun i => hr _, fun t => ?_⟩
  obtain ⟨e, he, hPe⟩ := hP t
  have h2 : Tendsto (fun i => x i t) atTop (𝓝 (charFun Q t)) :=
    ((continuous_eval_const t).tendsto _).comp hxQ
  have h3 := h2.mul ((Complex.continuous_exp.tendsto 0).comp (he.comp hk))
  rw [Complex.exp_zero, mul_one] at h3
  refine h3.congr fun i => ?_
  rw [hPe, Nat.unpair_pair, Complex.exp_add, ← hdρ, hn, hyx]
  rfl

/-- **Khintchine's theorem**: the infinitely divisible laws are exactly the laws with a nonempty
domain of partial attraction. -/
theorem isInfinitelyDivisible_iff_exists_partiallyAttractedTo {Q : Measure E}
    [IsProbabilityMeasure Q] : IsInfinitelyDivisible Q ↔
      ∃ P : ProbabilityMeasure E, PartiallyAttractedTo (P : Measure E) Q :=
  ⟨fun h => let ⟨P, hP⟩ := exists_universal (E := E); ⟨P, hP Q h⟩,
    fun ⟨_, h⟩ => h.isInfinitelyDivisible⟩

end InfinitelyDivisible
