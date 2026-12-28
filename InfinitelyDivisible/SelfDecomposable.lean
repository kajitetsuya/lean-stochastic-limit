/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Domination

/-!
# Self-decomposable laws (Khintchine's class `L`)

A law `μ` is self-decomposable if for every `c ∈ (0, 1)` it is the law of `c X + Y`, where `X` has
the law `μ` and `Y` is independent of `X`. In finite dimensions:

* `IsSelfDecomposable.isInfinitelyDivisible`: self-decomposable laws are infinitely divisible;
* `isSelfDecomposable_iff_exists_sum`: they are exactly the limits of normalized sums of independent
  variables, not necessarily identically distributed, that form a null array (Lévy);
* `AttractedTo.isSelfDecomposable`, `IsStable.isSelfDecomposable`: stable laws are self-decomposable.

See Gnedenko and Kolmogorov (1968), §§29 and 30.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Null arrays and characteristic functions -/

section Null

variable {ι J : Type*} {l : Filter ι} {μ : ι → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)]
  {s : ι → Finset J}

/-- In a null array the characteristic functions are uniformly close to one. -/
theorem IsNullArray.norm_charFun_sub_one_le (h : IsNullArray μ s l) (t : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ j ∈ s n, ‖charFun (μ n j) t - 1‖ ≤ ε := by
  set K := 3 + 3 * ‖t‖ ^ 2 + ‖t‖
  have hK : 0 < K := by positivity
  filter_upwards [h.integral_levyWeight_le (ε / K / 2) (by positivity),
    h.norm_clippedMean_le (ε / K / 2) (by positivity)] with n h1 h2 j hj
  refine (InfinitelyDivisible.norm_charFun_sub_one_le (μ n j) t).trans ?_
  have : centralMass (μ n j) ≤ ε / K := by
    unfold centralMass; linarith [h1 j hj, h2 j hj]
  calc _ ≤ K * (ε / K) := by gcongr
    _ = ε := by field_simp

/-- Laws whose characteristic functions converge to one concentrate at the origin. -/
theorem tendsto_integral_levyWeight_of_charFun {R : ℕ → Measure E} [∀ n, IsProbabilityMeasure (R n)]
    (h : ∀ t, Tendsto (fun n => charFun (R n) t) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x, levyWeight x ∂(R n)) atTop (𝓝 0) := by
  let R' : ℕ → ProbabilityMeasure E := fun n => ⟨R n, inferInstance⟩
  have h1 : Tendsto R' atTop (𝓝 ⟨Measure.dirac 0, inferInstance⟩) :=
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => by
      change Tendsto (fun n => charFun (R n) t) atTop (𝓝 (charFun (Measure.dirac (0 : E)) t))
      simpa [charFun_dirac] using h t
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1
    (BoundedContinuousFunction.ofNormedAddCommGroup levyWeight continuous_levyWeight 1 fun x => by
      rw [Real.norm_of_nonneg (levyWeight_nonneg x)]; exact levyWeight_le_one x)
  simpa [R', levyWeight] using h2

/-- An array whose characteristic functions are uniformly close to one is a null array. -/
theorem isNullArray_of_charFun [l.IsCountablyGenerated]
    (h : ∀ t, ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, ‖charFun (μ n j) t - 1‖ ≤ ε) : IsNullArray μ s l := by
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨u, hu, hu'⟩ := exists_seq_forall_of_frequently hcon
  push Not at hu'
  choose j hj hlt using hu'
  have h1 := tendsto_integral_levyWeight_of_charFun (R := fun k => μ (u k) (j k)) fun t => by
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hu.eventually (h t (η / 2) (by positivity))] with k hk
    rw [dist_eq_norm]; linarith [hk (j k) (hj k)]
  obtain ⟨k, hk⟩ := (h1.eventually_lt_const (show 0 < min 1 (ε ^ 2) * ε by positivity)).exists
  have hm : MeasurableSet {x : E | ε ≤ ‖x‖} :=
    (isClosed_le continuous_const continuous_norm).measurableSet
  have h2 : min 1 (ε ^ 2) * (μ (u k) (j k)).real {x | ε ≤ ‖x‖} ≤ ∫ x, levyWeight x ∂(μ (u k) (j k)) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrableOn_const (by simp))
      (integrable_levyWeight _).integrableOn hm fun x hx => ?_).trans
        (setIntegral_le_integral (integrable_levyWeight _) (ae_of_all _ levyWeight_nonneg))
    unfold levyWeight
    exact min_le_min le_rfl (pow_le_pow_left₀ hε.le hx 2)
  have h3 : 0 < min 1 (ε ^ 2) := by positivity
  exact absurd ((lt_of_le_of_lt h2 hk)) (not_lt.2 (by gcongr; exact (hlt k).le))

end Null

/-! ### Self-decomposable laws -/

/-- A law is self-decomposable if for `0 < c < 1` it is the law of `c X + Y` with `X` distributed as
the law itself and `Y` independent of `X`. -/
structure IsSelfDecomposable (μ : Measure E) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  exists_conv : ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧
    (affineLaw μ c 0).conv ρ = μ

variable {μ : Measure E}

theorem isSelfDecomposable_iff_charFun [IsProbabilityMeasure μ] :
    IsSelfDecomposable μ ↔ ∀ c ∈ Ioo (0 : ℝ) 1, ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧
      ∀ t, charFun μ t = charFun μ (c • t) * charFun ρ t := by
  have key : ∀ (c : ℝ) (ρ : Measure E) [IsProbabilityMeasure ρ], (affineLaw μ c 0).conv ρ = μ ↔
      ∀ t, charFun μ t = charFun μ (c • t) * charFun ρ t := fun c ρ _ => by
    have h : ∀ t, charFun ((affineLaw μ c 0).conv ρ) t = charFun μ (c • t) * charFun ρ t :=
      fun t => by rw [charFun_conv, charFun_affineLaw]; simp
    refine ⟨fun h1 t => by rw [← h, h1], fun h1 => Measure.ext_of_charFun (funext fun t => ?_)⟩
    rw [h, ← h1]
  constructor
  · rintro ⟨-, h⟩ c hc
    obtain ⟨ρ, hρ, h1⟩ := h c hc
    exact ⟨ρ, hρ, (key c ρ).1 h1⟩
  · intro h
    refine ⟨inferInstance, fun c hc => ?_⟩
    obtain ⟨ρ, hρ, h1⟩ := h c hc
    exact ⟨ρ, hρ, (key c ρ).2 h1⟩

theorem isSelfDecomposable_dirac (x : E) : IsSelfDecomposable (Measure.dirac x) :=
  isSelfDecomposable_iff_charFun.2 fun c _ => ⟨Measure.dirac ((1 - c) • x), inferInstance, fun t => by
    simp only [charFun_dirac, ← Complex.exp_add, real_inner_smul_left, real_inner_smul_right]
    congr 1; push_cast; ring⟩

/-- The characteristic function of a self-decomposable law has no zeros. -/
theorem IsSelfDecomposable.charFun_ne_zero (h : IsSelfDecomposable μ) (t : E) : charFun μ t ≠ 0 := by
  have := h.isProbabilityMeasure
  -- otherwise there is a first zero on the ray through `t`
  intro h0
  have hc : Continuous fun s : ℝ => charFun μ (s • t) :=
    (continuous_charFun (μ := μ)).comp (by fun_prop)
  set Z := Icc (0 : ℝ) 1 ∩ {s | charFun μ (s • t) = 0}
  have hZc : IsCompact Z := isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨s, ⟨hs1, hs2⟩, hmin⟩ := hZc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using h0⟩
  have hs2 : charFun μ (s • t) = 0 := hs2
  have hs0 : 0 < s := lt_of_le_of_ne hs1.1 fun h' => by rw [← h'] at hs2; simp at hs2
  have hne : charFun μ ((s / 2) • t) ≠ 0 := fun h' => by
    have := hmin ⟨⟨by linarith, by linarith [hs1.2]⟩, h'⟩
    linarith
  choose! ρ hρ hφ using isSelfDecomposable_iff_charFun.1 h
  -- the residual laws have a zero at `s • t` although they are close to one at `(s / 2) • t`
  have hlow : ∀ c ∈ Ioo (0 : ℝ) 1, ‖charFun (ρ c) ((s / 2) • t)‖ ^ 2 ≤ 3 / 4 := fun c hc => by
    have := hρ c hc
    have h1 : charFun μ (c • s • t) ≠ 0 := fun h' => by
      rw [smul_smul] at h'
      have := hmin ⟨⟨by have := hc.1; positivity, by nlinarith [hc.1, hc.2, hs1.2]⟩, h'⟩
      nlinarith [hc.2]
    have h2 : charFun (ρ c) (s • t) = 0 := by
      have := hφ c hc (s • t)
      rw [hs2] at this
      exact (mul_eq_zero.1 this.symm).resolve_left h1
    have h3 := one_sub_norm_charFun_sq_two_smul_le (ρ c) ((s / 2) • t)
    rw [smul_smul, mul_div_cancel₀ s two_ne_zero, h2, norm_zero] at h3
    linarith
  have hlim : Tendsto (fun c : ℝ => ‖charFun μ ((s / 2) • t)‖ ^ 2) (𝓝[<] 1)
      (𝓝 (‖charFun μ ((s / 2) • t)‖ ^ 2)) := tendsto_const_nhds
  have hlim2 : Tendsto (fun c : ℝ => 3 / 4 * ‖charFun μ (c • (s / 2) • t)‖ ^ 2) (𝓝[<] 1)
      (𝓝 (3 / 4 * ‖charFun μ ((s / 2) • t)‖ ^ 2)) := by
    have : Continuous fun c : ℝ => 3 / 4 * ‖charFun μ (c • (s / 2) • t)‖ ^ 2 := by
      have := continuous_charFun (μ := μ)
      fun_prop
    have h1 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    rwa [one_smul] at h1
  have hle := le_of_tendsto_of_tendsto hlim hlim2 (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with c hc
    rw [hφ c hc ((s / 2) • t), norm_mul, mul_pow]
    nlinarith [hlow c hc, sq_nonneg ‖charFun μ (c • (s / 2) • t)‖])
  have hpos : 0 < ‖charFun μ ((s / 2) • t)‖ ^ 2 := pow_pos (norm_pos_iff.2 hne) 2
  linarith

/-- The factors `Y` of a self-decomposable law, also for `c = 0`. -/
theorem IsSelfDecomposable.exists_residual (h : IsSelfDecomposable μ) :
    ∃ ρ : ℝ → Measure E, (∀ c, IsProbabilityMeasure (ρ c)) ∧ ∀ c ∈ Ico (0 : ℝ) 1, ∀ t,
      charFun (ρ c) t = charFun μ t / charFun μ (c • t) := by
  have := h.isProbabilityMeasure
  have h1 : ∀ c : ℝ, ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ (c ∈ Ico (0 : ℝ) 1 → ∀ t,
      charFun ρ t = charFun μ t / charFun μ (c • t)) := fun c => by
    by_cases hc : c ∈ Ioo (0 : ℝ) 1
    · obtain ⟨ρ, hρ, h2⟩ := isSelfDecomposable_iff_charFun.1 h c hc
      refine ⟨ρ, hρ, fun _ t => ?_⟩
      rw [eq_div_iff (h.charFun_ne_zero _), mul_comm, ← h2]
    · refine ⟨μ, inferInstance, fun hc' t => ?_⟩
      have : c = 0 := by
        by_contra hne
        exact hc ⟨lt_of_le_of_ne hc'.1 (Ne.symm hne), hc'.2⟩
      simp [this]
  choose ρ hρ h2 using h1
  exact ⟨ρ, hρ, h2⟩

/-- A self-decomposable law is the law of `(X 0 + ⋯ + X n) / (n + 1)` for every `n`, for one sequence
of independent variables; the summands form a null array. -/
theorem IsSelfDecomposable.exists_array (h : IsSelfDecomposable μ) :
    ∃ P : ℕ → Measure E, ∃ _ : ∀ j, IsProbabilityMeasure (P j),
      (∀ (j n : ℕ) (t : E), charFun (affineLaw (P j) ((n : ℝ) + 1)⁻¹ 0) t =
        charFun μ ((((j : ℝ) + 1) / (n + 1)) • t) / charFun μ (((j : ℝ) / (n + 1)) • t)) ∧
      IsNullArray (fun (n : ℕ) j => affineLaw (P j) ((n : ℝ) + 1)⁻¹ 0) (fun n => Finset.range (n + 1))
        atTop := by
  have := h.isProbabilityMeasure
  obtain ⟨ρ, hρ, hφ⟩ := h.exists_residual
  refine ⟨fun j => affineLaw (ρ ((j : ℝ) / (j + 1))) ((j : ℝ) + 1) 0, fun j => inferInstance, ?_⟩
  have hcf : ∀ (j n : ℕ) (t : E), charFun (affineLaw (affineLaw (ρ ((j : ℝ) / (j + 1)))
      ((j : ℝ) + 1) 0) ((n : ℝ) + 1)⁻¹ 0) t =
        charFun μ ((((j : ℝ) + 1) / (n + 1)) • t) / charFun μ (((j : ℝ) / (n + 1)) • t) := fun j n t => by
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hmem : (j : ℝ) / (j + 1) ∈ Ico (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hj).2 (by linarith)⟩
    rw [charFun_affineLaw, charFun_affineLaw, hφ _ hmem, smul_smul, smul_smul]
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    congr 3
    field_simp
  refine ⟨hcf, isNullArray_of_charFun fun t ε hε => ?_⟩
  -- uniform continuity on the segment from `0` to `t`
  have hc : Continuous fun s : ℝ => charFun μ (s • t) :=
    (continuous_charFun (μ := μ)).comp (by fun_prop)
  obtain ⟨s₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one (α := ℝ)))
    hc.norm.continuousOn
  set m := ‖charFun μ (s₀ • t)‖
  have hm : 0 < m := norm_pos_iff.2 (h.charFun_ne_zero _)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hc.continuousOn
  obtain ⟨δ, hδ, hb⟩ := Metric.uniformContinuousOn_iff.1 huc (ε * m) (by positivity)
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hlim.eventually_lt_const hδ] with n hn j hj
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hjn : (j : ℝ) + 1 ≤ n + 1 := by have := Finset.mem_range.1 hj; exact_mod_cast this
  have hj1 : (j : ℝ) / (n + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn0).2 (by linarith)⟩
  have hj2 : ((j : ℝ) + 1) / (n + 1) ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hn0).2 hjn⟩
  have hne := h.charFun_ne_zero (((j : ℝ) / (n + 1)) • t)
  have h1 := hb _ hj2 _ hj1 (by
    rw [Real.dist_eq, ← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]; exact hn)
  have h2 : m ≤ ‖charFun μ (((j : ℝ) / (n + 1)) • t)‖ := hmin hj1
  rw [hcf, div_sub_one hne, norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
  rw [dist_eq_norm] at h1
  exact h1.le.trans (by gcongr)

theorem IsSelfDecomposable.prod_Ico (h : IsSelfDecomposable μ) {m n : ℕ} (hmn : m ≤ n) (t : E) :
    ∏ j ∈ Finset.Ico m n, charFun μ ((((j : ℝ) + 1) / n) • t) / charFun μ (((j : ℝ) / n) • t) =
      charFun μ (((n : ℝ) / n) • t) / charFun μ (((m : ℝ) / n) • t) := by
  have key : ∀ k, m ≤ k → ∏ j ∈ Finset.Ico m k, charFun μ ((((j : ℝ) + 1) / n) • t) /
      charFun μ (((j : ℝ) / n) • t) = charFun μ (((k : ℝ) / n) • t) / charFun μ (((m : ℝ) / n) • t) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rw [Finset.Ico_self, Finset.prod_empty, div_self (h.charFun_ne_zero _)]
    | succ k hk ih =>
      rw [Finset.prod_Ico_succ_top hk, ih, mul_comm, div_mul_div_cancel₀ (h.charFun_ne_zero _)]
      push_cast; rfl
  exact key n hmn

/-- The residual laws of a self-decomposable law are infinitely divisible. -/
theorem IsSelfDecomposable.exists_isInfinitelyDivisible (h : IsSelfDecomposable μ) {c : ℝ}
    (hc : c ∈ Ico (0 : ℝ) 1) : ∃ ρ : Measure E, IsInfinitelyDivisible ρ ∧
      ∀ t, charFun ρ t = charFun μ t / charFun μ (c • t) := by
  have := h.isProbabilityMeasure
  obtain ⟨P, hP, hcf, hnull⟩ := h.exists_array
  obtain ⟨ρ, hρ, hφ⟩ := h.exists_residual
  refine ⟨ρ c, isInfinitelyDivisible_iff.2 ?_, hφ c hc⟩
  set m : ℕ → ℕ := fun n => ⌊c * ((n : ℝ) + 1)⌋₊
  have hmn : ∀ n, m n ≤ n + 1 := fun n => Nat.floor_le_of_le (by
    push_cast; nlinarith [hc.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hnull' : IsNullArray (fun (n : ℕ) j => affineLaw (P j) ((n : ℝ) + 1)⁻¹ 0)
      (fun n => Finset.Ico (m n) (n + 1)) atTop := fun ε hε =>
    (hnull ε hε).mono fun n hn j hj => hn j (Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
  have hm : Tendsto (fun n => (m n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    have h1 := tendsto_nat_floor_mul_div_atTop (R := ℝ) hc.1
    exact h1.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine exists_hasLevyTriplet_of_tendsto_prod (a := fun _ => (0 : E)) hnull'.isSymmetrizedNullArray
    (Q := ⟨ρ c, hρ c⟩) fun t => ?_
  have h2 : ∀ n : ℕ, (∏ j ∈ Finset.Ico (m n) (n + 1), charFun (affineLaw (P j) ((n : ℝ) + 1)⁻¹ 0) t) *
      exp (-(⟪(0 : E), t⟫ * I)) = charFun μ t / charFun μ (((m n : ℝ) / ((n : ℝ) + 1)) • t) := fun n => by
    have h3 := h.prod_Ico (hmn n) t
    push_cast at h3
    simp only [hcf]
    rw [h3, div_self (by positivity), one_smul]
    simp
  simp only [h2]
  change Tendsto _ _ (𝓝 (charFun (ρ c) t))
  rw [hφ c hc]
  refine tendsto_const_nhds.div ?_ (h.charFun_ne_zero _)
  exact ((continuous_charFun (μ := μ)).tendsto _).comp (hm.smul_const t)

/-- **Self-decomposable laws are infinitely divisible.** -/
theorem IsSelfDecomposable.isInfinitelyDivisible (h : IsSelfDecomposable μ) :
    IsInfinitelyDivisible μ := by
  have := h.isProbabilityMeasure
  obtain ⟨ρ, hρ, h1⟩ := h.exists_isInfinitelyDivisible (c := 0) ⟨le_rfl, one_pos⟩
  have := hρ.isProbabilityMeasure
  have : ρ = μ := Measure.ext_of_charFun (funext fun t => by rw [h1]; simp)
  exact this ▸ hρ

end InfinitelyDivisible
