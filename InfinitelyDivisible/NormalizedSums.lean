/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.LocalLimit
import InfinitelyDivisible.SelfDecomposable

/-!
# Limits of normalized sums of independent variables

The self-decomposable laws are exactly the limits of `r n • (X 0 + ⋯ + X n) - c n` for independent
variables `X j` such that the variables `r n • X j`, `j ≤ n`, form a null array
(`isSelfDecomposable_iff_exists_sum`, due to Lévy). In particular limits of normalized sums of
independent and identically distributed variables, and so all stable laws, are self-decomposable. See
Gnedenko and Kolmogorov (1968), §29, Theorem 1.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] in
theorem charFun_affineLaw_zero (μ : Measure E) (r : ℝ) (t : E) :
    charFun (affineLaw μ r 0) t = charFun μ (r • t) := by
  rw [charFun_affineLaw]; simp

/-- Row indices whose scales approach a given multiple of the last scale. -/
theorem exists_intermediate_scale {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (h0 : Tendsto r atTop (𝓝 0))
    (hratio : Tendsto (fun n => r (n + 1) / r n) atTop (𝓝 1)) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    ∃ m : ℕ → ℕ, (∀ n, m n ≤ n) ∧ Tendsto m atTop atTop ∧
      Tendsto (fun n => r n / r (m n)) atTop (𝓝 c) := by
  classical
  have hex : ∀ n, ∃ m, m ≤ n ∧ ∀ k, m ≤ k → k ≤ n → r k ≤ r n / c := fun n =>
    ⟨n, le_rfl, fun k h1 h2 => by
      rw [le_antisymm h2 h1, le_div_iff₀ hc.1]; nlinarith [hr n, hc.2]⟩
  set m : ℕ → ℕ := fun n => Nat.find (hex n)
  have hm : ∀ n, m n ≤ n ∧ ∀ k, m n ≤ k → k ≤ n → r k ≤ r n / c := fun n => Nat.find_spec (hex n)
  have hm1 : ∀ n, r (m n) ≤ r n / c := fun n => (hm n).2 _ le_rfl (hm n).1
  have hm2 : ∀ n k, m n = k + 1 → r n / c < r k := fun n k hk => by
    by_contra! hle
    refine Nat.find_min (hex n) (m := k) (by change k < m n; omega) ⟨by have := (hm n).1; omega, ?_⟩
    intro i h1 h2
    rcases h1.eq_or_lt with rfl | h1
    · exact hle
    · exact (hm n).2 i (by omega) h2
  have h0' : Tendsto (fun n => r n / c) atTop (𝓝 0) := by simpa using h0.div_const c
  have hmt : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun K => ?_
    have h1 : ∀ᶠ n in atTop, ∀ k ∈ Finset.range K, r n / c < r k :=
      (Finset.eventually_all _).2 fun k _ => h0'.eventually_lt_const (hr k)
    filter_upwards [h1] with n hn
    by_contra! hlt
    exact absurd (hm1 n) (not_le.2 (hn _ (Finset.mem_range.2 hlt)))
  refine ⟨m, fun n => (hm n).1, hmt, ?_⟩
  -- the upper bound
  have h2 : Tendsto (fun n => c * (r (m n - 1 + 1) / r (m n - 1))⁻¹) atTop (𝓝 c) := by
    have := ((hratio.comp ((tendsto_sub_atTop_nat 1).comp hmt)).inv₀ one_ne_zero).const_mul c
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n => ?_) ?_
  · have := hm1 n
    rw [le_div_iff₀ hc.1] at this
    rw [le_div_iff₀ (hr _)]; linarith
  · filter_upwards [hmt.eventually_ge_atTop 1] with n hn
    have h3 : m n - 1 + 1 = m n := by omega
    have h4 := hm2 n (m n - 1) h3.symm
    rw [div_lt_iff₀ hc.1] at h4
    rw [h3, inv_div, ← mul_div_assoc]
    gcongr
    · exact (hr _).le
    · linarith

section Sums

variable {μ : Measure E} {P : ℕ → Measure E} [∀ j, IsProbabilityMeasure (P j)] {r : ℕ → ℝ}
  {c : ℕ → E}

/-- The scales of normalized sums with a nondegenerate limit tend to zero. -/
theorem tendsto_scale_zero [IsProbabilityMeasure μ] (hμ : IsNondegenerate μ) (hr : ∀ n, 0 < r n)
    (hnull : IsNullArray (fun (n : ℕ) j => affineLaw (P j) (r n) 0) (fun n => Finset.range (n + 1)) atTop)
    (h : ∀ t, Tendsto (fun n => (∏ j ∈ Finset.range (n + 1), charFun (affineLaw (P j) (r n) 0) t) *
      exp (-(⟪c n, t⟫ * I))) atTop (𝓝 (charFun μ t))) : Tendsto r atTop (𝓝 0) := by
  by_contra hcon
  obtain ⟨η, hη, hfr⟩ : ∃ η > 0, ∃ᶠ n in atTop, η ≤ r n := by
    rw [Metric.tendsto_nhds] at hcon
    push Not at hcon
    obtain ⟨η, hη, h1⟩ := hcon
    refine ⟨η, hη, h1.mono fun n hn => ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr n)] at hn
  -- all variables vanish
  have hzero : ∀ j, ∀ᵐ x ∂(P j), x = 0 := fun j => by
    have h1 : ∀ k : ℕ, ∀ᵐ x ∂(P j), ‖x‖ < 1 / ((k : ℝ) + 1) := fun k => by
      set s : ℝ := 1 / ((k : ℝ) + 1)
      have hs : 0 < s := by positivity
      have h2 : (P j).real {x | s ≤ ‖x‖} = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
        obtain ⟨n, h3, h4, h5⟩ := (hfr.and_eventually
          ((hnull (min ε (η * s)) (by positivity)).and (eventually_ge_atTop j))).exists
        have h6 := h4 j (Finset.mem_range.2 (by omega))
        change ((P j).map fun x => r n • x + 0).real {x | min ε (η * s) ≤ ‖x‖} ≤ _ at h6
        rw [map_measureReal_apply (measurable_affine _ _)
          (isClosed_le continuous_const continuous_norm).measurableSet] at h6
        rw [zero_add]
        refine (measureReal_mono ?_).trans (h6.trans (min_le_left _ _))
        intro x hx
        have hx : s ≤ ‖x‖ := hx
        change min ε (η * s) ≤ ‖r n • x + 0‖
        rw [add_zero, norm_smul, Real.norm_of_nonneg (hr n).le]
        exact (min_le_right _ _).trans (mul_le_mul h3 hx hs.le (hr n).le)
      rw [ae_iff]
      have h3 : {x : E | ¬‖x‖ < s} = {x | s ≤ ‖x‖} := by ext x; simp
      rw [h3]
      exact (measureReal_eq_zero_iff).1 h2
    filter_upwards [ae_all_iff.2 h1] with x hx
    by_contra hne
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hne)
    exact absurd (hx k) (not_lt.2 hk.le)
  have hone : ∀ j t, charFun (P j) t = 1 := fun j t => by
    rw [charFun_apply, integral_congr_ae (g := fun _ => 1) ((hzero j).mono fun x hx => by simp [hx])]
    simp
  obtain ⟨x, hx⟩ := exists_eq_dirac_of_norm_charFun_eq_one (μ := μ) fun t => by
    refine tendsto_nhds_unique (h t).norm ?_
    simp only [charFun_affineLaw_zero, hone, Finset.prod_const_one, one_mul, ← neg_mul,
      ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    exact tendsto_const_nhds
  exact hμ x hx

/-- Consecutive scales of normalized sums with a nondegenerate limit are asymptotically equal. -/
theorem tendsto_scale_ratio [IsProbabilityMeasure μ] (hμ : IsNondegenerate μ) (hr : ∀ n, 0 < r n)
    (hnull : IsNullArray (fun (n : ℕ) j => affineLaw (P j) (r n) 0) (fun n => Finset.range (n + 1)) atTop)
    (h : ∀ t, Tendsto (fun n => (∏ j ∈ Finset.range (n + 1), charFun (affineLaw (P j) (r n) 0) t) *
      exp (-(⟪c n, t⟫ * I))) atTop (𝓝 (charFun μ t))) :
    Tendsto (fun n => r (n + 1) / r n) atTop (𝓝 1) := by
  choose Λ hΛ using fun n => exists_law_rowSum (fun j => affineLaw (P j) (r n) 0)
    (Finset.range (n + 1)) (c n)
  set ρ : ℕ → ℝ := fun n => r (n + 1) / r n
  have hρ : ∀ n, 0 < ρ n := fun n => div_pos (hr _) (hr n)
  have hρr : ∀ n (t : E), r n • ρ n • t = r (n + 1) • t := fun n t => by
    rw [smul_smul, mul_div_cancel₀ _ (hr n).ne']
  have h1 : ∀ t, Tendsto (fun n => charFun (Λ n : Measure E) t) atTop (𝓝 (charFun μ t)) :=
    fun t => (h t).congr fun n => (hΛ n t).symm
  have hlast : ∀ t, Tendsto (fun n => charFun (P (n + 1)) (r (n + 1) • t)) atTop (𝓝 1) := fun t => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h2 := (tendsto_add_atTop_nat 1).eventually
      (hnull.norm_charFun_sub_one_le t (half_pos hε))
    filter_upwards [h2] with n hn
    have h3 := hn (n + 1) (Finset.mem_range.2 (by omega))
    rw [charFun_affineLaw_zero] at h3
    rw [dist_eq_norm]; linarith
  have h2 : ∀ t, Tendsto (fun n => charFun (affineLaw (Λ n : Measure E) (ρ n)
      (ρ n • c n - c (n + 1))) t) atTop (𝓝 (charFun μ t)) := fun t => by
    have h3 := ((h1 t).comp (tendsto_add_atTop_nat 1)).div (hlast t) one_ne_zero
    rw [div_one] at h3
    refine h3.congr' ?_
    filter_upwards [(hlast t).eventually_ne one_ne_zero] with n hn
    simp only [Pi.div_apply, Function.comp_apply]
    rw [charFun_affineLaw, hΛ, hΛ, Finset.prod_range_succ _ (n + 1)]
    simp only [charFun_affineLaw_zero, hρr]
    rw [div_eq_iff hn, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    have h4 : exp (-(⟪c (n + 1), t⟫ * I)) = exp ((ρ n * ⟪c n, t⟫ - ⟪c (n + 1), t⟫ : ℝ) * I) *
        exp (-((ρ n * ⟪c n, t⟫ : ℝ) * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h4]; ring
  obtain ⟨ρ₀, hρ₀, c₀, h3, -, h4⟩ := convergence_of_types (P := Λ) (Q := ⟨μ, inferInstance⟩)
    (Q' := ⟨μ, inferInstance⟩) hρ h1 h2 hμ hμ
  have h5 : affineLaw μ ρ₀ c₀ = affineLaw μ 1 0 := by rw [affineLaw_one_zero]; exact h4.symm
  rwa [(affine_unique hμ hρ₀ one_pos h5).1] at h3

/-- **Limits of normalized sums of independent variables are self-decomposable.** -/
theorem isSelfDecomposable_of_tendsto_sum [IsProbabilityMeasure μ] (hr : ∀ n, 0 < r n)
    (hnull : IsNullArray (fun (n : ℕ) j => affineLaw (P j) (r n) 0) (fun n => Finset.range (n + 1)) atTop)
    (h : ∀ t, Tendsto (fun n => (∏ j ∈ Finset.range (n + 1), charFun (affineLaw (P j) (r n) 0) t) *
      exp (-(⟪c n, t⟫ * I))) atTop (𝓝 (charFun μ t))) : IsSelfDecomposable μ := by
  by_cases hμ : IsNondegenerate μ
  swap
  · unfold IsNondegenerate at hμ
    push Not at hμ
    obtain ⟨x, rfl⟩ := hμ
    exact isSelfDecomposable_dirac x
  have h0 := tendsto_scale_zero hμ hr hnull h
  have hratio := tendsto_scale_ratio hμ hr hnull h
  have hne : ∀ t, charFun μ t ≠ 0 := by
    obtain ⟨b, C, ν, hν⟩ := exists_hasLevyTriplet_of_tendsto_prod hnull.isSymmetrizedNullArray
      (Q := ⟨μ, inferInstance⟩) h
    intro t
    have := hν.charFun_eq t
    change charFun μ t = _ at this
    rw [this]; exact Complex.exp_ne_zero _
  choose Λ hΛ using fun n => exists_law_rowSum (fun j => affineLaw (P j) (r n) 0)
    (Finset.range (n + 1)) (c n)
  have h1 : ∀ t, Tendsto (fun n => charFun (Λ n : Measure E) t) atTop (𝓝 (charFun μ t)) :=
    fun t => (h t).congr fun n => (hΛ n t).symm
  refine isSelfDecomposable_iff_charFun.2 fun a ha => ?_
  obtain ⟨m, hmn, hmt, hma⟩ := exists_intermediate_scale hr h0 hratio ha
  set ρ : ℕ → ℝ := fun n => r n / r (m n)
  have hρr : ∀ n (t : E), r (m n) • ρ n • t = r n • t := fun n t => by
    rw [smul_smul, mul_div_cancel₀ _ (hr _).ne']
  choose G hG using fun n => exists_law_rowSum (fun j => affineLaw (P j) (r n) 0)
    (Finset.Ico (m n + 1) (n + 1)) (c n - ρ n • c (m n))
  have hfac : ∀ n t, charFun (Λ n : Measure E) t =
      charFun (Λ (m n) : Measure E) (ρ n • t) * charFun (G n : Measure E) t := fun n t => by
    rw [hΛ, hΛ, hG, ← Finset.prod_range_mul_prod_Ico _ (Nat.succ_le_succ (hmn n))]
    simp only [charFun_affineLaw_zero, hρr]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    have h4 : exp (-(⟪c n, t⟫ * I)) = exp (-((ρ n * ⟪c (m n), t⟫ : ℝ) * I)) *
        exp (-((⟪c n, t⟫ - ρ n * ⟪c (m n), t⟫ : ℝ) * I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h4]; ring
  have h2 : ∀ t, Tendsto (fun n => charFun (Λ (m n) : Measure E) (ρ n • t)) atTop
      (𝓝 (charFun μ (a • t))) := fun t =>
    tendsto_charFun_of_tendsto (P := Λ ∘ m) (Q := ⟨μ, inferInstance⟩) (fun t => (h1 t).comp hmt)
      (hma.smul_const t)
  have h3 : ∀ t, Tendsto (fun n => charFun (G n : Measure E) t) atTop
      (𝓝 (charFun μ t / charFun μ (a • t))) := fun t => by
    refine ((h1 t).div (h2 t) (hne _)).congr' ?_
    filter_upwards [(h2 t).eventually_ne (hne _)] with n hn
    rw [Pi.div_apply, hfac, mul_div_cancel_left₀ _ hn]
  have hcont : Continuous fun t : E => charFun μ t / charFun μ (a • t) := by
    have hc := continuous_charFun (μ := μ)
    exact hc.div (hc.comp (continuous_const_smul a)) fun t => hne _
  obtain ⟨Q, hQ, -⟩ := exists_probabilityMeasure_of_tendsto_charFun hcont.continuousAt h3
  refine ⟨Q, inferInstance, fun t => ?_⟩
  rw [congrFun hQ t, mul_div_cancel₀ _ (hne _)]

end Sums

/-- **Lévy's characterization of the class `L`**: the self-decomposable laws are the limits of
normalized sums of independent variables that form a null array. -/
theorem isSelfDecomposable_iff_exists_sum {μ : Measure E} [IsProbabilityMeasure μ] :
    IsSelfDecomposable μ ↔ ∃ (P : ℕ → Measure E) (_ : ∀ j, IsProbabilityMeasure (P j)) (r : ℕ → ℝ)
      (c : ℕ → E), (∀ n, 0 < r n) ∧
      IsNullArray (fun (n : ℕ) j => affineLaw (P j) (r n) 0) (fun n => Finset.range (n + 1)) atTop ∧
      ∀ t, Tendsto (fun n => (∏ j ∈ Finset.range (n + 1), charFun (affineLaw (P j) (r n) 0) t) *
        exp (-(⟪c n, t⟫ * I))) atTop (𝓝 (charFun μ t)) := by
  constructor
  · intro h
    obtain ⟨P, hP, hcf, hnull⟩ := h.exists_array
    refine ⟨P, hP, fun n => ((n : ℝ) + 1)⁻¹, fun _ => 0, fun n => by positivity, hnull, fun t => ?_⟩
    refine tendsto_const_nhds.congr fun n => ?_
    have h3 := h.prod_Ico (Nat.zero_le (n + 1)) t
    push_cast at h3
    simp only [hcf]
    rw [Finset.range_eq_Ico, h3, div_self (by positivity), one_smul]
    simp
  · rintro ⟨P, hP, r, c, hr, hnull, h⟩
    exact isSelfDecomposable_of_tendsto_sum hr hnull h

/-- Limits of normalized sums of independent and identically distributed variables are
self-decomposable. -/
theorem AttractedTo.isSelfDecomposable {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {r : ℕ → ℝ} {c : ℕ → E} (h : AttractedTo P Q r c) (hr : ∀ n, 0 < r n) :
    IsSelfDecomposable Q := by
  by_cases hQ : IsNondegenerate Q
  swap
  · unfold IsNondegenerate at hQ
    push Not at hQ
    obtain ⟨x, rfl⟩ := hQ
    exact isSelfDecomposable_dirac x
  have h0 := h.tendsto_zero hQ hr
  have hmap : ∀ s : ℝ, affineLaw P s 0 = P.map (s • ·) := fun s => by simp [affineLaw]
  refine isSelfDecomposable_of_tendsto_sum (P := fun _ => P) (r := fun n => r (n + 1))
    (c := fun n => -c (n + 1)) (fun n => hr _) ?_ fun t => ?_
  · simp only [hmap]
    exact isNullArray_iidArray (r := fun n => r (n + 1)) (fun n => hr _)
      (h0.comp (tendsto_add_atTop_nat 1))
  · simp only [hmap]
    exact (attractedTo_iff_prod.1 h t).comp (tendsto_add_atTop_nat 1)

/-- **Stable laws are self-decomposable.** -/
theorem IsStable.isSelfDecomposable {Q : Measure E} (hQ : IsStable Q) : IsSelfDecomposable Q := by
  have := hQ.isProbabilityMeasure
  obtain ⟨r, c, hr, h⟩ := hQ.exists_attractedTo_self
  exact h.isSelfDecomposable hr

end InfinitelyDivisible
