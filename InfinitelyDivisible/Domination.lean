/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.NormalAttraction

/-!
# Bounds for the characteristic functions of normalized sums

Suppose that normalized sums of independent copies of `P` converge to a stable law `Q` that is not
concentrated on a hyperplane. Near the origin the powers `‖charFun P (r n • u)‖ ^ n` then have a bound
that decreases faster than any power of `‖u‖` and does not depend on `n`
(`AttractedTo.exists_domination`). The same bound serves all stable limits, Gaussian limits with infinite
variance included, because it uses only the relation `‖charFun Q u‖ ^ 2 = ‖charFun Q (a • u)‖`.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Characteristic functions of modulus one -/

omit [FiniteDimensional ℝ E] in
/-- If `‖charFun μ t‖ = 1`, then `exp(i⟪x, t⟫)` is almost surely constant. -/
theorem ae_exp_eq_of_norm_charFun_eq_one {μ : Measure E} [IsProbabilityMeasure μ] {t : E}
    (h : ‖charFun μ t‖ = 1) : ∀ᵐ x ∂μ, exp (⟪x, t⟫ * I) = charFun μ t := by
  set z := charFun μ t with hz
  have hi : Integrable (fun x : E => exp (⟪x, t⟫ * I)) μ :=
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have hn : ∀ x, Complex.normSq (exp (⟪x, t⟫ * I) - z) =
      2 - 2 * (exp (⟪x, t⟫ * I) * (starRingEnd ℂ) z).re := fun x => by
    rw [Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h,
      Complex.norm_exp_ofReal_mul_I]
    ring
  have hre : Integrable (fun x => (exp (⟪x, t⟫ * I) * (starRingEnd ℂ) z).re) μ :=
    (hi.mul_const _).re
  have h0 : ∫ x, Complex.normSq (exp (⟪x, t⟫ * I) - z) ∂μ = 0 := by
    simp_rw [hn]
    rw [integral_sub (integrable_const _) (hre.const_mul 2), integral_const_mul]
    have : ∫ x, (exp (⟪x, t⟫ * I) * (starRingEnd ℂ) z).re ∂μ = 1 := by
      have h1 := integral_re (hi.mul_const ((starRingEnd ℂ) z))
      simp only [RCLike.re_to_complex] at h1
      rw [h1, integral_mul_const, ← charFun_apply, ← hz, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, h]
      norm_num
    rw [this]; simp
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => Complex.normSq_nonneg _) (by
    simp_rw [hn]; exact (integrable_const _).sub (hre.const_mul 2))).1 h0
  filter_upwards [h2] with x hx
  exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 hx)

omit [FiniteDimensional ℝ E] in
theorem charFun_add_of_norm_eq_one {μ : Measure E} [IsProbabilityMeasure μ] {t : E}
    (h : ‖charFun μ t‖ = 1) (u : E) : charFun μ (t + u) = charFun μ t * charFun μ u := by
  rw [charFun_apply (t + u), charFun_apply u, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_exp_eq_of_norm_charFun_eq_one h] with x hx
  rw [← hx, ← Complex.exp_add, inner_add_right]
  congr 1; push_cast; ring

/-- The arguments at which a characteristic function has modulus one form a subgroup. -/
def charFunNormOneSubgroup (μ : Measure E) [IsProbabilityMeasure μ] : AddSubgroup E where
  carrier := {t | ‖charFun μ t‖ = 1}
  zero_mem' := by simp
  add_mem' := fun {s t} hs ht => by
    simp only [mem_ofPred_eq] at *
    rw [charFun_add_of_norm_eq_one hs, norm_mul, hs, ht, one_mul]
  neg_mem' := fun {t} ht => by simpa using ht

/-- A law is full if it is not concentrated on a hyperplane. -/
def IsFull (μ : Measure E) : Prop := ∀ t : E, t ≠ 0 → ∀ c : ℝ, ¬ ∀ᵐ x ∂μ, ⟪x, t⟫ = c

omit [FiniteDimensional ℝ E] in
theorem charFun_map_inner (μ : Measure E) (t : E) (s : ℝ) :
    charFun (μ.map fun x => ⟪x, t⟫) s = charFun μ (s • t) := by
  rw [charFun_apply_real, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)),
    charFun_apply]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [inner_smul_right]; push_cast; rfl

/-- If `‖charFun μ‖ = 1` at nonzero multiples of `t` arbitrarily close to zero, then `μ` lies on a
hyperplane orthogonal to `t`. -/
theorem IsFull.not_frequently {μ : Measure E} [IsProbabilityMeasure μ] (hμ : IsFull μ) {t : E}
    (ht : t ≠ 0) (h : ∀ ε > 0, ∃ s : ℝ, 0 < s ∧ s < ε ∧ ‖charFun μ (s • t)‖ = 1) : False := by
  set ρ := μ.map fun x => ⟪x, t⟫
  have hρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hd : Dense ((charFunNormOneSubgroup ρ : AddSubgroup ℝ) : Set ℝ) :=
    AddSubgroup.dense_of_not_isolated_zero _ fun ε hε => by
      obtain ⟨s, h0, h1, h2⟩ := h ε hε
      exact ⟨s, by change ‖charFun ρ s‖ = 1; rwa [charFun_map_inner], h0, h1⟩
  have hc : IsClosed {s : ℝ | ‖charFun ρ s‖ = 1} :=
    isClosed_eq continuous_charFun.norm continuous_const
  have hall : ∀ s, ‖charFun ρ s‖ = 1 := fun s => by
    have := hd.closure_eq ▸ mem_univ s
    exact hc.closure_subset this
  obtain ⟨c, hcρ⟩ := exists_eq_dirac_of_norm_charFun_eq_one hall
  refine hμ t ht c ?_
  have h1 : ∀ᵐ y ∂ρ, y = c := by rw [hcρ, ae_dirac_eq]; simp
  exact ae_of_ae_map (by fun_prop) h1

/-! ### Stable laws -/

theorem IsStable.norm_charFun_lt_one {Q : Measure E} (hQ : IsStable Q) (hf : IsFull Q) {t : E}
    (ht : t ≠ 0) : ‖charFun Q t‖ < 1 := by
  have := hQ.isProbabilityMeasure
  refine lt_of_le_of_ne (norm_charFun_le_one t) fun h1 => ?_
  obtain ⟨a, ha, c, hac⟩ := hQ.exists_affine 2 two_ne_zero
  have hsq : ∀ u, ‖charFun Q u‖ ^ 2 = ‖charFun Q (a • u)‖ := fun u => by
    rw [← norm_pow, ← charFun_convPow, hac, norm_charFun_affineLaw]
  have hup : ∀ k : ℕ, ‖charFun Q (a ^ k • t)‖ = 1 := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ', mul_smul, ← hsq, ih, one_pow]
  have hdn : ∀ k : ℕ, ‖charFun Q ((a⁻¹) ^ k • t)‖ = 1 := fun k => by
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have h2 := hsq ((a⁻¹) ^ (k + 1) • t)
      rw [smul_smul, pow_succ' a⁻¹, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul, ih] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [pow_succ' a⁻¹]; exact h2)
  rcases lt_trichotomy a 1 with h | h | h
  · refine hf.not_frequently ht fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε h
    exact ⟨a ^ k, by positivity, hk, hup k⟩
  · -- then the modulus takes only the values zero and one
    have h01 : ∀ u, ‖charFun Q u‖ = 0 ∨ ‖charFun Q u‖ = 1 := fun u => by
      have := hsq u
      rw [h, one_smul] at this
      have h3 : ‖charFun Q u‖ * (‖charFun Q u‖ - 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact Or.inl h4
      · exact Or.inr (by linarith)
    obtain ⟨δ, hδ, hb⟩ := exists_ball_charFun_ne_zero Q
    refine hf.not_frequently ht fun ε hε => ?_
    have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
    refine ⟨min (ε / 2) (δ / (2 * ‖t‖)), by positivity, (min_le_left _ _).trans_lt (by linarith), ?_⟩
    refine (h01 _).resolve_left (norm_ne_zero_iff.2 (hb _ ?_))
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ δ / (2 * ‖t‖) * ‖t‖ := by gcongr; exact min_le_right _ _
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  · refine hf.not_frequently ht fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ h)
    exact ⟨(a⁻¹) ^ k, by positivity, hk, hdn k⟩

/-- For a full stable law, squaring the modulus of the characteristic function is a dilation by a
factor larger than one, and the modulus is positive. -/
theorem IsStable.exists_dilation [Nontrivial E] {Q : Measure E} (hQ : IsStable Q) (hf : IsFull Q) :
    ∃ a : ℝ, 1 < a ∧ (∀ u, ‖charFun Q u‖ ^ 2 = ‖charFun Q (a • u)‖) ∧ ∀ u, 0 < ‖charFun Q u‖ := by
  have := hQ.isProbabilityMeasure
  obtain ⟨a, ha, c, hac⟩ := hQ.exists_affine 2 two_ne_zero
  have hsq : ∀ u, ‖charFun Q u‖ ^ 2 = ‖charFun Q (a • u)‖ := fun u => by
    rw [← norm_pow, ← charFun_convPow, hac, norm_charFun_affineLaw]
  have hup : ∀ (k : ℕ) u, ‖charFun Q u‖ ^ (2 ^ k) = ‖charFun Q (a ^ k • u)‖ := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro u; rw [pow_succ, pow_mul, ih, hsq, smul_smul, pow_succ']
  obtain ⟨t, ht⟩ := exists_ne (0 : E)
  have ha1 : 1 < a := by
    by_contra! hle
    have h0 : Tendsto (fun k : ℕ => ‖charFun Q t‖ ^ (2 ^ k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (hQ.norm_charFun_lt_one hf ht)).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    rcases hle.lt_or_eq with h | h
    · have h1 : Tendsto (fun k : ℕ => ‖charFun Q (a ^ k • t)‖) atTop (𝓝 ‖charFun Q ((0 : ℝ) • t)‖) :=
        ((continuous_charFun.comp (continuous_id.smul continuous_const)).norm.tendsto (0 : ℝ)).comp
          (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le h)
      have := tendsto_nhds_unique (h0.congr fun k => hup k t) h1
      simp at this
    · -- the characteristic function would vanish away from zero
      have hz : ∀ u : E, u ≠ 0 → ‖charFun Q u‖ = 0 := fun u hu => by
        have h1 := hsq u
        rw [h, one_smul] at h1
        have h2 := hQ.norm_charFun_lt_one hf hu
        have h3 : ‖charFun Q u‖ * (1 - ‖charFun Q u‖) = 0 := by nlinarith
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact h4
        · linarith
      obtain ⟨δ, hδ, hb⟩ := exists_ball_charFun_ne_zero Q
      have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
      have hmem : (δ / (2 * ‖t‖)) • t ∈ Metric.ball (0 : E) δ := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
        have : δ / (2 * ‖t‖) * ‖t‖ = δ / 2 := by field_simp
        linarith
      exact norm_ne_zero_iff.2 (hb _ hmem) (hz _ (smul_ne_zero (by positivity) ht))
  refine ⟨a, ha1, hsq, fun u => ?_⟩
  obtain ⟨δ, hδ, hb⟩ := exists_ball_charFun_ne_zero Q
  have h1 : Tendsto (fun k : ℕ => (a⁻¹) ^ k • u) atTop (𝓝 ((0 : ℝ) • u)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ha1)).smul_const u
  rw [zero_smul] at h1
  obtain ⟨k, hk⟩ := (h1.eventually (Metric.ball_mem_nhds 0 hδ)).exists
  have h2 := hup k ((a⁻¹) ^ k • u)
  rw [smul_smul, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, one_smul] at h2
  rw [← h2]
  exact pow_pos (norm_pos_iff.2 (hb _ hk)) _

/-! ### Scales -/

/-- Scales that tend to zero slowly come within a factor of two of every small number. -/
theorem exists_scale {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (h0 : Tendsto r atTop (𝓝 0))
    (hratio : Tendsto (fun n => r (n + 1) / r n) atTop (𝓝 1)) (K : ℕ) :
    ∃ ε > 0, ∀ s, 0 < s → s ≤ ε → ∃ m ≥ K, r m ≤ s ∧ s ≤ 2 * r m := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hratio.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  set M := max K N
  refine ⟨r M / 2, half_pos (hr M), fun s hs hsM => ?_⟩
  have hex : ∃ m, M ≤ m ∧ r m ≤ s := by
    obtain ⟨m, hm⟩ := ((eventually_ge_atTop M).and (h0.eventually (gt_mem_nhds hs))).exists
    exact ⟨m, hm.1, hm.2.le⟩
  have h1 := Nat.find_spec hex
  set m := Nat.find hex
  refine ⟨m, (le_max_left _ _).trans h1.1, h1.2, ?_⟩
  have hne : m ≠ M := fun h => by
    have := h1.2; rw [h] at this; linarith [hr M]
  have hlt : M < m := lt_of_le_of_ne h1.1 (Ne.symm hne)
  have h2 := Nat.find_min hex (m := m - 1) (by omega)
  have h3 : s < r (m - 1) := by
    by_contra! h; exact h2 ⟨by omega, h⟩
  have h4 := hN (m - 1) ((le_max_right K N).trans (by omega))
  rw [show m - 1 + 1 = m by omega, lt_div_iff₀ (hr _)] at h4
  linarith

variable {P Q : Measure E} [IsProbabilityMeasure P] {r : ℕ → ℝ} {c : ℕ → E}

theorem norm_charFun_normalized (P : Measure E) [IsProbabilityMeasure P] (r : ℝ) (c : E) (n : ℕ)
    (t : E) : ‖charFun (affineLaw (convPow P n) r c) t‖ = ‖charFun P (r • t)‖ ^ n := by
  rw [norm_charFun_affineLaw, charFun_convPow, norm_pow]

theorem AttractedTo.tendsto_norm_pow [IsProbabilityMeasure Q] (h : AttractedTo P Q r c) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {u : ℕ → E} {u₀ : E} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun k => ‖charFun P (r (m k) • u k)‖ ^ m k) atTop (𝓝 ‖charFun Q u₀‖) := by
  have := (tendsto_charFun_of_tendsto
    (P := fun k => ⟨affineLaw (convPow P (m k)) (r (m k)) (c (m k)), inferInstance⟩)
    (Q := ⟨Q, inferInstance⟩) (fun t => (h t).comp hm) hu).norm
  simpa only [ProbabilityMeasure.coe_mk, norm_charFun_normalized] using this

theorem IsFull.isNondegenerate [Nontrivial E] (hf : IsFull Q) : IsNondegenerate Q := fun x hx => by
  obtain ⟨t, ht⟩ := exists_ne (0 : E)
  refine hf t ht ⟪x, t⟫ ?_
  rw [hx, ae_dirac_eq]; simp

/-- Close to the origin, dilation by `a` raises `-log ‖charFun P‖` by a factor of at least `3 / 2`. -/
theorem AttractedTo.exists_dilation_bound [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) {a : ℝ}
    (hsq : ∀ u, ‖charFun Q u‖ ^ 2 = ‖charFun Q (a • u)‖) (hpos : ∀ u, 0 < ‖charFun Q u‖) :
    ∃ ε > 0, ∀ t : E, ‖t‖ ≤ ε → ‖charFun P (a • t)‖ ^ 2 ≤ ‖charFun P t‖ ^ 3 := by
  have := hQ.isProbabilityMeasure
  have hnd := hf.isNondegenerate
  have h0 := h.tendsto_zero hnd hr
  have hratio := h.tendsto_ratio hnd hr
  by_contra! hcon
  choose ε hε hscale using fun K => exists_scale hr h0 hratio K
  choose t ht hlt using fun k : ℕ => hcon (ε k) (hε k)
  have ht0 : ∀ k, t k ≠ 0 := fun k hk => by
    have := hlt k; rw [hk] at this; simp at this
  choose m hmk hm1 hm2 using fun k => hscale k ‖t k‖ (norm_pos_iff.2 (ht0 k)) (ht k)
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono hmk tendsto_id
  set u : ℕ → E := fun k => (r (m k))⁻¹ • t k
  have hun : ∀ k, ‖u k‖ = ‖t k‖ / r (m k) := fun k => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hr _).le, inv_mul_eq_div]
  have hu1 : ∀ k, 1 ≤ ‖u k‖ := fun k => by rw [hun, le_div_iff₀ (hr _), one_mul]; exact hm1 k
  have hu2 : ∀ k, ‖u k‖ ≤ 2 := fun k => by rw [hun, div_le_iff₀ (hr _)]; exact hm2 k
  obtain ⟨u₀, -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : E) 2).tendsto_subseq
    (fun k => mem_closedBall_zero_iff.2 (hu2 k))
  have hu0 : u₀ ≠ 0 := norm_pos_iff.1 (one_pos.trans_le
    (ge_of_tendsto' hlim.norm fun k => hu1 _))
  have hmσ : Tendsto (fun k => m (σ k)) atTop atTop := hm.comp hσ.tendsto_atTop
  have l1 := h.tendsto_norm_pow hmσ hlim
  have l2 := h.tendsto_norm_pow hmσ (hlim.const_smul a)
  have hru : ∀ k, r (m k) • u k = t k := fun k => by
    simp only [u, smul_smul, mul_inv_cancel₀ (hr _).ne', one_smul]
  have h3 := le_of_tendsto_of_tendsto' (l1.pow 3) (l2.pow 2) fun k => by
    simp only [Function.comp_apply]
    rw [smul_comm (r _) a, hru, ← pow_mul, ← pow_mul, mul_comm _ 3, mul_comm _ 2, pow_mul, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (hlt _).le _
  rw [← hsq] at h3
  have h4 := hQ.norm_charFun_lt_one hf hu0
  have h5 := hpos u₀
  have h6 : 0 < ‖charFun Q u₀‖ ^ 3 := by positivity
  nlinarith

/-- A uniform bound below one on spherical shells. -/
theorem AttractedTo.exists_shell_bound (h : AttractedTo P Q r c) (hQ : IsStable Q) (hf : IsFull Q)
    (a : ℝ) : ∃ κ, 0 < κ ∧ κ < 1 ∧ ∃ N, ∀ n ≥ N, ∀ u : E, 1 ≤ ‖u‖ → ‖u‖ ≤ a →
      ‖charFun P (r n • u)‖ ^ n ≤ κ := by
  have := hQ.isProbabilityMeasure
  by_contra! hcon
  have hκ : ∀ k : ℕ, 0 < 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) < 1 := fun k => by
    have : 1 / ((k : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    exact ⟨by linarith, by linarith [show 0 < 1 / ((k : ℝ) + 2) by positivity]⟩
  choose m hm u hu1 hu2 hlt using fun k : ℕ => hcon _ (hκ k).1 (hκ k).2 k
  obtain ⟨u₀, -, σ, hσ, hlim⟩ := (isCompact_closedBall (0 : E) a).tendsto_subseq
    (fun k => mem_closedBall_zero_iff.2 (hu2 k))
  have hu0 : u₀ ≠ 0 := norm_pos_iff.1 (one_pos.trans_le
    (ge_of_tendsto' hlim.norm fun k => hu1 _))
  have l1 := h.tendsto_norm_pow
    ((tendsto_atTop_mono hm tendsto_id).comp hσ.tendsto_atTop) hlim
  have l2 : Tendsto (fun k : ℕ => 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have := le_of_tendsto_of_tendsto' (l2.comp hσ.tendsto_atTop) l1 fun k => (hlt (σ k)).le
  linarith [hQ.norm_charFun_lt_one hf hu0]

/-- **Domination.** For normalized sums attracted to a full stable law, the characteristic functions
decrease at least like `exp(-L ‖u‖ ^ δ)` in the range `‖r n • u‖ ≤ ε`, uniformly in `n`. -/
theorem AttractedTo.exists_exp_domination [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) :
    ∃ ε > 0, ∃ L > 0, ∃ δ > (0 : ℝ), ∃ N, ∀ n ≥ N, ∀ u : E, 1 ≤ ‖u‖ → ‖r n • u‖ ≤ ε →
      ‖charFun P (r n • u)‖ ^ n ≤ Real.exp (-(L * ‖u‖ ^ δ)) := by
  obtain ⟨a, ha, hsq, hpos⟩ := hQ.exists_dilation hf
  obtain ⟨ε, hε, hdil⟩ := h.exists_dilation_bound hr hQ hf hsq hpos
  obtain ⟨κ, hκ0, hκ1, N, hN⟩ := h.exists_shell_bound hQ hf a
  have hit : ∀ (k : ℕ) (t : E), ‖a ^ k • t‖ ≤ ε →
      ‖charFun P (a ^ k • t)‖ ^ (2 ^ k) ≤ ‖charFun P t‖ ^ (3 ^ k) := fun k => by
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      have h1 : ‖a ^ k • t‖ ≤ ε := by
        refine le_trans ?_ ht
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        gcongr
        · exact ha.le
        · omega
      calc ‖charFun P (a ^ (k + 1) • t)‖ ^ (2 ^ (k + 1))
          = (‖charFun P (a • a ^ k • t)‖ ^ 2) ^ (2 ^ k) := by rw [← pow_mul, smul_smul, ← pow_succ', pow_succ' 2]
        _ ≤ (‖charFun P (a ^ k • t)‖ ^ 3) ^ (2 ^ k) := by gcongr; exact hdil _ h1
        _ = (‖charFun P (a ^ k • t)‖ ^ (2 ^ k)) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ (‖charFun P t‖ ^ (3 ^ k)) ^ 3 := by gcongr; exact ih t h1
        _ = _ := by rw [← pow_mul, pow_succ]
  have hla : 0 < Real.log a := Real.log_pos ha
  have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hlκ : 0 < -Real.log κ := by linarith [Real.log_neg hκ0 hκ1]
  refine ⟨ε, hε, 2 / 3 * -Real.log κ, by positivity, Real.log (3 / 2) / Real.log a, by positivity, N,
    fun n hn u hu huε => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hu ha
  have hak : 0 < a ^ k := by positivity
  set v := (a ^ k)⁻¹ • u
  have hv : a ^ k • v = u := by simp only [v, smul_smul, mul_inv_cancel₀ hak.ne', one_smul]
  have hvn : ‖v‖ = ‖u‖ / a ^ k := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hak.le, inv_mul_eq_div]
  have hv1 : 1 ≤ ‖v‖ := by rwa [hvn, le_div_iff₀ hak, one_mul]
  have hv2 : ‖v‖ ≤ a := by rw [hvn, div_le_iff₀ hak, ← pow_succ']; exact hk2.le
  have h1 := hit k (r n • v) (by rwa [smul_comm, hv])
  rw [smul_comm, hv] at h1
  set x := ‖charFun P (r n • u)‖ ^ n
  have hx0 : 0 ≤ x := by positivity
  have h2 : x ^ (2 ^ k) ≤ κ ^ (3 ^ k) := by
    calc x ^ (2 ^ k) = (‖charFun P (r n • u)‖ ^ (2 ^ k)) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (‖charFun P (r n • v)‖ ^ (3 ^ k)) ^ n := by gcongr
      _ = (‖charFun P (r n • v)‖ ^ n) ^ (3 ^ k) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ κ ^ (3 ^ k) := by gcongr; exact hN n hn v hv1 hv2
  have h3 : x ≤ Real.exp (Real.log κ * (3 / 2) ^ k) := by
    refine le_of_pow_le_pow_left₀ (n := 2 ^ k) (by positivity) (Real.exp_pos _).le (h2.trans_eq ?_)
    rw [← Real.exp_natCast_mul, ← Real.exp_log (show 0 < κ ^ (3 ^ k) by positivity), Real.log_pow]
    congr 1; push_cast; rw [div_pow]; field_simp
  refine h3.trans (Real.exp_le_exp.2 ?_)
  have h4 : ‖u‖ ^ (Real.log (3 / 2) / Real.log a) ≤ (3 / 2) ^ (k + 1) := by
    have h5 : ‖u‖ ^ (Real.log (3 / 2) / Real.log a) ≤
        (a ^ (k + 1)) ^ (Real.log (3 / 2) / Real.log a) :=
      Real.rpow_le_rpow (norm_nonneg _) hk2.le (by positivity)
    refine h5.trans_eq ?_
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow, ← Real.exp_log (show (0 : ℝ) < (3 / 2) ^ (k + 1) by positivity),
      Real.log_pow]
    congr 1; field_simp
  rw [pow_succ] at h4
  nlinarith [mul_le_mul_of_nonneg_left h4 hlκ.le]

/-- **Domination** by a power of `1 + ‖u‖` of any order. -/
theorem AttractedTo.exists_domination [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) (p : ℝ) (hp : 0 ≤ p) :
    ∃ ε > 0, ∃ K, 0 ≤ K ∧ ∃ N, ∀ n ≥ N, ∀ u : E, ‖r n • u‖ ≤ ε →
      ‖charFun P (r n • u)‖ ^ n ≤ K * (1 + ‖u‖) ^ (-p) := by
  obtain ⟨ε, hε, L, hL, δ, hδ, N, hN⟩ := h.exists_exp_domination hr hQ hf
  obtain ⟨m, hm⟩ := exists_nat_ge (p / δ)
  rw [div_le_iff₀ hδ] at hm
  refine ⟨ε, hε, 2 ^ p * max 1 (m.factorial / L ^ m), by positivity, N, fun n hn u hu => ?_⟩
  have h0 : ‖charFun P (r n • u)‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
  have hmain : ‖charFun P (r n • u)‖ ^ n ≤ max 1 (m.factorial / L ^ m) * (max 1 ‖u‖) ^ (-p) := by
    rcases le_total ‖u‖ 1 with h1 | h1
    · rw [max_eq_left h1, Real.one_rpow, mul_one]
      exact h0.trans (le_max_left _ _)
    · rw [max_eq_right h1]
      refine (hN n hn u h1 hu).trans ?_
      have hu0 : 0 < ‖u‖ := one_pos.trans_le h1
      set y := L * ‖u‖ ^ δ
      have hy : 0 < y := by positivity
      have h2 : y ^ m / m.factorial ≤ Real.exp y := Real.pow_div_factorial_le_exp y hy.le m
      have h3 : Real.exp (-y) ≤ m.factorial / y ^ m := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]; exact h2
      refine h3.trans ?_
      have h4 : y ^ m = L ^ m * ‖u‖ ^ (δ * m) := by
        rw [mul_pow, Real.rpow_mul (norm_nonneg _), Real.rpow_natCast]
      rw [h4, ← div_div, div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _)]
      gcongr
      · exact le_max_right _ _
      · exact hm.trans_eq (mul_comm _ _)
  refine hmain.trans ?_
  have h5 : (max 1 ‖u‖) ^ (-p) ≤ 2 ^ p * (1 + ‖u‖) ^ (-p) := by
    have h6 : 1 + ‖u‖ ≤ 2 * max 1 ‖u‖ := by linarith [le_max_left 1 ‖u‖, le_max_right 1 ‖u‖]
    have h7 : (2 * max 1 ‖u‖) ^ (-p) ≤ (1 + ‖u‖) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h6 (by linarith)
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num),
      inv_mul_le_iff₀ (by positivity)] at h7
    exact h7
  calc _ ≤ max 1 (m.factorial / L ^ m) * (2 ^ p * (1 + ‖u‖) ^ (-p)) := by gcongr
    _ = _ := by ring

end InfinitelyDivisible
