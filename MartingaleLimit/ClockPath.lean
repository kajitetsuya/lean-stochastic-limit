/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.FunctionalCLT

/-!
# Partial sums run by an increasing clock

Let `a 0 ≤ a 1 ≤ ⋯` be the readings of a clock, such as the sums of squares or the conditional
variances of a martingale. The path `clockedSum a x K` interpolates the points `(a i, ∑_{j < i} x j)`
linearly. This file compares it with the partial sums stopped when the clock reaches a level. The
levels `t / (1 - t)` are indexed by `t ∈ [0, 1]`, so that every random total `a K` is reached.

All statements are about sequences of real numbers.

## Main definitions

* `clockedSum a x K r`: the interpolated sum at the clock time `r`.
* `clockLevel a t`: the level `min (t / (1 - t)) a`, which equals `a` at `t = 1`.
* `levelIndex a K t`: the first index at which the clock reaches the level `t / (1 - t)`, or `K`.
* `selfNormalizedPath a x K`: the path `t ↦ clockedSum a x K (t * a K) / √(a K)` on `[0, 1]`.
-/

open Filter Topology Set

namespace MartingaleLimit

/-! ### Levels -/

/-- The level `min (t / (1 - t)) a`, written so that it is continuous in `t ∈ [0, 1]`. -/
noncomputable def clockLevel (a t : ℝ) : ℝ := a * t / max (a * (1 - t)) t

@[simp]
theorem clockLevel_one (a : ℝ) : clockLevel a 1 = a := by simp [clockLevel]

theorem clockLevel_of_lt {a t : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ t) (h1 : t < 1) :
    clockLevel a t = min (t / (1 - t)) a := by
  have h2 : 0 < 1 - t := by linarith
  unfold clockLevel
  rcases le_total (t / (1 - t)) a with h | h
  · rw [min_eq_left h]
    rw [div_le_iff₀ h2] at h
    rw [max_eq_left h]
    rcases ha.eq_or_lt with rfl | ha
    · have : t = 0 := le_antisymm (by simpa using h) h0
      simp [this]
    · field_simp
  · rw [min_eq_right h]
    rw [le_div_iff₀ h2] at h
    rw [max_eq_right h]
    rcases h0.eq_or_lt with rfl | h0
    · have : a = 0 := le_antisymm (by simpa using h) ha
      simp [this]
    · field_simp

theorem clockLevel_nonneg {a t : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ t) : 0 ≤ clockLevel a t :=
  div_nonneg (mul_nonneg ha h0) (h0.trans (le_max_right _ _))

theorem clockLevel_le {a t : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1) : clockLevel a t ≤ a := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  · rw [clockLevel_of_lt ha h0 h1]
    exact min_le_right _ _

theorem clockLevel_mono {a s t : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ s) (hst : s ≤ t) (h1 : t ≤ 1) :
    clockLevel a s ≤ clockLevel a t := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [clockLevel_one]
    exact clockLevel_le ha h0 hst
  · rw [clockLevel_of_lt ha h0 (hst.trans_lt h1), clockLevel_of_lt ha (h0.trans hst) h1]
    refine min_le_min_right _ ?_
    exact div_le_div₀ (h0.trans hst) hst (by linarith) (by linarith)

theorem abs_clockLevel_sub_le {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |clockLevel a t - clockLevel b t| ≤ |a - b| := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  · rw [clockLevel_of_lt ha h0 h1, clockLevel_of_lt hb h0 h1]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp

theorem continuous_clockLevel {a : ℝ} (ha : 0 ≤ a) :
    Continuous fun t : unitInterval => clockLevel a t := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa [clockLevel] using continuous_const
  · have h1 : Continuous fun t : unitInterval => a * (t : ℝ) := by fun_prop
    have h2 : Continuous fun t : unitInterval => max (a * (1 - (t : ℝ))) t := by fun_prop
    refine h1.div h2 fun t => ne_of_gt ?_
    rcases t.2.1.eq_or_lt with h | h
    · rw [← h]
      exact lt_max_of_lt_left (by linarith)
    · exact lt_max_of_lt_right h

/-- The level `r / (1 + r)` is the clock time `r`. -/
theorem clockLevel_div_one_add {a r : ℝ} (ha : 0 < a) (h0 : 0 ≤ r) (hr : r ≤ a) :
    clockLevel a (r / (1 + r)) = r := by
  have h1 : 0 < 1 + r := by linarith
  have e1 : a * (1 - r / (1 + r)) = a / (1 + r) := by field_simp; ring
  unfold clockLevel
  rw [e1, max_eq_left (by gcongr)]
  field_simp

/-- A clock reading that has not reached the level `t / (1 - t)` is below it. -/
private theorem le_clockLevel {a b t : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (h : (1 - t) * b < t) : b ≤ clockLevel a t := by
  rcases h1.eq_or_lt with rfl | h1
  · simpa using hba
  · rw [clockLevel_of_lt (hb.trans hba) h0 h1]
    refine le_min ?_ hba
    rw [le_div_iff₀ (by linarith)]
    linarith

private theorem clockLevel_le_of_le {a b t : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (h : t ≤ (1 - t) * b) : clockLevel a t ≤ b := by
  rcases h1.eq_or_lt with rfl | h1
  · norm_num at h
  · rw [clockLevel_of_lt ha h0 h1]
    refine (min_le_left _ _).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith

/-! ### The first index at which a level is reached -/

/-- The first index `j < K` at which `a j` is at least `t / (1 - t)`, and `K` if there is none. -/
noncomputable def levelIndex (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℕ :=
  open Classical in ((Finset.range K).filter fun j => (1 - t) * a j < t).card

variable {a : ℕ → ℝ} {K : ℕ} {t : ℝ}

theorem levelIndex_le (a : ℕ → ℝ) (K : ℕ) (t : ℝ) : levelIndex a K t ≤ K := by
  classical
  exact (Finset.card_filter_le _ _).trans (Finset.card_range K).le

theorem lt_levelIndex_iff (ha : Monotone a) (h1 : t ≤ 1) {j : ℕ} :
    j < levelIndex a K t ↔ j < K ∧ (1 - t) * a j < t := by
  classical
  have hp : ∀ {i j}, i ≤ j → (1 - t) * a j < t → (1 - t) * a i < t := fun h h2 =>
    (mul_le_mul_of_nonneg_left (ha h) (by linarith)).trans_lt h2
  constructor
  · intro h
    refine ⟨h.trans_le (levelIndex_le a K t), ?_⟩
    by_contra hcon
    refine absurd h (not_lt.2 ?_)
    refine (Finset.card_le_card (t := Finset.range j) fun i hi => ?_).trans (Finset.card_range j).le
    rw [Finset.mem_range]
    by_contra h2
    exact hcon (hp (not_lt.1 h2) (Finset.mem_filter.1 hi).2)
  · rintro ⟨h2, h3⟩
    refine (Nat.lt_succ_self j).trans_le ?_
    refine (Finset.card_range (j + 1)).ge.trans (Finset.card_le_card fun i hi => ?_)
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hi'.trans_lt h2), hp hi' h3⟩

theorem levelIndex_mono (ha0 : ∀ j, 0 ≤ a j) {s t : ℝ} (hst : s ≤ t) :
    levelIndex a K s ≤ levelIndex a K t := by
  classical
  refine Finset.card_le_card fun j hj => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  exact Finset.mem_filter.2 ⟨h1, by nlinarith [ha0 j]⟩

/-- The clock overshoots the level by at most one increment. -/
theorem abs_levelIndex_sub_le (ha : Monotone a) (ha0 : a 0 = 0) (h0 : 0 ≤ t) (h1 : t ≤ 1) {δ : ℝ}
    (hδ : 0 ≤ δ) (hinc : ∀ j < K, a (j + 1) - a j ≤ δ) :
    |a (levelIndex a K t) - clockLevel (a K) t| ≤ δ := by
  have hpos : ∀ j, 0 ≤ a j := fun j => ha0.ge.trans (ha (Nat.zero_le j))
  rw [abs_le]
  constructor
  · have : clockLevel (a K) t ≤ a (levelIndex a K t) := by
      rcases (levelIndex_le a K t).eq_or_lt with h | h
      · rw [h]; exact clockLevel_le (hpos K) h0 h1
      · refine clockLevel_le_of_le (hpos K) h0 h1 (not_lt.1 fun h2 => ?_)
        exact lt_irrefl _ ((lt_levelIndex_iff ha h1).2 ⟨h, h2⟩)
    linarith
  · rcases Nat.eq_zero_or_pos (levelIndex a K t) with h | h
    · rw [h, ha0]
      linarith [clockLevel_nonneg (hpos K) h0]
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      obtain ⟨h2, h3⟩ := (lt_levelIndex_iff ha h1).1 (hj ▸ Nat.lt_succ_self j)
      have h4 := le_clockLevel (hpos j) (ha h2.le) h0 h1 h3
      have h5 := hinc j h2
      rw [hj, Nat.succ_eq_add_one]
      linarith

/-! ### The interpolated path -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear interpolation of the points `(a i, ∑_{j < i} x j)`, `i ≤ K`, at the clock time `r`.
Terms `x j` with `a j = a (j + 1)` are left out, so the path is continuous; the path passes through
all these points if `x j = 0` for such `j`. -/
noncomputable def clockedSum (a : ℕ → ℝ) (x : ℕ → E) (K : ℕ) (r : ℝ) : E :=
  ∑ j ∈ Finset.range K, max 0 (min 1 ((r - a j) / (a (j + 1) - a j))) • x j

theorem continuous_clockedSum (a : ℕ → ℝ) (x : ℕ → E) (K : ℕ) : Continuous (clockedSum a x K) := by
  unfold clockedSum
  fun_prop

/-- The interpolated path at a level differs from the stopped partial sum by at most one term. -/
theorem norm_clockedSum_sub_le {x : ℕ → E} (ha : Monotone a) (ha0 : a 0 = 0) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) (hx0 : ∀ j < K, a j = a (j + 1) → x j = 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hx : ∀ j < K, ‖x j‖ ≤ ρ) :
    ‖clockedSum a x K (clockLevel (a K) t) - ∑ j ∈ Finset.range (levelIndex a K t), x j‖ ≤ ρ := by
  have hpos : ∀ j, 0 ≤ a j := fun j => ha0.ge.trans (ha (Nat.zero_le j))
  set r := clockLevel (a K) t with hr
  set T := levelIndex a K t with hT
  set φ : ℕ → ℝ := fun j => max 0 (min 1 ((r - a j) / (a (j + 1) - a j))) with hφ
  have hφ1 : ∀ j, 0 ≤ φ j ∧ φ j ≤ 1 := fun j =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hTK : T ≤ K := levelIndex_le a K t
  have hlate : ∀ j ∈ Finset.Ico T K, φ j • x j = 0 := fun j hj => by
    obtain ⟨h2, h3⟩ := Finset.mem_Ico.1 hj
    have h4 : r ≤ a j := clockLevel_le_of_le (hpos K) h0 h1 (not_lt.1 fun h =>
      absurd ((lt_levelIndex_iff ha h1).2 ⟨h3, h⟩) (not_lt.2 h2))
    have h5 : (r - a j) / (a (j + 1) - a j) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ha (Nat.le_succ j)])
    have h6 : φ j = 0 := max_eq_left ((min_le_right _ _).trans h5)
    rw [h6, zero_smul]
  have hearly : ∀ j, j + 1 < T → φ j • x j = x j := fun j hj => by
    obtain ⟨h2, h3⟩ := (lt_levelIndex_iff ha h1).1 hj
    rcases (ha (Nat.le_succ j)).eq_or_lt with h4 | h4
    · rw [hx0 j (by omega) h4, smul_zero]
    · have h5 : a (j + 1) ≤ r := le_clockLevel (hpos _) (ha h2.le) h0 h1 h3
      have h6 : 1 ≤ (r - a j) / (a (j + 1) - a j) := by
        rw [Nat.succ_eq_add_one] at h4
        rw [one_le_div (by linarith)]; linarith
      have h7 : φ j = 1 := by
        simp only [hφ]; rw [min_eq_left h6, max_eq_right zero_le_one]
      rw [h7, one_smul]
  have e : clockedSum a x K r = ∑ j ∈ Finset.range T, φ j • x j := by
    unfold clockedSum
    rw [← Finset.sum_range_add_sum_Ico _ hTK, Finset.sum_eq_zero hlate, add_zero]
  rw [e]
  rcases Nat.eq_zero_or_pos T with h | h
  · simpa [h] using hρ
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [hj, Nat.succ_eq_add_one, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_congr rfl fun i hi => hearly i (by
        have := Finset.mem_range.1 hi; omega), add_sub_add_left_eq_sub]
    have h2 : φ j • x j - x j = (φ j - 1) • x j := by rw [sub_smul, one_smul]
    rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [(hφ1 j).2])]
    calc -(φ j - 1) * ‖x j‖ ≤ 1 * ρ :=
          mul_le_mul (by linarith [(hφ1 j).1]) (hx j (by omega)) (norm_nonneg _) zero_le_one
      _ = ρ := one_mul ρ

/-- **The self-normalized path** `t ↦ clockedSum a x K (t * a K) / √(a K)` on `[0, 1]`: the linear
interpolation of the points `(a i / a K, ∑_{j < i} x j / √(a K))`. It is zero if `a K = 0`. -/
noncomputable def selfNormalizedPath (a : ℕ → ℝ) (x : ℕ → E) (K : ℕ) : C(unitInterval, E) :=
  ⟨fun t => (√(a K))⁻¹ • clockedSum a x K (t * a K),
    ((continuous_clockedSum a x K).comp (by fun_prop)).const_smul _⟩

theorem selfNormalizedPath_apply (a : ℕ → ℝ) (x : ℕ → E) (K : ℕ) (t : unitInterval) :
    selfNormalizedPath a x K t = (√(a K))⁻¹ • clockedSum a x K (t * a K) := rfl

/-- The path passes through the points `(a i / a K, ∑_{j < i} x j / √(a K))`. -/
theorem clockedSum_apply {x : ℕ → E} (ha : Monotone a)
    (hx0 : ∀ j < K, a j = a (j + 1) → x j = 0) {i : ℕ} (hi : i ≤ K) :
    clockedSum a x K (a i) = ∑ j ∈ Finset.range i, x j := by
  unfold clockedSum
  rw [← Finset.sum_range_add_sum_Ico _ hi, Finset.sum_eq_zero (s := Finset.Ico i K), add_zero]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rcases (ha (Nat.le_succ j)).eq_or_lt with h | h
    · rw [hx0 j (hj.trans_le hi) h, smul_zero]
    · rw [Nat.succ_eq_add_one] at h
      have h1 : 1 ≤ (a i - a j) / (a (j + 1) - a j) := by
        rw [one_le_div (by linarith)]
        linarith [ha (Nat.succ_le_of_lt hj)]
      rw [min_eq_left h1, max_eq_right zero_le_one, one_smul]
  · intro j hj
    have h1 : (a i - a j) / (a (j + 1) - a j) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [ha (Finset.mem_Ico.1 hj).1])
        (by linarith [ha (Nat.le_succ j)])
    rw [max_eq_left ((min_le_right _ _).trans h1), zero_smul]

end Path

end MartingaleLimit
