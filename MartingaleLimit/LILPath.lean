/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.IteratedLog
import MartingaleLimit.StrassenBall

/-!
# Rescaled paths in the variance clock

Let `x` be a sequence of increments and `v n = ∑_{j<n} q j` a clock. The path that takes the value
`∑_{j<n} x j` at time `v n` and is linear in between is `realClockedSum`. This file has no probability. It
reduces the functional law of the iterated logarithm for the rescaled paths
`t ↦ realClockedSum (t v n) / √(2 v n log log v n)` to bounds for the weighted sums
`∑ p (v (j + 1) / s) x j` over the indices with `v (j + 1) / s` in an interval, for polynomials `p`
and scales `s` in geometric progression.

## Main statements

* `realClockedSum`, `lilScaledPath`: the interpolated and the rescaled path.
* `IsLilRegular`: the conditions on a sample path.
* `IsLilRegular.eventually_abs_sum_sq_sub_le`: Riemann sums of `p ²` in the clock.
* `IsLilRegular.isCompact_closure_and_mapClusterPt_iff`: the deterministic functional law.
-/

open MeasureTheory Filter Topology Set Polynomial
open scoped unitInterval

namespace MartingaleLimit

/-- The clock `v n = ∑_{j<n} q j`. -/
def cumulativeClock (q : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, q j

/-- The path with value `∑_{j<n} x j` at time `v n`, linear in between, and constant after time
`v N`. -/
noncomputable def realClockedSum (x v : ℕ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, max 0 (min 1 ((u - v j) / (v (j + 1) - v j))) * x j

theorem continuous_realClockedSum (x v : ℕ → ℝ) (N : ℕ) : Continuous (realClockedSum x v N) := by
  unfold realClockedSum
  fun_prop

/-- The rescaled path `t ↦ realClockedSum (t s) / √(2 s log log s)`. -/
noncomputable def lilScaledPath (x v : ℕ → ℝ) (N : ℕ) (s : ℝ) : C(I, ℝ) :=
  ⟨fun t => realClockedSum x v N (t * s) / lilBoundary s,
    ((continuous_realClockedSum x v N).comp (by fun_prop)).div_const _⟩

theorem lilScaledPath_apply (x v : ℕ → ℝ) (N : ℕ) (s : ℝ) (t : I) :
    lilScaledPath x v N s t = realClockedSum x v N (t * s) / lilBoundary s := rfl

/-- The conditions on a sample path: the increments `x j` are at most `b j` in absolute value and
vanish when the clock does not move, `q j ≤ b j ²`, the clock tends to infinity, and
`b n ² log log v (n + 1) / v (n + 1) → 0`. -/
structure IsLilRegular (x q b : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ q j
  le_sq : ∀ j, q j ≤ b j ^ 2
  abs_le_bound : ∀ j, |x j| ≤ b j
  eq_zero : ∀ j, q j = 0 → x j = 0
  tendsto : Tendsto (cumulativeClock q) atTop atTop
  small : Tendsto (fun n => b n ^ 2 * Real.log (Real.log (cumulativeClock q (n + 1))) / cumulativeClock q (n + 1))
    atTop (𝓝 0)

theorem cumulativeClock_zero (q : ℕ → ℝ) : cumulativeClock q 0 = 0 := by simp [cumulativeClock]

theorem cumulativeClock_succ (q : ℕ → ℝ) (n : ℕ) : cumulativeClock q (n + 1) = cumulativeClock q n + q n := by
  simp [cumulativeClock, Finset.sum_range_succ]

theorem monotone_cumulativeClock {q : ℕ → ℝ} (h : ∀ j, 0 ≤ q j) : Monotone (cumulativeClock q) :=
  monotone_nat_of_le_succ fun n => by rw [cumulativeClock_succ]; linarith [h n]

theorem cumulativeClock_nonneg {q : ℕ → ℝ} (h : ∀ j, 0 ≤ q j) (n : ℕ) : 0 ≤ cumulativeClock q n :=
  Finset.sum_nonneg fun j _ => h j

private theorem tendsto_loglog : Tendsto (fun s : ℝ => Real.log (Real.log s)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

theorem eventually_loglog_le :
    ∀ᶠ s : ℝ in atTop, Real.log (Real.log s) ≤ √s ∧ Real.log 2 ≤ Real.log (Real.log s) / 2 := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [Real.tendsto_sqrt_atTop.eventually h1, eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_loglog.eventually_ge_atTop (2 * Real.log 2)] with s h1 h2 h3 h4
  refine ⟨?_, by linarith⟩
  have h5 : Real.log (Real.log s) ≤ Real.log s := Real.log_le_self (by linarith)
  rw [id, Real.log_sqrt (by linarith), Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (Real.sqrt_nonneg s)] at h1
  linarith

/-- `u / log log u ≤ 2 C s / log log s` for `u ≤ C s` in the relevant range. -/
private theorem eventually_div_loglog_le {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ s : ℝ in atTop, ∀ u, 1 ≤ Real.log (Real.log u) → 0 < u → u ≤ C * s →
      u / Real.log (Real.log u) ≤ 2 * C * (s / Real.log (Real.log s)) := by
  filter_upwards [eventually_loglog_le, eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0,
    tendsto_loglog.eventually_ge_atTop 1] with s ⟨h1, h2⟩ h3 h4 h5 u h6 h7 h8
  have hs : 0 < s := by linarith
  have hC0 : 0 < C := by linarith
  rcases le_total u √s with h | h
  · calc u / Real.log (Real.log u) ≤ u := div_le_self h7.le h6
      _ ≤ s / √s := by rwa [Real.div_sqrt]
      _ ≤ s / Real.log (Real.log s) := by gcongr
      _ ≤ 2 * C * (s / Real.log (Real.log s)) :=
          le_mul_of_one_le_left (by positivity) (by linarith)
  · have h9 : Real.log (Real.log s) / 2 ≤ Real.log (Real.log u) := by
      have h10 : Real.log s / 2 ≤ Real.log u := by
        rw [← Real.log_sqrt hs.le]
        exact Real.log_le_log (Real.sqrt_pos.2 hs) h
      have h11 := Real.log_le_log (by positivity) h10
      rw [Real.log_div h4.ne' two_ne_zero] at h11
      linarith
    calc u / Real.log (Real.log u) ≤ C * s / (Real.log (Real.log s) / 2) := by gcongr
      _ = _ := by field_simp

namespace IsLilRegular

variable {x q b : ℕ → ℝ} (h : IsLilRegular x q b)
include h

/-- All increments that start before time `C s` are small compared to `√(s / log log s)`. -/
theorem eventually_sq_le {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ) :
    ∀ᶠ s : ℝ in atTop, ∀ j, cumulativeClock q j ≤ C * s → b j ^ 2 ≤ γ * (s / Real.log (Real.log s)) := by
  have hC0 : 0 < C := by linarith
  set ζ := min (1 / 2) (γ / (4 * C)) with hζ
  have hζ0 : 0 < ζ := lt_min (by norm_num) (by positivity)
  have ht := h.tendsto.comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.small.eventually_le_const hζ0).and
    ((ht.eventually_gt_atTop 0).and ((tendsto_loglog.comp ht).eventually_ge_atTop 1)))
  have h1 : Tendsto (fun s : ℝ => s / Real.log (Real.log s)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ Real.tendsto_sqrt_atTop
    filter_upwards [eventually_loglog_le, eventually_gt_atTop 0,
      tendsto_loglog.eventually_gt_atTop 0] with s ⟨h2, _⟩ h3 h4
    rw [le_div_iff₀ h4]
    calc √s * _ ≤ √s * √s := by gcongr
      _ = s := Real.mul_self_sqrt h3.le
  filter_upwards [eventually_div_loglog_le (show 1 ≤ 2 * C by linarith),
    (h1.const_mul_atTop hγ).eventually_ge_atTop (∑ i ∈ Finset.range N, b i ^ 2)] with s h2 h3 j hj
  rcases lt_or_ge j N with hjN | hjN
  · exact (Finset.single_le_sum (f := fun i => b i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_range.2 hjN)).trans h3
  obtain ⟨h4, h5, h6⟩ := hN j hjN
  simp only [Function.comp_apply] at h5 h6
  rw [div_le_iff₀ h5] at h4
  have h7 : b j ^ 2 ≤ ζ * (cumulativeClock q (j + 1) / Real.log (Real.log (cumulativeClock q (j + 1)))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
    exact h4
  have h8 : cumulativeClock q (j + 1) ≤ 2 * C * s := by
    have h9 : b j ^ 2 ≤ 1 / 2 * cumulativeClock q (j + 1) :=
      calc b j ^ 2 ≤ b j ^ 2 * Real.log (Real.log (cumulativeClock q (j + 1))) :=
            le_mul_of_one_le_right (sq_nonneg _) h6
        _ ≤ ζ * cumulativeClock q (j + 1) := h4
        _ ≤ _ := by gcongr; exact min_le_left _ _
    have h10 := h.le_sq j
    have h11 := cumulativeClock_succ q j
    linarith
  refine h7.trans ((mul_le_mul_of_nonneg_left (h2 _ h6 h5 h8) hζ0.le).trans ?_)
  have h9 : 0 ≤ s / Real.log (Real.log s) := by
    have := (Finset.sum_nonneg fun i _ => sq_nonneg (b i) :
      0 ≤ ∑ i ∈ Finset.range N, b i ^ 2).trans h3
    exact nonneg_of_mul_nonneg_right this hγ
  calc ζ * (2 * (2 * C) * (s / Real.log (Real.log s))) ≤
      γ / (4 * C) * (2 * (2 * C) * (s / Real.log (Real.log s))) := by
        gcongr; exact min_le_right _ _
    _ = _ := by field_simp; ring

/-- The clock moves by small steps. -/
theorem eventually_step_le {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ j, cumulativeClock q j ≤ C * s → q j ≤ δ * s := by
  filter_upwards [h.eventually_sq_le hC hδ, eventually_ge_atTop 0,
    tendsto_loglog.eventually_ge_atTop 1] with s h1 h2 h3 j hj
  refine (h.le_sq j).trans ((h1 j hj).trans ?_)
  gcongr
  exact div_le_self h2 h3

/-- The increments are small compared to the boundary. -/
theorem eventually_abs_le {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ j, cumulativeClock q j ≤ C * s → |x j| ≤ δ * lilBoundary s := by
  filter_upwards [h.eventually_sq_le hC (show 0 < δ ^ 2 by positivity), eventually_ge_atTop 0,
    tendsto_loglog.eventually_ge_atTop 1] with s h1 h2 h3 j hj
  refine (h.abs_le_bound j).trans ?_
  refine le_of_sq_le_sq ((h1 j hj).trans ?_) (mul_nonneg hδ.le (Real.sqrt_nonneg _))
  rw [mul_pow, lilBoundary, Real.sq_sqrt (by positivity)]
  gcongr
  refine (div_le_self h2 h3).trans ?_
  nlinarith

end IsLilRegular

/-! ### Sums over windows of the clock -/

/-- The weight `p (u)` for `a < u ≤ b`, and zero elsewhere. -/
noncomputable def polyWindowWeight (p : ℝ[X]) (a b u : ℝ) : ℝ := if a < u ∧ u ≤ b then p.eval u else 0

/-- The weighted sum `∑_{j<n} p (v (j + 1) / s) x j` over the indices with
`a < v (j + 1) / s ≤ b`. -/
noncomputable def polyWindowSum (p : ℝ[X]) (a b s : ℝ) (v x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, polyWindowWeight p a b (v (j + 1) / s) * x j

/-- One index of a Riemann sum, with telescoping error terms. -/
private theorem riemann_step {H g : ℝ → ℝ} {a b M L δ u w : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hu : 0 ≤ u) (huw : u ≤ w) (hδ : u ≤ b → w - u ≤ δ)
    (hg : ∀ y, 0 ≤ y → y ≤ b → |g y| ≤ M)
    (hH1 : ∀ y z, 0 ≤ y → y ≤ z → z ≤ b → |H z - H y| ≤ M * (z - y))
    (hH2 : ∀ y z, 0 ≤ y → y ≤ z → z ≤ b → |H z - H y - g z * (z - y)| ≤ L * (z - y) ^ 2) :
    |(H (max a (min b w)) - H (max a (min b u))) -
        (if a < w ∧ w ≤ b then g w else 0) * (w - u)| ≤
      L * δ * (max a (min b w) - max a (min b u)) + 2 * M * δ *
        (((if a < w then 1 else 0) - if a < u then 1 else 0) +
          ((if b < w then 1 else 0) - if b < u then 1 else 0)) := by
  rcases le_or_gt w a with h1 | h1
  · have h2 : ¬a < w := not_lt.2 h1
    have h3 : ¬a < u := not_lt.2 (huw.trans h1)
    have h4 : ¬b < w := not_lt.2 (h1.trans hab)
    have h5 : ¬b < u := not_lt.2 (huw.trans (h1.trans hab))
    rw [max_eq_left ((min_le_right _ _).trans h1),
      max_eq_left ((min_le_right _ _).trans (huw.trans h1))]
    simp [h2, h3, h4, h5]
  rcases le_or_gt w b with h2 | h2
  · have h4 : ¬b < w := not_lt.2 h2
    have h5 : ¬b < u := not_lt.2 (huw.trans h2)
    have hd := hδ (huw.trans h2)
    rw [min_eq_right h2, min_eq_right (huw.trans h2), max_eq_right h1.le]
    simp only [h1, h2, h4, h5, and_self, ite_true, ite_false]
    rcases lt_or_ge a u with h3 | h3
    · rw [max_eq_right h3.le]
      simp only [h3, ite_true]
      refine (hH2 u w hu huw h2).trans ?_
      have : (w - u) ^ 2 ≤ δ * (w - u) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hd (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hL]
    · rw [max_eq_left h3]
      simp only [not_lt.2 h3, ite_false]
      have h6 := hH1 a w ha h1.le h2
      have h7 : |g w * (w - u)| ≤ M * (w - u) := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ w - u by linarith)]
        exact mul_le_mul_of_nonneg_right (hg w (by linarith) h2) (by linarith)
      have h8 := abs_sub (H w - H a) (g w * (w - u))
      have h9 : M * (w - a) ≤ M * δ := by gcongr; linarith
      have h10 : M * (w - u) ≤ M * δ := by gcongr
      have h11 : 0 ≤ L * δ * (w - a) :=
        mul_nonneg (mul_nonneg hL (by linarith)) (by linarith)
      linarith
  · rw [min_eq_left h2.le, max_eq_right hab]
    simp only [h1, h2, not_le.2 h2, and_false, ite_true, ite_false, zero_mul, sub_zero]
    rcases lt_or_ge b u with h3 | h3
    · rw [min_eq_left h3.le, max_eq_right hab]
      simp [h3, hab.trans_lt h3]
    · have hd := hδ h3
      have h5 : ¬b < u := not_lt.2 h3
      rw [min_eq_right h3]
      simp only [h5, ite_false, sub_zero]
      have h6 := hH1 (max a u) b (le_max_of_le_left ha) (max_le hab h3) le_rfl
      have h7 : M * (b - max a u) ≤ M * δ := by
        gcongr; linarith [le_max_right a u]
      have h8 : 0 ≤ L * δ * (b - max a u) := mul_nonneg (mul_nonneg hL (by linarith))
        (by linarith [max_le hab h3])
      have h9 : (0 : ℝ) ≤ 1 - if a < u then 1 else 0 := by split_ifs <;> norm_num
      have h10 : 0 ≤ M * δ := mul_nonneg hM (by linarith)
      nlinarith [mul_nonneg h10 h9]

/-- Riemann sums in a clock with steps at most `δ`. -/
private theorem abs_riemann_sub_le {H g : ℝ → ℝ} {a b M L δ : ℝ} (hab : a ≤ b) (ha : 0 ≤ a)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hδ0 : 0 ≤ δ) {u : ℕ → ℝ} (hu0 : u 0 = 0) (hu : Monotone u)
    (hδ : ∀ j, u j ≤ b → u (j + 1) - u j ≤ δ) (hg : ∀ y, 0 ≤ y → y ≤ b → |g y| ≤ M)
    (hH1 : ∀ y z, 0 ≤ y → y ≤ z → z ≤ b → |H z - H y| ≤ M * (z - y))
    (hH2 : ∀ y z, 0 ≤ y → y ≤ z → z ≤ b → |H z - H y - g z * (z - y)| ≤ L * (z - y) ^ 2)
    {n : ℕ} (hn : b ≤ u n) :
    |(H b - H a) - ∑ j ∈ Finset.range n,
        (if a < u (j + 1) ∧ u (j + 1) ≤ b then g (u (j + 1)) else 0) * (u (j + 1) - u j)| ≤
      (L * (b - a) + 4 * M) * δ := by
  have h0 : ∀ j, 0 ≤ u j := fun j => hu0 ▸ hu (Nat.zero_le j)
  have h1 := Finset.sum_range_sub (fun j => H (max a (min b (u j)))) n
  have h2 := Finset.sum_range_sub (fun j => max a (min b (u j))) n
  have h3 := Finset.sum_range_sub (fun j => if a < u j then (1 : ℝ) else 0) n
  have h4 := Finset.sum_range_sub (fun j => if b < u j then (1 : ℝ) else 0) n
  have e1 : max a (min b (u n)) = b := by rw [min_eq_left hn, max_eq_right hab]
  have e2 : max a (min b (u 0)) = a := by
    rw [hu0]; exact max_eq_left ((min_le_right _ _).trans ha)
  simp only [e1, e2] at h1 h2
  rw [← h1, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ =>
    riemann_step hab ha hM hL (h0 j) (hu j.le_succ) (hδ j) hg hH1 hH2).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, h2, h3,
    h4]
  have h5 : ((if a < u n then (1 : ℝ) else 0) - if a < u 0 then 1 else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have h6 : ((if b < u n then (1 : ℝ) else 0) - if b < u 0 then 1 else 0) ≤ 1 := by
    split_ifs <;> norm_num
  have h7 : 0 ≤ 2 * M * δ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 h7, mul_le_mul_of_nonneg_left h6 h7]

private theorem exists_eval_bound (p : ℝ[X]) (b : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ y, 0 ≤ y → y ≤ b → |p.eval y| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun y h1 h2 => (hM y ⟨h1, h2⟩).trans (le_max_left _ _)⟩

private theorem abs_eval_sub_le {p : ℝ[X]} {b M : ℝ}
    (hM : ∀ y, 0 ≤ y → y ≤ b → |p.derivative.eval y| ≤ M) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z)
    (hz : z ≤ b) : |p.eval z - p.eval y| ≤ M * (z - y) := by
  have := (convex_Icc y z).norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc y z) (f := fun t => p.eval t)
    (f' := fun t => p.derivative.eval t) (C := M) (x := y) (y := z)
    (fun t _ => (p.hasDerivAt t).hasDerivWithinAt)
    (fun t ht => hM t (hy.trans ht.1) (ht.2.trans hz)) (left_mem_Icc.2 hyz) (right_mem_Icc.2 hyz)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hyz)] at this

namespace IsLilRegular

variable {x q b : ℕ → ℝ} (h : IsLilRegular x q b)
include h

/-- **Riemann sums in the clock**: the sum of `p (v (j + 1) / s) ² q j` over the indices with
`a < v (j + 1) / s ≤ c` is `s ∫_a^c p ²` up to `ε s`. -/
theorem eventually_abs_sum_sq_sub_le (p : ℝ[X]) {a c ε : ℝ} (ha : 0 ≤ a) (hac : a ≤ c)
    (hε : 0 < ε) :
    ∀ᶠ s : ℝ in atTop, ∀ n, c * s ≤ cumulativeClock q n →
      |s * (∫ t in a..c, p.eval t ^ 2) - ∑ j ∈ Finset.range n,
        polyWindowWeight p a c (cumulativeClock q (j + 1) / s) ^ 2 * q j| ≤ ε * s := by
  obtain ⟨M, hM0, hM⟩ := exists_eval_bound (p ^ 2) c
  obtain ⟨L, hL0, hL⟩ := exists_eval_bound (derivative (p ^ 2)) c
  set H : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..y, (p ^ 2).eval t with hH
  have hi : ∀ y z, IntervalIntegrable (fun t => (p ^ 2).eval t) volume y z := fun y z =>
    (p ^ 2).continuous.intervalIntegrable _ _
  have hHs : ∀ y z, H z - H y = ∫ t in y..z, (p ^ 2).eval t := fun y z =>
    intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have hH1 : ∀ y z, 0 ≤ y → y ≤ z → z ≤ c → |H z - H y| ≤ M * (z - y) := fun y z h1 h2 h3 => by
    rw [hHs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := z) (C := M)
      (f := fun t => (p ^ 2).eval t) fun t ht => by
        rw [uIoc_of_le h2] at ht
        exact hM t (h1.trans ht.1.le) (ht.2.trans h3)
    rwa [abs_of_nonneg (sub_nonneg.2 h2)] at this
  have hH2 : ∀ y z, 0 ≤ y → y ≤ z → z ≤ c →
      |H z - H y - (p ^ 2).eval z * (z - y)| ≤ L * (z - y) ^ 2 := fun y z h1 h2 h3 => by
    have e : H z - H y - (p ^ 2).eval z * (z - y) =
        ∫ t in y..z, ((p ^ 2).eval t - (p ^ 2).eval z) := by
      rw [hHs, intervalIntegral.integral_sub (hi _ _) (by simp), intervalIntegral.integral_const,
        smul_eq_mul, mul_comm]
    rw [e]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := z)
      (C := L * (z - y)) (f := fun t => (p ^ 2).eval t - (p ^ 2).eval z) fun t ht => by
        rw [uIoc_of_le h2] at ht
        rw [Real.norm_eq_abs, abs_sub_comm]
        refine (abs_eval_sub_le hL (h1.trans ht.1.le) ht.2 h3).trans ?_
        gcongr
        exact ht.1.le
    rw [abs_of_nonneg (sub_nonneg.2 h2)] at this
    exact this.trans (le_of_eq (by ring))
  set K := L * (c - a) + 4 * M with hK
  have hK0 : 0 ≤ K := by
    have : 0 ≤ c - a := sub_nonneg.2 hac
    positivity
  have hδ : 0 < ε / (K + 1) := by positivity
  filter_upwards [h.eventually_step_le (C := max c 1) (le_max_right _ _) hδ,
    eventually_gt_atTop 0] with s h1 hs n hn
  have key := abs_riemann_sub_le (H := H) (g := fun t => (p ^ 2).eval t) (u := fun j => cumulativeClock q j / s)
    hac ha hM0 hL0 hδ.le (by simp [cumulativeClock_zero])
    (fun i j hij => div_le_div_of_nonneg_right (monotone_cumulativeClock h.nonneg hij) hs.le)
    (fun j hj => by
      rw [← sub_div, cumulativeClock_succ, add_sub_cancel_left, div_le_iff₀ hs]
      refine h1 j (((div_le_iff₀ hs).1 hj).trans ?_)
      gcongr; exact le_max_left _ _)
    hM hH1 hH2 (n := n) ((le_div_iff₀ hs).2 hn)
  rw [hHs] at key
  have e1 : ∑ j ∈ Finset.range n, polyWindowWeight p a c (cumulativeClock q (j + 1) / s) ^ 2 * q j =
      s * ∑ j ∈ Finset.range n, (if a < cumulativeClock q (j + 1) / s ∧ cumulativeClock q (j + 1) / s ≤ c then
        (p ^ 2).eval (cumulativeClock q (j + 1) / s) else 0) * (cumulativeClock q (j + 1) / s - cumulativeClock q j / s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sub_div, cumulativeClock_succ q j, add_sub_cancel_left, polyWindowWeight, ← cumulativeClock_succ]
    split_ifs
    · rw [eval_pow]; field_simp
    · simp
  have e2 : ∫ t in a..c, p.eval t ^ 2 = ∫ t in a..c, (p ^ 2).eval t := by simp
  rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos hs, mul_comm ε]
  refine mul_le_mul_of_nonneg_left (key.trans ?_) hs.le
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end IsLilRegular

/-! ### From windows to paths -/

/-- The sum of the increments completed by time `w`. -/
private noncomputable def doneSum (x v : ℕ → ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, if v (j + 1) ≤ w then x j else 0

private theorem exists_done {v : ℕ → ℝ} (hv : Monotone v) (w : ℝ) (n : ℕ) :
    ∃ m ≤ n, ∀ j < n, v (j + 1) ≤ w ↔ j < m := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    by_cases h : v (n + 1) ≤ w
    · exact ⟨n + 1, le_rfl, fun j hj => ⟨fun _ => hj, fun _ => (hv hj).trans h⟩⟩
    · obtain ⟨m, hm, h1⟩ := ih
      refine ⟨m, hm.trans n.le_succ, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | rfl
      · exact h1 j h2
      · exact ⟨fun h2 => absurd h2 h, fun h2 => absurd h2 (not_lt.2 hm)⟩

/-- Between the ends of a window, the completed sum moves by a window sum. -/
private theorem exists_doneSum_sub {x v : ℕ → ℝ} (hv : Monotone v) {a c s w : ℝ} (hs : 0 < s)
    (h1 : a * s ≤ w) (h2 : w ≤ c * s) (n : ℕ) :
    ∃ m, doneSum x v n w - doneSum x v n (a * s) = polyWindowSum 1 a c s v x m := by
  obtain ⟨m, hm, h3⟩ := exists_done hv w n
  refine ⟨m, ?_⟩
  rw [doneSum, doneSum, ← Finset.sum_sub_distrib, polyWindowSum]
  have e : ∀ j < n, ((if v (j + 1) ≤ w then x j else 0) - if v (j + 1) ≤ a * s then x j else 0) =
      if j < m then polyWindowWeight 1 a c (v (j + 1) / s) * x j else 0 := fun j hj => by
    simp only [polyWindowWeight, lt_div_iff₀ hs, div_le_iff₀ hs, eval_one]
    by_cases h4 : v (j + 1) ≤ w
    · have h5 : v (j + 1) ≤ c * s := h4.trans h2
      simp only [h4, (h3 j hj).1 h4, h5, and_true, ite_true]
      by_cases h6 : v (j + 1) ≤ a * s
      · simp [h6, not_lt.2 h6]
      · simp [h6, not_le.1 h6]
    · have h5 : ¬v (j + 1) ≤ a * s := fun h' => h4 (h'.trans h1)
      simp [h4, h5, mt (h3 j hj).2 h4]
  rw [Finset.sum_congr rfl fun j hj => e j (Finset.mem_range.1 hj), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.trans_le hm, h⟩⟩

/-- A telescoping bound: at most one index straddles `w`. -/
private theorem sum_straddle_le {v : ℕ → ℝ} (hv : Monotone v) (w : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (n : ℕ) : ∑ j ∈ Finset.range n, (if v j < w ∧ w < v (j + 1) then ρ else 0) ≤ ρ := by
  have h1 := Finset.sum_range_sub (fun j => if w < v j then ρ else 0) n
  refine (Finset.sum_le_sum fun j _ => ?_).trans (h1.le.trans ?_)
  · by_cases h2 : w < v (j + 1)
    · by_cases h3 : v j < w
      · simp [h2, h3, not_lt.2 h3.le]
      · simp only [h2, h3, false_and, ite_true, ite_false]
        split_ifs <;> linarith
    · have h3 : ¬w < v j := fun h => h2 (h.trans_le (hv j.le_succ))
      simp [h2, h3]
  · split_ifs <;> linarith

namespace IsLilRegular

variable {x q b : ℕ → ℝ} (h : IsLilRegular x q b)
include h

private theorem abs_realClockedSum_sub_doneSum_le {n : ℕ} {w ρ : ℝ} (hρ : 0 ≤ ρ)
    (h1 : ∀ j, cumulativeClock q j ≤ w → |x j| ≤ ρ) :
    |realClockedSum x (cumulativeClock q) n w - doneSum x (cumulativeClock q) n w| ≤ ρ := by
  rw [realClockedSum, doneSum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
    (sum_straddle_le (monotone_cumulativeClock h.nonneg) w hρ n))
  have h2 : cumulativeClock q (j + 1) - cumulativeClock q j = q j := by rw [cumulativeClock_succ]; ring
  rw [h2]
  rcases (h.nonneg j).eq_or_lt with h3 | h3
  · rw [h.eq_zero j h3.symm]
    simp only [mul_zero, ite_self, sub_zero, abs_zero]
    split_ifs
    exacts [hρ, le_rfl]
  by_cases h4 : cumulativeClock q (j + 1) ≤ w
  · have h5 : 1 ≤ (w - cumulativeClock q j) / q j := by rw [one_le_div h3]; linarith
    rw [min_eq_left h5, max_eq_right zero_le_one, ite_eq_left h4, ite_eq_right fun h' =>
      absurd h4 (not_le.2 h'.2)]
    simp
  · rw [ite_eq_right h4, sub_zero, abs_mul, abs_of_nonneg (le_max_left _ _)]
    by_cases h5 : cumulativeClock q j < w
    · rw [ite_eq_left ⟨h5, not_le.1 h4⟩]
      exact (mul_le_of_le_one_left (abs_nonneg _) (max_le zero_le_one (min_le_left _ _))).trans
        (h1 j h5.le)
    · have h6 : (w - cumulativeClock q j) / q j ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 h5]) h3.le
      rw [max_eq_left ((min_le_right _ _).trans h6), zero_mul]
      split_ifs
      exacts [hρ, le_rfl]

end IsLilRegular

/-! ### The boundary -/

theorem lilBoundary_mono {s t : ℝ} (hs : Real.exp 1 ≤ s) (hst : s ≤ t) :
    lilBoundary s ≤ lilBoundary t := by
  have h0 : 0 < s := (Real.exp_pos 1).trans_le hs
  have h1 : 1 ≤ Real.log s := (Real.le_log_iff_exp_le h0).2 hs
  have h2 : 0 ≤ Real.log (Real.log s) := Real.log_nonneg h1
  have h3 : Real.log (Real.log s) ≤ Real.log (Real.log t) :=
    Real.log_le_log (by linarith) (Real.log_le_log h0 hst)
  exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) h3 h2 (by linarith))

private theorem eventually_lilBoundary_pos : ∀ᶠ s : ℝ in atTop, 0 < lilBoundary s := by
  filter_upwards [eventually_gt_atTop 0, tendsto_loglog.eventually_gt_atTop 0] with s h1 h2
  exact Real.sqrt_pos.2 (by positivity)

/-- The boundary varies slowly. -/
private theorem eventually_lilBoundary_le :
    ∀ᶠ s : ℝ in atTop, ∀ δ, 0 ≤ δ → ∀ t, s ≤ t → t ≤ (1 + δ) * s →
      lilBoundary t ≤ (1 + δ) * lilBoundary s := by
  filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_loglog.eventually_ge_atTop 1] with s h1 h2 h3 δ hδ t h4 h5
  have h6 : Real.log t ≤ Real.log s * (1 + δ) := by
    have h7 := Real.log_le_log (h1.trans_le h4) h5
    rw [Real.log_mul (by positivity) h1.ne'] at h7
    have h8 := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)
    nlinarith
  have h7 : Real.log (Real.log t) ≤ (1 + δ) * Real.log (Real.log s) := by
    have h8 : 0 < Real.log t := by linarith [Real.log_le_log h1 h4]
    have h9 := Real.log_le_log h8 h6
    rw [Real.log_mul (by positivity) (by positivity)] at h9
    have h10 := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)
    nlinarith
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith) (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, lilBoundary, Real.sq_sqrt (by positivity)]
  have ht : 0 ≤ t := h1.le.trans h4
  calc 2 * t * Real.log (Real.log t) ≤ 2 * ((1 + δ) * s) * ((1 + δ) * Real.log (Real.log s)) := by
        refine mul_le_mul (by linarith) h7 ?_ (by positivity)
        exact Real.log_nonneg (h2.trans (Real.log_le_log h1 h4))
    _ = _ := by ring

/-- A property of all large scales `ρ ^ k` gives a nearby good scale below every large `s`. -/
private theorem eventually_exists_scale {ρ : ℝ} (hρ : 1 < ρ) {P : ℝ → Prop}
    (h : ∀ᶠ k : ℕ in atTop, P (ρ ^ k)) : ∀ᶠ s : ℝ in atTop, ∃ r, P r ∧ r ≤ s ∧ s ≤ ρ * r := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (ρ ^ N), eventually_ge_atTop 1] with s h1 h2
  obtain ⟨k, h3, h4⟩ := exists_nat_pow_near h2 hρ
  refine ⟨ρ ^ k, hN k ?_, h3, by rw [← pow_succ']; exact h4.le⟩
  by_contra hk
  exact absurd (h4.trans_le (pow_le_pow_right₀ hρ.le (by omega : k + 1 ≤ N))) (not_lt.2 h1)

/-- The pairing with the ramp of one increment is the weight at its right end, up to the width. -/
private theorem abs_polyPairing_ramp_sub_le {p : ℝ[X]} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, 0 ≤ y → y ≤ 1 → |p.derivative.eval y| ≤ M) {r : C(I, ℝ)} {u w : ℝ} (hu : 0 ≤ u)
    (huw : u ≤ w) (hw : w ≤ 1) (hr0 : ∀ t : I, (t : ℝ) ≤ u → r t = 0)
    (hr1 : ∀ t : I, w ≤ (t : ℝ) → r t = 1) (hr : ∀ t, |r t| ≤ 1) :
    |polyPairing p r - p.eval w| ≤ M * (w - u) := by
  set W : I := ⟨w, hu.trans huw, hw⟩
  set U : I := ⟨u, hu, huw.trans hw⟩
  have hc : Continuous fun t : I => p.derivative.eval (t : ℝ) * r t :=
    (p.derivative.continuous.comp continuous_subtypeVal).mul r.continuous
  have hi : Integrable fun t : I => p.derivative.eval (t : ℝ) * r t :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : r 1 = 1 := hr1 1 hw
  have h2 : ∫ t : I, p.derivative.eval (t : ℝ) * r t =
      (∫ t in Ico U W, p.derivative.eval (t : ℝ) * r t) + (p.eval 1 - p.eval w) := by
    have h3 : ∫ t in Iio W, p.derivative.eval (t : ℝ) * r t =
        ∫ t in Ico U W, p.derivative.eval (t : ℝ) * r t := by
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := (volume : Measure I))
        (f := fun t : I => p.derivative.eval (t : ℝ) * r t) measurableSet_Iio
        (show Ico U W ⊆ Iio W from Ico_subset_Iio_self) fun t ht => ?_)
      have : (t : ℝ) ≤ u := by
        by_contra h'
        exact ht.2 ⟨(not_le.1 h').le, ht.1⟩
      rw [hr0 t this, mul_zero]
    have h4 : ∫ t in Ici W, p.derivative.eval (t : ℝ) * r t = p.eval 1 - p.eval w := by
      rw [← setIntegral_derivative p W]
      refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [hr1 t ht, mul_one]
    rw [← h3, ← h4, ← compl_Iio, integral_add_compl measurableSet_Iio hi]
  have h3 : |∫ t in Ico U W, p.derivative.eval (t : ℝ) * r t| ≤ M * (w - u) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure I)) (s := Ico U W)
      (f := fun t : I => p.derivative.eval (t : ℝ) * r t) (C := M) (measure_lt_top _ _)
      fun t _ => by
        rw [norm_mul]
        exact (mul_le_mul (hM t t.2.1 t.2.2) (hr t) (abs_nonneg _) hM0).trans (mul_one M).le
    rwa [Measure.real, unitInterval.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.2 huw)] at this
  have e : polyPairing p r - p.eval w = -∫ t in Ico U W, p.derivative.eval (t : ℝ) * r t := by
    rw [polyPairing, h1, h2]; ring
  rw [e, abs_neg]
  exact h3

theorem abs_polyPairing_le (p : ℝ[X]) : ∃ C, 0 ≤ C ∧ ∀ x : C(I, ℝ), |polyPairing p x| ≤ C * ‖x‖ := by
  obtain ⟨M, hM0, hM⟩ := exists_eval_bound p.derivative 1
  refine ⟨|p.eval 1| + M, by positivity, fun x => ?_⟩
  have h1 : |∫ t : I, p.derivative.eval (t : ℝ) * x t| ≤ M * ‖x‖ := by
    refine (norm_integral_le_of_norm_le_const (μ := (volume : Measure I)) (f := fun t : I =>
      p.derivative.eval (t : ℝ) * x t) (C := M * ‖x‖) (ae_of_all _ fun t => ?_)).trans
      (le_of_eq (by rw [probReal_univ, mul_one]))
    rw [norm_mul]
    exact mul_le_mul (hM t t.2.1 t.2.2) (x.norm_coe_le_norm t) (norm_nonneg _) hM0
  have h2 : |p.eval 1 * x 1| ≤ |p.eval 1| * ‖x‖ := by
    rw [abs_mul]; gcongr; exact x.norm_coe_le_norm 1
  rw [polyPairing]
  linarith [abs_sub (p.eval 1 * x 1) (∫ t : I, p.derivative.eval (t : ℝ) * x t)]

private theorem polyPairing_sum_smul (p : ℝ[X]) (n : ℕ) (c : ℕ → ℝ) (r : ℕ → C(I, ℝ)) :
    polyPairing p (∑ j ∈ Finset.range n, c j • r j) = ∑ j ∈ Finset.range n, c j * polyPairing p (r j) := by
  have hadd : ∀ x y, polyPairing p (x + y) = polyPairing p x + polyPairing p y := fun x y => by
    have h0 : polyPairing p (0 - y) = polyPairing p 0 - polyPairing p y := polyPairing_sub p 0 y
    have h1 : polyPairing p (0 : C(I, ℝ)) = 0 := by simp [polyPairing]
    have h2 := polyPairing_sub p x (0 - y)
    rw [h0, h1, show x - (0 - y) = x + y by abel] at h2
    linarith
  have hsmul : ∀ (a : ℝ) y, polyPairing p (a • y) = a * polyPairing p y := fun a y => by
    simp only [polyPairing, smul_apply, smul_eq_mul]
    rw [mul_sub, ← integral_const_mul]
    congr 1
    · ring
    · exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)
  induction n with
  | zero => simp [polyPairing]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hadd, hsmul, ih]

namespace IsLilRegular

variable {x q b : ℕ → ℝ} (h : IsLilRegular x q b)
include h

/-- The pairing of a rescaled path is a window sum, up to the size of the increments. -/
private theorem exists_polyPairing_sub_le (p : ℝ[X]) :
    ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (s ρ : ℝ), 0 < s → 0 < lilBoundary s → 0 ≤ ρ →
      (∀ j, cumulativeClock q j ≤ s → |x j| ≤ ρ) →
      |polyPairing p (lilScaledPath x (cumulativeClock q) n s) * lilBoundary s -
        polyWindowSum p 0 1 s (cumulativeClock q) x n| ≤ C * ρ := by
  obtain ⟨M, hM0, hM⟩ := exists_eval_bound p.derivative 1
  obtain ⟨C, hC0, hC⟩ := abs_polyPairing_le p
  refine ⟨M + C, by positivity, fun n s ρ hs hφ hρ h1 => ?_⟩
  have hmono := monotone_cumulativeClock h.nonneg
  set r : ℕ → C(I, ℝ) := fun j =>
    ⟨fun t => max 0 (min 1 ((t * s - cumulativeClock q j) / (cumulativeClock q (j + 1) - cumulativeClock q j))), by fun_prop⟩
    with hr
  have hr1 : ∀ j t, |r j t| ≤ 1 := fun j t => by
    simp only [hr, ContinuousMap.coe_mk]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  have e1 : lilScaledPath x (cumulativeClock q) n s =
      ∑ j ∈ Finset.range n, (x j / lilBoundary s) • r j := by
    ext t
    rw [lilScaledPath_apply, realClockedSum, Finset.sum_div, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hr, smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
    ring
  have e2 : polyPairing p (lilScaledPath x (cumulativeClock q) n s) * lilBoundary s =
      ∑ j ∈ Finset.range n, x j * polyPairing p (r j) := by
    rw [e1, polyPairing_sum_smul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  rw [e2, polyWindowSum, ← Finset.sum_sub_distrib]
  have hstep : ∀ j ∈ Finset.range n,
      |x j * polyPairing p (r j) - polyWindowWeight p 0 1 (cumulativeClock q (j + 1) / s) * x j| ≤
        M * ρ * (min 1 (cumulativeClock q (j + 1) / s) - min 1 (cumulativeClock q j / s)) +
          C * if cumulativeClock q j < s ∧ s < cumulativeClock q (j + 1) then ρ else 0 := fun j _ => by
    have h0 : 0 ≤ min 1 (cumulativeClock q (j + 1) / s) - min 1 (cumulativeClock q j / s) := by
      rw [sub_nonneg]
      exact min_le_min_left _ (by gcongr; exact hmono j.le_succ)
    have h0' : 0 ≤ C * if cumulativeClock q j < s ∧ s < cumulativeClock q (j + 1) then ρ else 0 := by
      split_ifs <;> positivity
    have h2 : cumulativeClock q (j + 1) - cumulativeClock q j = q j := by rw [cumulativeClock_succ]; ring
    rcases (h.nonneg j).eq_or_lt with h3 | h3
    · rw [h.eq_zero j h3.symm]
      simp only [zero_mul, mul_zero, sub_zero, abs_zero]
      positivity
    have h4 : cumulativeClock q j < cumulativeClock q (j + 1) := by linarith
    have h5 : 0 ≤ cumulativeClock q j := cumulativeClock_nonneg h.nonneg j
    rcases le_or_gt (cumulativeClock q (j + 1)) s with h6 | h6
    · have hu : 0 ≤ cumulativeClock q j / s := by positivity
      have huw : cumulativeClock q j / s ≤ cumulativeClock q (j + 1) / s := by gcongr
      have hw : cumulativeClock q (j + 1) / s ≤ 1 := (div_le_one hs).2 h6
      have h7 := abs_polyPairing_ramp_sub_le (p := p) (r := r j) hM0 hM hu huw hw (fun t ht => by
          rw [le_div_iff₀ hs] at ht
          simp only [hr, ContinuousMap.coe_mk]
          rw [h2]
          exact max_eq_left ((min_le_right _ _).trans
            (div_nonpos_of_nonpos_of_nonneg (by linarith) h3.le))) (fun t ht => by
          rw [div_le_iff₀ hs] at ht
          simp only [hr, ContinuousMap.coe_mk]
          rw [h2, min_eq_left (by rw [one_le_div h3]; linarith), max_eq_right zero_le_one])
          (hr1 j)
      have h8 : polyWindowWeight p 0 1 (cumulativeClock q (j + 1) / s) = p.eval (cumulativeClock q (j + 1) / s) :=
        ite_eq_left ⟨div_pos (by linarith) hs, hw⟩
      have h9 := h1 j (by linarith)
      rw [h8, mul_comm (eval _ p), ← mul_sub, abs_mul, min_eq_right hw,
        min_eq_right (huw.trans hw)]
      have h10 := mul_le_mul h9 h7 (abs_nonneg _) hρ
      linarith
    · have h8 : polyWindowWeight p 0 1 (cumulativeClock q (j + 1) / s) = 0 :=
        ite_eq_right fun h' => absurd ((div_le_one hs).1 h'.2) (not_le.2 h6)
      rw [h8, zero_mul, sub_zero]
      have h11 : 0 ≤ M * ρ * (min 1 (cumulativeClock q (j + 1) / s) - min 1 (cumulativeClock q j / s)) := by positivity
      rcases lt_or_ge (cumulativeClock q j) s with h9 | h9
      · rw [ite_eq_left ⟨h9, h6⟩, abs_mul]
        have h10 : |polyPairing p (r j)| ≤ C := (hC _).trans (mul_le_of_le_one_right hC0
          ((ContinuousMap.norm_le _ zero_le_one).2 (hr1 j)))
        have := mul_le_mul (h1 j h9.le) h10 (abs_nonneg _) hρ
        linarith
      · have h10 : r j = 0 := by
          ext t
          simp only [hr, ContinuousMap.coe_mk, zero_apply]
          rw [h2]
          refine max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ h3.le))
          have : (t : ℝ) * s ≤ 1 * s := mul_le_mul_of_nonneg_right t.2.2 hs.le
          linarith
        have h12 : polyPairing p (0 : C(I, ℝ)) = 0 := by simp [polyPairing]
        rw [h10, h12, mul_zero, abs_zero]
        positivity
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun j => min 1 (cumulativeClock q j / s))]
  have h2 := mul_le_mul_of_nonneg_left (sum_straddle_le hmono s hρ n) hC0
  have h3 : min 1 (cumulativeClock q n / s) - min 1 (cumulativeClock q 0 / s) ≤ 1 := by
    rw [cumulativeClock_zero, zero_div, min_eq_right zero_le_one, sub_zero]; exact min_le_left _ _
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ M * ρ by positivity)
  linarith

/-- The completed sums are controlled by the windows, uniformly in the number of terms. -/
private theorem eventually_abs_doneSum_sub_le {a c ε ρ : ℝ} (hρ : 1 < ρ)
    (hW : ∀ᶠ k : ℕ in atTop, ∀ n, |polyWindowSum 1 a c (ρ ^ k) (cumulativeClock q) x n| ≤
      ε * lilBoundary (ρ ^ k)) :
    ∀ᶠ k : ℕ in atTop, ∀ n w, a * ρ ^ k ≤ w → w ≤ c * ρ ^ k →
      |doneSum x (cumulativeClock q) n w - doneSum x (cumulativeClock q) n (a * ρ ^ k)| ≤
        ε * lilBoundary (ρ ^ k) := by
  filter_upwards [hW] with k h1 n w h2 h3
  obtain ⟨m, hm⟩ := exists_doneSum_sub (x := x) (monotone_cumulativeClock h.nonneg)
    (pow_pos (by linarith : 0 < ρ) k) h2 h3 n
  rw [hm]
  exact h1 m

/-- **Asymptotic equicontinuity of the rescaled paths**, from bounds for window sums at the scales
`2 ^ k`. -/
private theorem equicontinuous_of_windows
    (hW : ∀ a c : ℚ, 0 ≤ a → a ≤ c → ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n,
      |polyWindowSum 1 a c (2 ^ k) (cumulativeClock q) x n| ≤ (√(c - a) + ε) * lilBoundary (2 ^ k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ s : ℝ in atTop, ∀ n, ∀ t t' : I, |(t : ℝ) - t'| ≤ δ →
      |lilScaledPath x (cumulativeClock q) n s t - lilScaledPath x (cumulativeClock q) n s t'| ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (64 / ε ^ 2))
  have hm1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := by linarith
  set θ : ℝ := √(1 / m) with hθ
  have hθ0 : 0 < θ := Real.sqrt_pos.2 (by positivity)
  have hθε : 8 * θ ≤ ε := by
    have h1 : 64 / ε ^ 2 < m := (le_max_right _ _).trans_lt hm
    rw [div_lt_iff₀ (by positivity)] at h1
    refine le_of_sq_le_sq ?_ hε.le
    rw [mul_pow, hθ, Real.sq_sqrt (by positivity), mul_one_div, div_le_iff₀ hm0]
    norm_num
    linarith
  -- the windows `(i / m, (i + 2) / m]`
  have h1 : ∀ᶠ k : ℕ in atTop, ∀ i ∈ Finset.range (2 * m + 1), ∀ n w,
      (i : ℝ) / m * 2 ^ k ≤ w → w ≤ ((i : ℝ) + 2) / m * 2 ^ k →
      |doneSum x (cumulativeClock q) n w - doneSum x (cumulativeClock q) n (i / m * 2 ^ k)| ≤
        3 * θ * lilBoundary (2 ^ k) := by
    refine (Finset.eventually_all _).2 fun i _ => ?_
    refine h.eventually_abs_doneSum_sub_le one_lt_two ?_
    have h2 := hW (i / m) ((i + 2) / m) (by positivity) (by gcongr; linarith) θ hθ0
    push_cast at h2
    filter_upwards [h2, (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually
      eventually_lilBoundary_pos] with k h3 h4 n
    refine (h3 n).trans (mul_le_mul_of_nonneg_right ?_ h4.le)
    have h5 : √(((i : ℝ) + 2) / m - i / m) ≤ 2 * θ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, hθ, Real.sq_sqrt (by positivity), ← sub_div, add_sub_cancel_left,
        mul_one_div]
      gcongr
      norm_num
    linarith
  refine ⟨1 / (2 * m), by positivity, ?_⟩
  filter_upwards [eventually_exists_scale one_lt_two (P := fun r => Real.exp 1 ≤ r ∧
      ∀ i ∈ Finset.range (2 * m + 1), ∀ n w, (i : ℝ) / m * r ≤ w → w ≤ ((i : ℝ) + 2) / m * r →
        |doneSum x (cumulativeClock q) n w - doneSum x (cumulativeClock q) n (i / m * r)| ≤ 3 * θ * lilBoundary r)
      (((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop _).and h1),
    h.eventually_abs_le le_rfl hθ0, eventually_lilBoundary_pos, eventually_gt_atTop 0]
    with s ⟨r, ⟨hr1, hr⟩, hrs, hsr⟩ h2 hφ hs n
  have hr0 : 0 < r := (Real.exp_pos 1).trans_le hr1
  have hφr := lilBoundary_mono hr1 hrs
  have key : ∀ t t' : I, (t : ℝ) ≤ t' → |(t : ℝ) - t'| ≤ 1 / (2 * m) →
      |lilScaledPath x (cumulativeClock q) n s t - lilScaledPath x (cumulativeClock q) n s t'| ≤ ε := by
    intro t t' htt ht
    have ht0 := t.2.1
    have ht1 := t'.2.2
    have h3 : ∀ u : I, |realClockedSum x (cumulativeClock q) n (u * s) - doneSum x (cumulativeClock q) n (u * s)| ≤
        θ * lilBoundary s := fun u => h.abs_realClockedSum_sub_doneSum_le (by positivity) fun j hj =>
      h2 j (hj.trans (by nlinarith [u.2.2]))
    set i := ⌊(t : ℝ) * s / r * m⌋₊ with hi
    have hi1 : (i : ℝ) ≤ t * s / r * m := Nat.floor_le (by positivity)
    have hi2 := Nat.lt_floor_add_one ((t : ℝ) * s / r * m)
    rw [← hi] at hi2
    have hi3 : i ∈ Finset.range (2 * m + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have h4 : (i : ℝ) ≤ 2 * m := by
        refine hi1.trans ?_
        gcongr
        rw [div_le_iff₀ hr0]
        nlinarith [t.2.2]
      exact_mod_cast h4
    have h4 : (i : ℝ) / m * r ≤ t * s := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hm0]
      calc (i : ℝ) * r ≤ t * s / r * m * r := by gcongr
        _ = _ := by field_simp
    have h5 : (t' : ℝ) * s ≤ ((i : ℝ) + 2) / m * r := by
      have h6 : (t : ℝ) * s ≤ ((i : ℝ) + 1) / m * r := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
        calc (t : ℝ) * s * m = t * s / r * m * r := by field_simp
          _ ≤ _ := by gcongr
      have h7 : ((t' : ℝ) - t) * s ≤ 1 / m * r := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at ht
        calc ((t' : ℝ) - t) * s ≤ 1 / (2 * m) * (2 * r) := by gcongr
          _ = _ := by field_simp
      have e : ((i : ℝ) + 2) / m * r = ((i : ℝ) + 1) / m * r + 1 / m * r := by ring
      rw [e]
      linarith
    have htt' : (t : ℝ) * s ≤ t' * s := by gcongr
    have h6 := hr i hi3 n _ h4 (htt'.trans h5)
    have h7 := hr i hi3 n _ (h4.trans htt') h5
    have h8 : 3 * θ * lilBoundary r ≤ 3 * θ * lilBoundary s := by gcongr
    rw [lilScaledPath_apply, lilScaledPath_apply, ← sub_div, abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
    have h9 := mul_le_mul_of_nonneg_right hθε hφ.le
    have h10 := abs_le.1 (h3 t)
    have h11 := abs_le.1 (h3 t')
    have h12 := abs_le.1 h6
    have h13 := abs_le.1 h7
    exact abs_le.2 ⟨by linarith [h10.1, h11.2, h12.1, h13.2],
      by linarith [h10.2, h11.1, h12.2, h13.1]⟩
  intro t t' ht
  rcases le_total (t : ℝ) t' with h3 | h3
  · exact key t t' h3 ht
  · rw [abs_sub_comm]
    exact key t' t h3 (by rwa [abs_sub_comm])

/-- The rescaled paths are bounded. -/
private theorem exists_lilScaledPath_le (hE : ∀ ε > 0, ∃ δ > 0, ∀ᶠ s : ℝ in atTop, ∀ n,
      ∀ t t' : I, |(t : ℝ) - t'| ≤ δ →
      |lilScaledPath x (cumulativeClock q) n s t - lilScaledPath x (cumulativeClock q) n s t'| ≤ ε) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop, ∀ n t, |lilScaledPath x (cumulativeClock q) n s t| ≤ C := by
  obtain ⟨δ, hδ, h1⟩ := hE 1 one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : 0 < 1 / δ).trans hm
  refine ⟨m, hm0.le, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with s h1 hs n t
  have h0 : lilScaledPath x (cumulativeClock q) n s 0 = 0 := by
    rw [lilScaledPath_apply, realClockedSum, Finset.sum_eq_zero, zero_div]
    intro j _
    have h2 : cumulativeClock q (j + 1) - cumulativeClock q j = q j := by rw [cumulativeClock_succ]; ring
    rw [h2, max_eq_left, zero_mul]
    refine (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ (h.nonneg j))
    have := cumulativeClock_nonneg h.nonneg j
    simpa using this
  have h2 : ∀ i : ℕ, i ≤ m → ∀ hi : (i : ℝ) / m * t ∈ I,
      |lilScaledPath x (cumulativeClock q) n s ⟨i / m * t, hi⟩| ≤ i := by
    intro i
    induction i with
    | zero =>
      intro _ hi
      have : (⟨((0 : ℕ) : ℝ) / m * t, hi⟩ : I) = 0 := by ext; simp
      rw [this, h0]; simp
    | succ i ih =>
      intro hi hi'
      have h3 : (i : ℝ) / m * t ∈ I := by
        refine ⟨mul_nonneg (by positivity) t.2.1, le_trans ?_ hi'.2⟩
        refine mul_le_mul_of_nonneg_right ?_ t.2.1
        gcongr
        simp
      have h4 := ih (by omega) h3
      have h5 := h1 n ⟨_, hi'⟩ ⟨_, h3⟩ (by
        simp only
        rw [← sub_mul, ← sub_div]
        push_cast
        rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by positivity) t.2.1)]
        refine (mul_le_of_le_one_right (by positivity) t.2.2).trans ?_
        rw [div_le_iff₀ hm0]
        rw [div_lt_iff₀ hδ] at hm
        linarith)
      have h6 := abs_add_le (lilScaledPath x (cumulativeClock q) n s ⟨_, hi'⟩ -
        lilScaledPath x (cumulativeClock q) n s ⟨_, h3⟩) (lilScaledPath x (cumulativeClock q) n s ⟨_, h3⟩)
      rw [sub_add_cancel] at h6
      push_cast at h5 h6 ⊢
      linarith
  have h3 : (⟨(m : ℝ) / m * t, by rw [div_self hm0.ne', one_mul]; exact t.2⟩ : I) = t := by
    ext; simp only; rw [div_self hm0.ne', one_mul]
  have := h2 m le_rfl (by rw [div_self hm0.ne', one_mul]; exact t.2)
  rwa [h3] at this

/-- Paths at nearby scales are close. -/
private theorem exists_dist_scale_le (hE : ∀ ε > 0, ∃ δ > 0, ∀ᶠ s : ℝ in atTop, ∀ n,
      ∀ t t' : I, |(t : ℝ) - t'| ≤ δ →
      |lilScaledPath x (cumulativeClock q) n s t - lilScaledPath x (cumulativeClock q) n s t'| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ r : ℝ in atTop, ∀ s, r ≤ s → s ≤ (1 + δ) * r → ∀ n,
      ‖lilScaledPath x (cumulativeClock q) n s - lilScaledPath x (cumulativeClock q) n r‖ ≤ ε := by
  obtain ⟨δ, hδ, h1⟩ := hE (ε / 2) (half_pos hε)
  obtain ⟨C, hC0, h2⟩ := h.exists_lilScaledPath_le hE
  have hη0 : 0 < min δ (ε / (2 * (C + 1))) := lt_min hδ (by positivity)
  refine ⟨min δ (ε / (2 * (C + 1))), hη0, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 h1, eventually_forall_ge_atTop.2 h2,
    eventually_lilBoundary_le, eventually_lilBoundary_pos, eventually_ge_atTop (Real.exp 1)]
    with r h1 h2 h3 hφ hr s hrs hsr n
  set η := min δ (ε / (2 * (C + 1))) with hη
  have hr0 : 0 < r := (Real.exp_pos 1).trans_le hr
  have hs0 : 0 < s := hr0.trans_le hrs
  have hφs := lilBoundary_mono hr hrs
  refine (ContinuousMap.norm_le _ hε.le).2 fun t => ?_
  have hθ : r / s * t ∈ I := ⟨mul_nonneg (by positivity) t.2.1,
    (mul_le_of_le_one_left t.2.1 ((div_le_one hs0).2 hrs)).trans t.2.2⟩
  have e : lilScaledPath x (cumulativeClock q) n r t =
      lilScaledPath x (cumulativeClock q) n s ⟨r / s * t, hθ⟩ * (lilBoundary s / lilBoundary r) := by
    rw [lilScaledPath_apply, lilScaledPath_apply]
    have : r / s * t * s = t * r := by field_simp
    simp only
    rw [this]
    have := (hφ.trans_le hφs).ne'
    field_simp
  have h4 := h1 s hrs n t ⟨r / s * t, hθ⟩ (by
    simp only
    have h5 : (t : ℝ) - r / s * t = (1 - r / s) * t := by ring
    have h6 : 1 - r / s ≤ η := by
      rw [sub_le_comm, le_div_iff₀ hs0]
      nlinarith
    have h7 : 0 ≤ 1 - r / s := sub_nonneg.2 ((div_le_one hs0).2 hrs)
    rw [h5, abs_of_nonneg (mul_nonneg h7 t.2.1)]
    exact (mul_le_of_le_one_right h7 t.2.2).trans (h6.trans (min_le_left _ _)))
  have h5 := h2 s hrs n ⟨r / s * t, hθ⟩
  have h6 : lilBoundary s / lilBoundary r - 1 ≤ η := by
    rw [sub_le_iff_le_add, div_le_iff₀ hφ, add_comm η]
    exact h3 η hη0.le s hrs hsr
  have h7 : 0 ≤ lilBoundary s / lilBoundary r - 1 := by
    rw [sub_nonneg, one_le_div hφ]; exact hφs
  have h8 : |lilScaledPath x (cumulativeClock q) n s ⟨r / s * t, hθ⟩ * (lilBoundary s / lilBoundary r - 1)| ≤
      ε / 2 := by
    rw [abs_mul, abs_of_nonneg h7]
    calc _ ≤ C * (ε / (2 * (C + 1))) := by
          refine mul_le_mul h5 (h6.trans (min_le_right _ _)) h7 hC0
      _ = ε / 2 * (C / (C + 1)) := by field_simp
      _ ≤ ε / 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = ε / 2 := mul_one _
  rw [sub_apply, Real.norm_eq_abs, e]
  have e2 : lilScaledPath x (cumulativeClock q) n s t - lilScaledPath x (cumulativeClock q) n s ⟨r / s * t, hθ⟩ *
      (lilBoundary s / lilBoundary r) = (lilScaledPath x (cumulativeClock q) n s t -
        lilScaledPath x (cumulativeClock q) n s ⟨r / s * t, hθ⟩) - lilScaledPath x (cumulativeClock q) n s ⟨r / s * t, hθ⟩ *
          (lilBoundary s / lilBoundary r - 1) := by ring
  rw [e2]
  refine (abs_sub _ _).trans ?_
  linarith

omit h in
private theorem polyL2Norm_eq_sqrt (p : ℝ[X]) : polyL2Norm p = √(∫ t in (0 : ℝ)..1, p.eval t ^ 2) := by
  have h1 := setIntegral_Iic_eq_intervalIntegral (fun s => p.eval s ^ 2) 1
  rw [show Iic (1 : I) = univ from eq_univ_of_forall fun t => unitInterval.le_one',
    setIntegral_univ] at h1
  rw [polyL2Norm, h1]
  rfl

/-- **The functional law of the iterated logarithm for one sample path.** Suppose that at the scales
`ρ ^ k` the window sums of every rational polynomial `p` are asymptotically at most
`(∫_a^c p²)^{1/2} √(2 ρ^k log log ρ^k)`, and that this bound is attained infinitely often on the
windows `(1 / R, 1]`. Then the rescaled paths are relatively compact, and their limit points form
Strassen's ball. -/
theorem isCompact_closure_and_mapClusterPt_iff
    (hU : ∀ (p : ℚ[X]) (a c ρ : ℚ), 0 ≤ a → a ≤ c → 1 < ρ → ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ n,
      |polyWindowSum (p.map (algebraMap ℚ ℝ)) a c ((ρ : ℝ) ^ k) (cumulativeClock q) x n| ≤
        (√(∫ t in (a : ℝ)..c, (p.map (algebraMap ℚ ℝ)).eval t ^ 2) + ε) *
          lilBoundary ((ρ : ℝ) ^ k))
    (hL : ∀ (p : ℚ[X]) (R : ℕ), 2 ≤ R → ∀ ε > 0, ∃ᶠ k : ℕ in atTop, ∀ᶠ n in atTop,
      (√(∫ t in (1 / R : ℝ)..1, (p.map (algebraMap ℚ ℝ)).eval t ^ 2) - ε) *
          lilBoundary ((R : ℝ) ^ k) ≤
        polyWindowSum (p.map (algebraMap ℚ ℝ)) (1 / R) 1 ((R : ℝ) ^ k) (cumulativeClock q) x n) :
    IsCompact (closure (range fun n => lilScaledPath x (cumulativeClock q) n (cumulativeClock q n))) ∧
      ∀ y, MapClusterPt y atTop (fun n => lilScaledPath x (cumulativeClock q) n (cumulativeClock q n)) ↔
        y ∈ strassenBall := by
  have hE : ∀ ε > 0, ∃ δ > 0, ∀ᶠ s : ℝ in atTop, ∀ n, ∀ t t' : I, |(t : ℝ) - t'| ≤ δ →
      |lilScaledPath x (cumulativeClock q) n s t - lilScaledPath x (cumulativeClock q) n s t'| ≤ ε := fun ε hε => by
    refine h.equicontinuous_of_windows (fun a c ha hac ε' hε' => ?_) hε
    have h1 := hU 1 a c 2 ha hac one_lt_two ε' hε'
    simpa using h1
  refine MartingaleLimit.isCompact_closure_and_mapClusterPt_iff (fun n => ?_) (fun ε hε => ?_)
    (fun p ε hε => ?_) (fun p ε hε => ?_)
  · rw [lilScaledPath_apply, realClockedSum, Finset.sum_eq_zero, zero_div]
    intro j _
    have h2 : cumulativeClock q (j + 1) - cumulativeClock q j = q j := by rw [cumulativeClock_succ]; ring
    rw [h2, max_eq_left, zero_mul]
    refine (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg ?_ (h.nonneg j))
    have := cumulativeClock_nonneg h.nonneg j
    simpa using this
  · obtain ⟨δ, hδ, h1⟩ := hE ε hε
    exact ⟨δ, hδ, (h.tendsto.eventually h1).mono fun n hn => hn n⟩
  · -- upper bound
    set P := p.map (algebraMap ℚ ℝ) with hP
    obtain ⟨C, hC0, hC⟩ := abs_polyPairing_le P
    obtain ⟨D, hD0, hD⟩ := h.exists_polyPairing_sub_le P
    obtain ⟨δ, hδ, h1⟩ := h.exists_dist_scale_le hE (show 0 < ε / (3 * (C + 1)) by positivity)
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show (1 : ℝ) < 1 + δ by linarith)
    have hρ1' : 1 < ρ := by exact_mod_cast hρ1
    have h2 := hU p 0 1 ρ le_rfl zero_le_one hρ1' (ε / 3) (by positivity)
    rw [Rat.cast_zero, Rat.cast_one, ← hP] at h2
    have hpow := tendsto_pow_atTop_atTop_of_one_lt hρ1
    have h3 := eventually_exists_scale hρ1 (P := fun r => 0 < r ∧ 0 < lilBoundary r ∧
      (∀ s, r ≤ s → s ≤ (1 + δ) * r → ∀ n,
        ‖lilScaledPath x (cumulativeClock q) n s - lilScaledPath x (cumulativeClock q) n r‖ ≤ ε / (3 * (C + 1))) ∧
      (∀ j, cumulativeClock q j ≤ 1 * r → |x j| ≤ ε / (3 * (D + 1)) * lilBoundary r) ∧
      ∀ n, |polyWindowSum P 0 1 r (cumulativeClock q) x n| ≤
        (√(∫ t in (0 : ℝ)..1, P.eval t ^ 2) + ε / 3) * lilBoundary r)
      ((hpow.eventually_gt_atTop 0).and ((hpow.eventually eventually_lilBoundary_pos).and
        ((hpow.eventually h1).and ((hpow.eventually (h.eventually_abs_le le_rfl
          (by positivity))).and h2))))
    filter_upwards [h.tendsto.eventually h3] with n ⟨r, ⟨hr0, hφ, h4, h5, h6⟩, h7, h8⟩
    have h9 := h4 _ h7 (h8.trans (by gcongr)) n
    have h10 := (hC (lilScaledPath x (cumulativeClock q) n (cumulativeClock q n) - lilScaledPath x (cumulativeClock q) n r)).trans
      (mul_le_mul_of_nonneg_left h9 hC0)
    rw [polyPairing_sub] at h10
    have h11 := hD n r _ hr0 hφ (by positivity) fun j hj => h5 j (by rwa [one_mul])
    have h12 : polyPairing P (lilScaledPath x (cumulativeClock q) n r) ≤ polyL2Norm P + ε / 3 + ε / 3 := by
      have h13 : D * (ε / (3 * (D + 1)) * lilBoundary r) ≤ ε / 3 * lilBoundary r := by
        calc _ = ε / 3 * (D / (D + 1)) * lilBoundary r := by field_simp
          _ ≤ ε / 3 * 1 * lilBoundary r := by
              gcongr; rw [div_le_one (by positivity)]; linarith
          _ = _ := by ring
      rw [polyL2Norm_eq_sqrt]
      refine le_of_mul_le_mul_right ?_ hφ
      linarith [(abs_le.1 h11).2, (abs_le.1 (h6 n)).2]
    have h14 : C * (ε / (3 * (C + 1))) ≤ ε / 3 := by
      calc _ = ε / 3 * (C / (C + 1)) := by field_simp
        _ ≤ ε / 3 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := by ring
    linarith [(abs_le.1 h10).2]
  · -- lower bound
    set P := p.map (algebraMap ℚ ℝ) with hP
    obtain ⟨C, hC0, hC⟩ := abs_polyPairing_le P
    obtain ⟨D, hD0, hD⟩ := h.exists_polyPairing_sub_le P
    obtain ⟨M, hM0, hM⟩ := exists_eval_bound (P ^ 2) 1
    obtain ⟨δ, hδ, h1⟩ := h.exists_dist_scale_le hE (show 0 < ε / (6 * (C + 1)) by positivity)
    obtain ⟨R, hR⟩ := exists_nat_gt (max 2 (M / (ε / 6) ^ 2))
    have hR2 : (2 : ℝ) < R := (le_max_left _ _).trans_lt hR
    have hR2' : 2 ≤ R := by exact_mod_cast hR2.le
    have hR0 : (0 : ℝ) < R := by linarith
    have hR1 : (1 : ℝ) / R ≤ 1 := by rw [div_le_one hR0]; linarith
    have hi : ∀ a c : ℝ, IntervalIntegrable (fun t => P.eval t ^ 2) volume a c := fun a c =>
      (P.continuous.pow 2).intervalIntegrable _ _
    -- the part of the integral before `1 / R` is small
    set A := ∫ t in (0 : ℝ)..(1 / R), P.eval t ^ 2 with hA
    set B := ∫ t in (1 / R : ℝ)..1, P.eval t ^ 2 with hB
    have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg (by positivity) fun _ _ => sq_nonneg _
    have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hR1 fun _ _ => sq_nonneg _
    have hA1 : √A ≤ ε / 6 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1 / (R : ℝ))
        (C := M) (f := fun t => P.eval t ^ 2) fun t ht => by
          rw [uIoc_of_le (by positivity)] at ht
          have := hM t ht.1.le (ht.2.trans hR1)
          rwa [eval_pow] at this
      rw [sub_zero, abs_of_nonneg (by positivity), Real.norm_of_nonneg hA0] at h2
      refine h2.trans ?_
      have h3 := (le_max_right _ _).trans_lt hR
      rw [div_lt_iff₀ (by positivity)] at h3
      rw [mul_one_div, div_le_iff₀ hR0]
      linarith
    have hAB : polyL2Norm P ≤ √A + √B := by
      rw [polyL2Norm_eq_sqrt, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / R))
        (hi (1 / R) 1)]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
      have : 0 ≤ 2 * √A * √B := by positivity
      linarith
    have h2 := hU p 0 (1 / R) R le_rfl (by positivity) (by exact_mod_cast hR2'.trans_lt' one_lt_two)
      (ε / 6) (by positivity)
    push_cast at h2
    rw [← hP, ← hA] at h2
    have hpow := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < R by linarith)
    have hev := (hpow.eventually_gt_atTop 0).and ((hpow.eventually eventually_lilBoundary_pos).and
      ((hpow.eventually h1).and ((hpow.eventually (h.eventually_abs_le (C := 1) le_rfl
        (show 0 < ε / (6 * (D + 1)) by positivity))).and ((hpow.eventually
          (h.eventually_step_le (C := 1) le_rfl hδ)).and h2))))
    have hfr := (hL p R hR2' (ε / 6) (by positivity)).and_eventually hev
    rw [← hP, ← hB] at hfr
    -- the first time after the scale
    have hex : ∀ k : ℕ, ∃ n, (R : ℝ) ^ k < cumulativeClock q n := fun k =>
      (h.tendsto.eventually_gt_atTop _).exists
    classical
    set N : ℕ → ℕ := fun k => Nat.find (hex k) with hN
    have hN1 : ∀ k, (R : ℝ) ^ k < cumulativeClock q (N k) := fun k => Nat.find_spec (hex k)
    have hNt : Tendsto N atTop atTop := by
      refine tendsto_atTop.2 fun m => ?_
      filter_upwards [hpow.eventually_ge_atTop (cumulativeClock q m)] with k hk
      by_contra hcon
      exact absurd ((hN1 k).trans_le (monotone_cumulativeClock h.nonneg (not_le.1 hcon).le))
        (not_lt.2 hk)
    refine hNt.frequently (hfr.mono fun k hk => ?_)
    obtain ⟨h3, hr0, hφ, h4, h5, h6, h7⟩ := hk
    set r : ℝ := (R : ℝ) ^ k with hr
    set n := N k with hn
    have h8 : cumulativeClock q n ≤ (1 + δ) * r := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        have := hN1 k
        rw [← hn, h0, cumulativeClock_zero] at this
        exact absurd this (not_lt.2 hr0.le)
      have h9 : cumulativeClock q m ≤ r := not_lt.1 (Nat.find_min (hex k) (show m < N k by omega))
      have := h6 m (by rwa [one_mul])
      rw [hm, cumulativeClock_succ]
      linarith
    have h9 := h4 _ (hN1 k).le h8 n
    have h10 := (hC (lilScaledPath x (cumulativeClock q) n (cumulativeClock q n) - lilScaledPath x (cumulativeClock q) n r)).trans
      (mul_le_mul_of_nonneg_left h9 hC0)
    rw [polyPairing_sub] at h10
    have h11 := hD n r _ hr0 hφ (by positivity) fun j hj => h5 j (by rwa [one_mul])
    -- the window sum no longer changes after time `n`
    have h12 : (√B - ε / 6) * lilBoundary r ≤ polyWindowSum P (1 / R) 1 r (cumulativeClock q) x n := by
      obtain ⟨n', hn1, hn2⟩ := (h3.and (eventually_ge_atTop n)).exists
      refine hn1.trans (le_of_eq ?_)
      rw [polyWindowSum, polyWindowSum, ← Finset.sum_range_add_sum_Ico _ hn2, add_eq_left]
      refine Finset.sum_eq_zero fun j hj => ?_
      have : r < cumulativeClock q (j + 1) := (hN1 k).trans_le (monotone_cumulativeClock h.nonneg
        ((Finset.mem_Ico.1 hj).1.trans j.le_succ))
      rw [polyWindowWeight, ite_eq_right (fun h' => absurd ((div_le_one hr0).1 h'.2)
        (not_le.2 this)), zero_mul]
    have h13 : polyWindowSum P 0 1 r (cumulativeClock q) x n =
        polyWindowSum P 0 (1 / R) r (cumulativeClock q) x n + polyWindowSum P (1 / R) 1 r (cumulativeClock q) x n := by
      rw [polyWindowSum, polyWindowSum, polyWindowSum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_mul]
      congr 1
      simp only [polyWindowWeight]
      have h14 : (0 : ℝ) < 1 / R := by positivity
      have h14' := hR1
      generalize (1 : ℝ) / R = θ at h14 h14' ⊢
      rcases le_or_gt (cumulativeClock q (j + 1) / r) θ with h15 | h15
      · simp [h15, not_lt.2 h15, h15.trans h14']
      · simp [h15, not_le.2 h15, h14.trans h15]
    have h14 : polyL2Norm P - ε / 6 - ε / 6 - ε / 6 - ε / 6 - ε / 6 ≤
        polyPairing P (lilScaledPath x (cumulativeClock q) n r) := by
      have h15 : D * (ε / (6 * (D + 1)) * lilBoundary r) ≤ ε / 6 * lilBoundary r := by
        calc _ = ε / 6 * (D / (D + 1)) * lilBoundary r := by field_simp
          _ ≤ ε / 6 * 1 * lilBoundary r := by
              gcongr; rw [div_le_one (by positivity)]; linarith
          _ = _ := by ring
      refine le_of_mul_le_mul_right ?_ hφ
      have h16 := mul_le_mul_of_nonneg_right hA1 hφ.le
      have h17 := mul_le_mul_of_nonneg_right hAB hφ.le
      linarith [(abs_le.1 h11).1, (abs_le.1 (h7 n)).1]
    have h15 : C * (ε / (6 * (C + 1))) ≤ ε / 6 := by
      calc _ = ε / 6 * (C / (C + 1)) := by field_simp
        _ ≤ ε / 6 * 1 := by gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := by ring
    linarith [(abs_le.1 h10).1]

end IsLilRegular

end MartingaleLimit
