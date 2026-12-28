/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.FunctionalLIL

/-!
# Stability of the functional law of the iterated logarithm

The rescaled paths of the functional law of the iterated logarithm change by a uniformly negligible
amount if the partial sums change by `o(√(v log log v))` and the clock `v` is replaced by a clock `v'`
with `v / v' → 1`. This is a statement about sequences of real numbers. It allows truncation of the
increments and general norming sequences.

## Main statements

* `tendsto_dist_lilScaledPath`: the distance between the two rescaled paths tends to zero.
* `isCompact_closure_and_mapClusterPt_iff_of_tendsto_dist`: relative compactness and the set of
  limit points of a sequence in a complete metric space do not change under such a perturbation.
-/

open Filter Topology Set
open scoped unitInterval

namespace MartingaleLimit

section Metric

variable {E : Type*} [PseudoMetricSpace E]

private theorem mapClusterPt_of_tendsto_dist {η η' : ℕ → E}
    (h : Tendsto (fun n => dist (η n) (η' n)) atTop (𝓝 0)) {y : E} (hy : MapClusterPt y atTop η') :
    MapClusterPt y atTop η := by
  rw [mapClusterPt_iff_frequently] at hy ⊢
  intro s hs
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hs
  refine ((hy _ (Metric.ball_mem_nhds y (half_pos hε))).and_eventually
    (h.eventually_lt_const (half_pos hε))).mono fun n hn => hs ?_
  have h1 : dist (η' n) y < ε / 2 := hn.1
  have h2 := dist_triangle (η n) (η' n) y
  exact Metric.mem_ball.2 (by linarith [hn.2])

/-- Two sequences whose distance tends to zero are relatively compact together and have the same
limit points. -/
theorem isCompact_closure_and_mapClusterPt_iff_of_tendsto_dist [CompleteSpace E] {η η' : ℕ → E}
    {K : Set E} (h : Tendsto (fun n => dist (η n) (η' n)) atTop (𝓝 0))
    (hη' : IsCompact (closure (range η')) ∧ ∀ y, MapClusterPt y atTop η' ↔ y ∈ K) :
    IsCompact (closure (range η)) ∧ ∀ y, MapClusterPt y atTop η ↔ y ∈ K := by
  refine ⟨?_, fun y => ⟨fun hy => (hη'.2 y).1 (mapClusterPt_of_tendsto_dist
    (by simpa only [dist_comm] using h) hy), fun hy =>
      mapClusterPt_of_tendsto_dist h ((hη'.2 y).2 hy)⟩⟩
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  refine Metric.totallyBounded_iff.2 fun ε hε => ?_
  obtain ⟨t, ht, hts⟩ := Metric.totallyBounded_iff.1
    (hη'.1.totallyBounded.subset subset_closure) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_lt_const (half_pos hε))
  refine ⟨t ∪ η '' Iio N, ht.union ((finite_Iio N).image η), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact mem_iUnion₂.2 ⟨η n, Or.inr ⟨n, hn, rfl⟩, Metric.mem_ball_self hε⟩
  · obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hts (mem_range_self n))
    refine mem_iUnion₂.2 ⟨y, Or.inl hy, Metric.mem_ball.2 ?_⟩
    have h1 := Metric.mem_ball.1 hy'
    have h2 := dist_triangle (η n) (η' n) y
    linarith [hN n hn]

end Metric

/-- If `a n / c n → 0` and `c` increases to infinity, then `max_{k ≤ n} |a k| / c n → 0`. -/
theorem eventually_forall_abs_le_mul {a c : ℕ → ℝ} (h : Tendsto (fun n => a n / c n) atTop (𝓝 0))
    (hc : Tendsto c atTop atTop) (hm : ∀ᶠ m in atTop, ∀ n, m ≤ n → c m ≤ c n) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ k ≤ n, |a k| ≤ ε * c n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hm.and (hc.eventually_gt_atTop 0)).and
    ((tendsto_zero_iff_abs_tendsto_zero _).1 h |>.eventually_lt_const hε))
  have h1 : ∀ᶠ n in atTop, ∑ j ∈ Finset.range N, |a j| ≤ ε * c n :=
    (hc.const_mul_atTop hε).eventually_ge_atTop _
  filter_upwards [h1] with n h1 k hk
  rcases lt_or_ge k N with h2 | h2
  · exact (Finset.single_le_sum (fun j _ => abs_nonneg (a j)) (Finset.mem_range.2 h2)).trans h1
  · obtain ⟨⟨h3, h4⟩, h5⟩ := hN k h2
    simp only [Function.comp_apply, abs_div, abs_of_pos h4] at h5
    rw [div_lt_iff₀ h4] at h5
    exact h5.le.trans (mul_le_mul_of_nonneg_left (h3 n hk) hε.le)

private theorem tendsto_log_div_log {v v' : ℕ → ℝ} (hv' : Tendsto v' atTop atTop)
    (hr : Tendsto (fun n => v n / v' n) atTop (𝓝 1)) :
    Tendsto (fun n => Real.log (v n) / Real.log (v' n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => Real.log (v n / v' n) / Real.log (v' n)) atTop (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    exact this.div_atTop (Real.tendsto_log_atTop.comp hv')
  have h2 := h1.add_const 1
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [hv'.eventually_gt_atTop 1, hr.eventually_const_lt one_pos] with n h3 h4
  have h5 : v n ≠ 0 := fun h => by simp [h] at h4
  rw [Real.log_div h5 (by linarith), sub_div, div_self (Real.log_pos h3).ne']
  ring

private theorem tendsto_of_ratio {v v' : ℕ → ℝ} (hv' : Tendsto v' atTop atTop)
    (hr : Tendsto (fun n => v n / v' n) atTop (𝓝 1)) : Tendsto v atTop atTop := by
  refine (hr.pos_mul_atTop one_pos hv').congr' ?_
  filter_upwards [hv'.eventually_gt_atTop 0] with n h using div_mul_cancel₀ _ h.ne'

/-- `log log v / log log v' → 1` if `v / v' → 1` and `v' → ∞`. -/
theorem tendsto_loglog_div_loglog {v v' : ℕ → ℝ} (hv' : Tendsto v' atTop atTop)
    (hr : Tendsto (fun n => v n / v' n) atTop (𝓝 1)) :
    Tendsto (fun n => Real.log (Real.log (v n)) / Real.log (Real.log (v' n))) atTop (𝓝 1) :=
  tendsto_log_div_log (Real.tendsto_log_atTop.comp hv') (tendsto_log_div_log hv' hr)

/-- `√(2 v log log v)` changes by a factor tending to `1` if `v` does. -/
theorem tendsto_lilBoundary_div {v v' : ℕ → ℝ} (hv' : Tendsto v' atTop atTop)
    (hr : Tendsto (fun n => v n / v' n) atTop (𝓝 1)) :
    Tendsto (fun n => lilBoundary (v n) / lilBoundary (v' n)) atTop (𝓝 1) := by
  have h1 := (hr.mul (tendsto_loglog_div_loglog hv' hr)).sqrt
  rw [one_mul, Real.sqrt_one] at h1
  refine h1.congr' ?_
  have hv := tendsto_of_ratio hv' hr
  filter_upwards [hv.eventually_gt_atTop 0, hv'.eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hv)).eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hv')).eventually_gt_atTop 0]
    with n h2 h3 h4 h5
  simp only [Function.comp_apply] at h4 h5
  rw [lilBoundary, lilBoundary, ← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- `√(2 s log log s) → ∞`. -/
theorem tendsto_lilBoundary : Tendsto lilBoundary atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ Real.tendsto_sqrt_atTop
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    eventually_ge_atTop 0] with s h1 h2
  simp only [Function.comp_apply] at h1
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem eventually_lilBoundary_mono {v : ℕ → ℝ} (hm : Monotone v) (hv : Tendsto v atTop atTop) :
    ∀ᶠ m in atTop, ∀ n, m ≤ n → lilBoundary (v m) ≤ lilBoundary (v n) := by
  filter_upwards [hv.eventually_ge_atTop (Real.exp 1)] with m h n hn
  exact lilBoundary_mono h (hm hn)

private theorem exists_between_clock {v : ℕ → ℝ} {u : ℝ} (h0 : v 0 ≤ u) :
    ∀ n, n ≠ 0 → u ≤ v n → ∃ k < n, v k ≤ u ∧ u ≤ v (k + 1)
  | 0, h, _ => absurd rfl h
  | n + 1, _, h => by
    rcases le_or_gt (v n) u with h1 | h1
    · exact ⟨n, n.lt_succ_self, h1, h⟩
    · have hn : n ≠ 0 := fun h2 => by rw [h2] at h1; exact absurd h0 (not_le.2 h1)
      obtain ⟨k, hk, h2⟩ := exists_between_clock h0 n hn h1.le
      exact ⟨k, hk.trans n.lt_succ_self, h2⟩

/-- Between two consecutive clock values, the path is a convex combination of partial sums. -/
private theorem exists_realClockedSum_eq {x v : ℕ → ℝ} (hv : Monotone v)
    (hx : ∀ j, v (j + 1) = v j → x j = 0) (h0 : v 0 = 0) {n : ℕ} (hn : 0 < v n) {u : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ v n) :
    ∃ k < n, v k ≤ u ∧ u ≤ v (k + 1) ∧ ∃ θ, 0 ≤ θ ∧ θ ≤ 1 ∧ realClockedSum x v n u =
      (1 - θ) * ∑ j ∈ Finset.range k, x j + θ * ∑ j ∈ Finset.range (k + 1), x j := by
  have hn0 : n ≠ 0 := fun h => by rw [h, h0] at hn; exact lt_irrefl _ hn
  obtain ⟨k, hkn, h1, h2⟩ := exists_between_clock (h0.le.trans hu0) n hn0 hu
  refine ⟨k, hkn, h1, h2, max 0 (min 1 ((u - v k) / (v (k + 1) - v k))), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _), ?_⟩
  rw [realClockedSum, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_iff.2 hkn), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_eq_zero (s := Finset.Ico (k + 1) n)]
  · have h3 : ∑ j ∈ Finset.range k, max 0 (min 1 ((u - v j) / (v (j + 1) - v j))) * x j =
        ∑ j ∈ Finset.range k, x j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h4 := (hv (Nat.succ_le_iff.2 (Finset.mem_range.1 hj))).trans h1
      rcases (hv j.le_succ).eq_or_lt with h5 | h5
      · rw [hx j h5.symm, mul_zero]
      · rw [min_eq_left, max_eq_right zero_le_one, one_mul]
        rw [one_le_div (sub_pos.2 h5)]
        exact sub_le_sub_right h4 _
    rw [h3]
    ring
  · intro j hj
    have h4 := h2.trans (hv (Finset.mem_Ico.1 hj).1)
    rw [max_eq_left, zero_mul]
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h4)
      (sub_nonneg.2 (hv j.le_succ)))

private theorem equicontinuous_of_isCompact {η : ℕ → C(I, ℝ)} (h : IsCompact (closure (range η)))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ n (s t : I), |(s : ℝ) - t| < δ → |η n s - η n t| < ε := by
  have h1 : UniformContinuousOn (fun p : C(I, ℝ) × I => p.1 p.2)
      (closure (range η) ×ˢ (univ : Set I)) :=
    (h.prod isCompact_univ).uniformContinuousOn_of_continuous continuous_eval.continuousOn
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.1 h1 ε hε
  refine ⟨δ, hδ, fun n s t hst => ?_⟩
  have h3 : η n ∈ closure (range η) := subset_closure (mem_range_self n)
  have := h2 (η n, s) ⟨h3, mem_univ _⟩ (η n, t) ⟨h3, mem_univ _⟩ (by
    rw [Prod.dist_eq, dist_self]; exact max_lt hδ hst)
  exact this

/-- **Stability of the rescaled paths.** Let `v` and `v'` be increasing clocks with `v / v' → 1`,
`v' → ∞`, and `v' (n + 1) / v' n → 1`, and suppose that the partial sums of `x` and `x'` differ by
`o(√(v log log v))`. If the rescaled paths of `x'` are relatively compact, then their uniform distance
from the rescaled paths of `x` tends to zero. -/
theorem tendsto_dist_lilScaledPath {x v x' v' : ℕ → ℝ} (hv : Monotone v) (h0 : v 0 = 0)
    (hx : ∀ j, v (j + 1) = v j → x j = 0) (hv' : Monotone v') (h0' : v' 0 = 0)
    (hx' : ∀ j, v' (j + 1) = v' j → x' j = 0) (htop : Tendsto v' atTop atTop)
    (hstep : Tendsto (fun n => v' (n + 1) / v' n) atTop (𝓝 1))
    (hr : Tendsto (fun n => v n / v' n) atTop (𝓝 1))
    (hS : Tendsto (fun n => (∑ j ∈ Finset.range n, x j - ∑ j ∈ Finset.range n, x' j) /
      lilBoundary (v n)) atTop (𝓝 0))
    (hc : IsCompact (closure (range fun n => lilScaledPath x' v' n (v' n)))) :
    Tendsto (fun n => dist (lilScaledPath x v n (v n)) (lilScaledPath x' v' n (v' n))) atTop (𝓝 0) := by
  have htopv : Tendsto v atTop atTop := tendsto_of_ratio htop hr
  have hpos : ∀ᶠ n in atTop, 0 < v n := htopv.eventually_gt_atTop 0
  have hpos' : ∀ᶠ n in atTop, 0 < v' n := htop.eventually_gt_atTop 0
  have hr' : Tendsto (fun n => v' n / v n) atTop (𝓝 1) := by
    simpa using hr.inv₀ one_ne_zero
  -- the clocks are uniformly close
  have hd : Tendsto (fun n => (v n - v' n) / v n) atTop (𝓝 0) := by
    have := hr'.const_sub 1
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [hpos] with n h
    rw [sub_div, div_self h.ne']
  have hmv : ∀ᶠ m in atTop, ∀ n, m ≤ n → v m ≤ v n := Eventually.of_forall fun m n h => hv h
  have hstepv : Tendsto (fun n => (v (n + 1) - v n) / v n) atTop (𝓝 0) := by
    have h1 := ((hr.comp (tendsto_add_atTop_nat 1)).mul (hstep.mul hr')).sub_const 1
    rw [one_mul, one_mul, sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hpos', (tendsto_add_atTop_nat 1).eventually hpos'] with n h2 h3 h4
    simp only [Function.comp_apply]
    field_simp
  have hL : Tendsto (fun n => lilBoundary (v n)) atTop atTop := tendsto_lilBoundary.comp htopv
  have hLr : Tendsto (fun n => lilBoundary (v' n) / lilBoundary (v n) - 1) atTop (𝓝 0) := by
    simpa using (tendsto_lilBoundary_div htopv hr').sub_const 1
  obtain ⟨M, hM⟩ := (hc.isBounded.subset subset_closure).exists_norm_le
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (mem_range_self 0))
  refine Metric.tendsto_atTop.2 fun ε hε => eventually_atTop.1 ?_
  obtain ⟨δ, hδ, hE⟩ := equicontinuous_of_isCompact hc (show 0 < ε / 4 by positivity)
  have hη : 0 < ε / (4 * (M + 1)) := by positivity
  filter_upwards [hpos, hpos', eventually_forall_abs_le_mul hd htopv hmv (show 0 < δ / 4 by positivity),
    eventually_forall_abs_le_mul hstepv htopv hmv (show 0 < δ / 4 by positivity),
    eventually_forall_abs_le_mul hS hL (eventually_lilBoundary_mono hv htopv)
      (show 0 < ε / 4 by positivity), hL.eventually_gt_atTop 0,
    (tendsto_lilBoundary.comp htop).eventually_gt_atTop 0,
    ((tendsto_zero_iff_abs_tendsto_zero _).1 hLr).eventually_lt_const hη]
    with n p1 p2 h1 h2 h3 p3 p4 h4
  simp only [Function.comp_apply] at p4 h4
  rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (show 0 ≤ 3 * (ε / 4) by positivity)).2
    fun t => ?_) (by linarith)
  -- comparison at the clock values
  have key : ∀ i ≤ n, |v i - t * v n| ≤ δ / 4 * v n →
      |(∑ j ∈ Finset.range i, x j) / lilBoundary (v n) - lilScaledPath x' v' n (v' n) t| ≤
        3 * (ε / 4) := fun i hi hit => by
    have hmem : v' i / v' n ∈ I :=
      ⟨div_nonneg (h0'.symm.le.trans (hv' (Nat.zero_le i))) p2.le, div_le_one_of_le₀ (hv' hi) p2.le⟩
    have e1 := lilScaledPath_div hv' hx' hi p2 hmem
    have b1 : |(∑ j ∈ Finset.range i, x' j) / lilBoundary (v' n)| ≤ M := by
      rw [← e1]
      exact ((lilScaledPath x' v' n (v' n)).norm_coe_le_norm _).trans (hM _ (mem_range_self n))
    have b2 : |(∑ j ∈ Finset.range i, x j) / lilBoundary (v n) -
        (∑ j ∈ Finset.range i, x' j) / lilBoundary (v n)| ≤ ε / 4 := by
      rw [← sub_div, abs_div, abs_of_pos p3, div_le_iff₀ p3]
      exact h3 i hi
    have b3 : |(∑ j ∈ Finset.range i, x' j) / lilBoundary (v n) -
        (∑ j ∈ Finset.range i, x' j) / lilBoundary (v' n)| ≤ ε / 4 := by
      have e2 : (∑ j ∈ Finset.range i, x' j) / lilBoundary (v n) -
          (∑ j ∈ Finset.range i, x' j) / lilBoundary (v' n) =
          (∑ j ∈ Finset.range i, x' j) / lilBoundary (v' n) *
            (lilBoundary (v' n) / lilBoundary (v n) - 1) := by
        field_simp
      rw [e2, abs_mul]
      calc _ ≤ (M + 1) * (ε / (4 * (M + 1))) :=
            mul_le_mul (by linarith) h4.le (abs_nonneg _) (by linarith)
        _ = ε / 4 := by field_simp
    have b4 : |lilScaledPath x' v' n (v' n) ⟨v' i / v' n, hmem⟩ - lilScaledPath x' v' n (v' n) t| <
        ε / 4 := by
      refine hE n _ _ ?_
      simp only
      have e3 : v' i / v' n - t = (-(v i - v' i) + v' i / v' n * (v n - v' n) + (v i - t * v n)) /
          v n := by
        field_simp
        ring
      rw [e3, abs_div, abs_of_pos p1, div_lt_iff₀ p1]
      have c1 := h1 i hi
      have c2 : |v' i / v' n * (v n - v' n)| ≤ δ / 4 * v n := by
        rw [abs_mul, abs_of_nonneg hmem.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hmem.2).trans (h1 n le_rfl)
      have c3 := abs_add_le (-(v i - v' i) + v' i / v' n * (v n - v' n)) (v i - t * v n)
      have c4 := abs_add_le (-(v i - v' i)) (v' i / v' n * (v n - v' n))
      rw [abs_neg] at c4
      have c5 : 0 < δ * v n := mul_pos hδ p1
      linarith
    rw [e1] at b4
    rw [abs_le] at b2 b3 ⊢
    rw [abs_lt] at b4
    constructor <;> linarith [b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]
  obtain ⟨k, hkn, hk1, hk2, θ, hθ0, hθ1, hθ⟩ := exists_realClockedSum_eq hv hx h0 p1
    (mul_nonneg t.2.1 p1.le) (mul_le_of_le_one_left p1.le t.2.2)
  have hs := (le_abs_self _).trans (h2 k hkn.le)
  have k1 := key k hkn.le (by rw [abs_le]; constructor <;> nlinarith)
  have k2 := key (k + 1) hkn (by rw [abs_le]; constructor <;> nlinarith)
  rw [Real.dist_eq, lilScaledPath_apply x v, hθ]
  have e : ((1 - θ) * ∑ j ∈ Finset.range k, x j + θ * ∑ j ∈ Finset.range (k + 1), x j) /
      lilBoundary (v n) - lilScaledPath x' v' n (v' n) t =
      (1 - θ) * ((∑ j ∈ Finset.range k, x j) / lilBoundary (v n) - lilScaledPath x' v' n (v' n) t) +
        θ * ((∑ j ∈ Finset.range (k + 1), x j) / lilBoundary (v n) -
          lilScaledPath x' v' n (v' n) t) := by ring
  rw [e]
  rw [abs_le] at k1 k2 ⊢
  constructor <;> nlinarith [k1.1, k1.2, k2.1, k2.2]

end MartingaleLimit
