/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.SelfNormalized

/-!
# Changing the clock and the norming of a path

Let `A` and `B` be two clocks for the same partial sums `S i`. If the normalized clocks `A i / A K` and
`B i / B K` are uniformly close in probability and the interpolation of `(A i / A K, S i / √(A K))` is
asymptotically equicontinuous, then the path does not change, up to a uniform error that tends to
zero in probability, when `A` is replaced with `B`, in the clock alone or in the clock and the norming.
This gives the uniform closeness in Theorems 4.2 and 4.4 of Hall and Heyde (1980).

## Main results

* `norm_clockedSum_sub_clockedSum_le`: the deterministic comparison.
* `tendsto_measure_dist_clock`: the comparison in probability, for the clock alone.
* `tendsto_measure_dist_selfNormalizedPath`: the same when the norming changes, too.
* `tendsto_measure_clock_of_sub`: the assumptions on the clocks hold if the clocks themselves are
  uniformly close and their totals have a positive limit.
* `tendsto_measure_clock_of_deterministic`: normalized clocks are uniformly close if one is
  deterministic and they are close at each fixed time.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

section Deterministic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Between two readings of the clock, `clockedSum` is a convex combination of the partial sums. -/
theorem exists_clockedSum_eq {b : ℕ → ℝ} {x : ℕ → E} {K : ℕ} (hb : Monotone b)
    (hx0 : ∀ j < K, b j = b (j + 1) → x j = 0) {r : ℝ} (h0 : b 0 ≤ r) (hr : r ≤ b K) (hK : 0 < K) :
    ∃ i < K, b i ≤ r ∧ r ≤ b (i + 1) ∧ ∃ θ ∈ Icc (0 : ℝ) 1, clockedSum b x K r =
      (1 - θ) • ∑ j ∈ Finset.range i, x j + θ • ∑ j ∈ Finset.range (i + 1), x j := by
  classical
  set i := Nat.findGreatest (fun j => b j ≤ r) (K - 1) with hi
  have hiK : i ≤ K - 1 := Nat.findGreatest_le _
  have h1 : b i ≤ r := Nat.findGreatest_spec (P := fun j => b j ≤ r) (Nat.zero_le _) h0
  have h2 : r ≤ b (i + 1) := by
    rcases hiK.eq_or_lt with h | h
    · rw [h, Nat.sub_add_cancel hK]; exact hr
    · exact (not_le.1 (Nat.findGreatest_is_greatest (P := fun j => b j ≤ r) (Nat.lt_succ_self i)
        h)).le
  set φ : ℕ → ℝ := fun j => max 0 (min 1 ((r - b j) / (b (j + 1) - b j))) with hφ
  refine ⟨i, by omega, h1, h2, φ i, ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  have hlate : ∀ j ∈ Finset.Ico (i + 1) K, φ j • x j = 0 := fun j hj => by
    have h3 : r ≤ b j := h2.trans (hb (Finset.mem_Ico.1 hj).1)
    have h5 : (r - b j) / (b (j + 1) - b j) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hb (Nat.le_succ j)])
    rw [show φ j = 0 from max_eq_left ((min_le_right _ _).trans h5), zero_smul]
  have hearly : ∀ j ∈ Finset.range i, φ j • x j = x j := fun j hj => by
    have hj := Finset.mem_range.1 hj
    rcases (hb (Nat.le_succ j)).eq_or_lt with h4 | h4
    · rw [hx0 j (by omega) h4, smul_zero]
    · have h5 : b (j + 1) ≤ r := (hb hj).trans h1
      have h6 : 1 ≤ (r - b j) / (b (j + 1) - b j) := by
        rw [Nat.succ_eq_add_one] at h4
        rw [one_le_div (by linarith)]; linarith
      rw [show φ j = 1 by simp only [hφ]; rw [min_eq_left h6, max_eq_right zero_le_one], one_smul]
  have e : clockedSum b x K r = ∑ j ∈ Finset.range K, φ j • x j := rfl
  rw [e, ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ K by omega), Finset.sum_eq_zero hlate,
    add_zero, Finset.sum_range_succ, Finset.sum_congr rfl hearly, Finset.sum_range_succ]
  module

/-- **Changing the clock of a path.** Let the normalized clocks `a i / a K` and `b i / b K` differ by
at most `δ`, and let the steps of the second be at most `δ'`. If the path with the clock `a` varies by
at most `ρ` over distances up to `δ + δ'`, then the path with the clock `b` differs from it by at most
`ρ`. -/
theorem norm_clockedSum_sub_clockedSum_le {a b : ℕ → ℝ} {x : ℕ → E} {K : ℕ} (ha : Monotone a)
    (ha0 : a 0 = 0) (hb : Monotone b) (hb0 : b 0 = 0) (haK : 0 < a K) (hbK : 0 < b K)
    (hax : ∀ j < K, a j = a (j + 1) → x j = 0) (hbx : ∀ j < K, b j = b (j + 1) → x j = 0)
    {δ δ' ρ : ℝ} (hab : ∀ i ≤ K, |a i / a K - b i / b K| ≤ δ)
    (hstep : ∀ j < K, b (j + 1) / b K - b j / b K ≤ δ')
    (hω : ∀ s t : unitInterval, dist s t ≤ δ + δ' →
      ‖clockedSum a x K (s * a K) - clockedSum a x K (t * a K)‖ ≤ ρ) (t : unitInterval) :
    ‖clockedSum b x K (t * b K) - clockedSum a x K (t * a K)‖ ≤ ρ := by
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => by rw [h, hb0] at hbK; exact lt_irrefl _ hbK
  obtain ⟨i, hi, h1, h2, θ, hθ, e⟩ := exists_clockedSum_eq hb hbx (r := t * b K)
    (by rw [hb0]; exact mul_nonneg t.2.1 hbK.le) (mul_le_of_le_one_left hbK.le t.2.2) hK
  have h1' : b i / b K ≤ t := (div_le_iff₀ hbK).2 h1
  have h2' : (t : ℝ) ≤ b (i + 1) / b K := (le_div_iff₀ hbK).2 h2
  have h3 := hstep i hi
  have key : ∀ k ≤ K, |b k / b K - t| ≤ δ' →
      ‖∑ j ∈ Finset.range k, x j - clockedSum a x K (t * a K)‖ ≤ ρ := fun k hk hkt => by
    have hs : a k / a K ∈ unitInterval :=
      ⟨div_nonneg (ha0.ge.trans (ha (Nat.zero_le k))) haK.le, (div_le_one haK).2 (ha hk)⟩
    have h4 := hω ⟨a k / a K, hs⟩ t (by
      rw [Subtype.dist_eq, Real.dist_eq]
      calc |a k / a K - t| = |(a k / a K - b k / b K) + (b k / b K - t)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hab k hk) hkt))
    change ‖clockedSum a x K (a k / a K * a K) - _‖ ≤ ρ at h4
    rwa [div_mul_cancel₀ _ haK.ne', clockedSum_apply ha hax hk] at h4
  have k1 := key i hi.le (by rw [abs_le]; constructor <;> linarith)
  have k2 := key (i + 1) hi (by rw [abs_le]; constructor <;> linarith)
  rw [e]
  have e2 : (1 - θ) • ∑ j ∈ Finset.range i, x j + θ • ∑ j ∈ Finset.range (i + 1), x j -
      clockedSum a x K (t * a K) = (1 - θ) • (∑ j ∈ Finset.range i, x j - clockedSum a x K (t * a K)) +
        θ • (∑ j ∈ Finset.range (i + 1), x j - clockedSum a x K (t * a K)) := by module
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ.1, Real.norm_of_nonneg (by linarith [hθ.2])]
  nlinarith [hθ.1, hθ.2]

omit [NormedSpace ℝ E] in
/-- A path on `[0, 1]` that starts at zero and varies by less than one over distances below `δ` is
bounded. -/
theorem norm_le_of_forall_dist_lt {x : C(unitInterval, E)} (h0 : x 0 = 0) {δ : ℝ} {m : ℕ}
    (hm : 1 / δ < m) (hδ : 0 < δ) (h : ∀ s t, dist s t < δ → dist (x s) (x t) < 1)
    (t : unitInterval) : ‖x t‖ ≤ m := by
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / δ).trans hm
  let p : ℕ → unitInterval := fun k => ⟨min 1 ((k : ℝ) / m) * (t : ℝ),
    mul_nonneg (le_min zero_le_one (by positivity)) t.2.1,
    (mul_le_mul (min_le_left _ _) t.2.2 t.2.1 zero_le_one).trans_eq (one_mul 1)⟩
  have hp : ∀ k, dist (p (k + 1)) (p k) < δ := fun k => by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |min 1 (((k + 1 : ℕ) : ℝ) / m) * (t : ℝ) - min 1 ((k : ℝ) / m) * t| < δ
    rw [← sub_mul, abs_mul, abs_of_nonneg t.2.1]
    have h1 : |min 1 (((k + 1 : ℕ) : ℝ) / m) - min 1 ((k : ℝ) / m)| ≤ 1 / m := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
      rw [← sub_div, abs_div, abs_of_pos hm0]
      push_cast; simp
    calc _ ≤ 1 / (m : ℝ) * 1 := mul_le_mul h1 t.2.2 t.2.1 (by positivity)
      _ < δ := by rw [mul_one, div_lt_iff₀ hm0]; rwa [div_lt_iff₀ hδ, mul_comm] at hm
  have h2 : ∀ k : ℕ, ‖x (p k)‖ ≤ k := fun k => by
    induction k with
    | zero =>
      have : p 0 = 0 := Subtype.ext (by simp [p])
      simp [this, h0]
    | succ k ih =>
      have h3 := h _ _ (hp k)
      rw [dist_eq_norm] at h3
      have h4 := norm_le_norm_add_norm_sub' (x (p (k + 1))) (x (p k))
      push_cast; linarith
  have h3 : p m = t := Subtype.ext (by simp [p, div_self hm0.ne'])
  simpa [h3] using h2 m

end Deterministic

section Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ι : Type*} {l : Filter ι}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A B : ι → ℕ → Ω → ℝ} {X : ι → ℕ → Ω → E} {K : ι → ℕ}

theorem tendsto_measure_zero_of_subset_union {s u v : ι → Set Ω} (hu : Tendsto (fun n => μ (u n)) l (𝓝 0))
    (hv : Tendsto (fun n => μ (v n)) l (𝓝 0)) (h : ∀ n, s n ⊆ u n ∪ v n) :
    Tendsto (fun n => μ (s n)) l (𝓝 0) := by
  have h1 := hu.add hv
  rw [add_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => (measure_mono (h n)).trans (measure_union_le _ _)

/-- The path with the clock `B` and the norming `√(A K)`: the interpolation of the points
`(B i / B K, S i / √(A K))`. -/
noncomputable def reclockedPath (a b : ℕ → ℝ) (x : ℕ → E) (K : ℕ) : C(unitInterval, E) :=
  ⟨fun t => (√(a K))⁻¹ • clockedSum b x K (t * b K),
    ((continuous_clockedSum b x K).comp (by fun_prop)).const_smul _⟩

/-- **Changing the clock in probability.** Let the normalized clocks `A i / A K` and `B i / B K` be
uniformly close in probability, and let the largest step of the second tend to zero in probability. If
the self-normalized paths with the clock `A` are asymptotically equicontinuous, then the paths with
the clock `B` and the same norming are uniformly close to them in probability. -/
theorem tendsto_measure_dist_clock
    (hA : ∀ n ω, Monotone fun j => A n j ω) (hA0 : ∀ n ω, A n 0 ω = 0)
    (hB : ∀ n ω, Monotone fun j => B n j ω) (hB0 : ∀ n ω, B n 0 ω = 0)
    (hAX : ∀ n, ∀ᵐ ω ∂μ, ∀ j < K n, A n j ω = A n (j + 1) ω → X n j ω = 0)
    (hBX : ∀ n, ∀ᵐ ω ∂μ, ∀ j < K n, B n j ω = B n (j + 1) ω → X n j ω = 0)
    (hpos : Tendsto (fun n => μ {ω | A n (K n) ω ≤ 0 ∨ B n (K n) ω ≤ 0}) l (𝓝 0))
    (hAB : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ i ≤ K n,
      ε ≤ |A n i ω / A n (K n) ω - B n i ω / B n (K n) ω|}) l (𝓝 0))
    (hstep : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ j < K n,
      ε ≤ B n (j + 1) ω / B n (K n) ω - B n j ω / B n (K n) ω}) l (𝓝 0))
    (hE : AsympEquicontinuousInMeasure μ
      (fun n ω => selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n)) l)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε ≤ dist
      (reclockedPath (fun j => A n j ω) (fun j => B n j ω) (fun j => X n j ω) (K n))
      (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n))}) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, h1⟩ := hE (ε / 2) (half_pos hε) (η / 2) hη2
  have h2 := (hpos.add (hAB (δ / 3) (by positivity))).add (hstep (δ / 3) (by positivity))
  rw [add_zero, add_zero] at h2
  filter_upwards [h1, ENNReal.tendsto_nhds_zero.1 h2 _ hη2] with n h1 h2
  have hae : ∀ᵐ ω ∂μ, ω ∈ {ω | ε ≤ dist
      (reclockedPath (fun j => A n j ω) (fun j => B n j ω) (fun j => X n j ω) (K n))
      (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n))} →
      ω ∈ {ω | ∃ s t, dist s t < δ ∧ ε / 2 ≤ dist
        (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n) s)
        (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n) t)} ∪
      ({ω | A n (K n) ω ≤ 0 ∨ B n (K n) ω ≤ 0} ∪ {ω | ∃ i ≤ K n,
        δ / 3 ≤ |A n i ω / A n (K n) ω - B n i ω / B n (K n) ω|} ∪ {ω | ∃ j < K n,
        δ / 3 ≤ B n (j + 1) ω / B n (K n) ω - B n j ω / B n (K n) ω}) := by
    filter_upwards [hAX n, hBX n] with ω hax hbx hω
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    obtain ⟨c1, ⟨⟨c2, c3⟩, c4⟩, c5⟩ := hcon
    have hsq : 0 < √(A n (K n) ω) := Real.sqrt_pos.2 c2
    refine absurd hω (not_le.2 (lt_of_le_of_lt ?_ (half_lt_self hε)))
    refine (ContinuousMap.dist_le (half_pos hε).le).2 fun t => ?_
    have h3 := norm_clockedSum_sub_clockedSum_le (hA n ω) (hA0 n ω) (hB n ω) (hB0 n ω) c2 c3 hax hbx
      (δ := δ / 3) (δ' := δ / 3) (ρ := √(A n (K n) ω) * (ε / 2)) (fun i hi => (c4 i hi).le)
      (fun j hj => (c5 j hj).le) (fun s t hst => by
        have h4 := (c1 s t (hst.trans_lt (by linarith))).le
        rw [dist_eq_norm, selfNormalizedPath_apply, selfNormalizedPath_apply, ← smul_sub, norm_smul,
          norm_inv, Real.norm_of_nonneg hsq.le, inv_mul_le_iff₀ hsq] at h4
        exact h4) t
    rw [dist_eq_norm]
    change ‖(√(A n (K n) ω))⁻¹ • clockedSum (fun j => B n j ω) (fun j => X n j ω) (K n)
      (t * B n (K n) ω) - (√(A n (K n) ω))⁻¹ • clockedSum (fun j => A n j ω) (fun j => X n j ω) (K n)
      (t * A n (K n) ω)‖ ≤ _
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hsq.le, inv_mul_le_iff₀ hsq]
    exact h3
  calc _ ≤ _ := measure_mono_ae hae
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add h1
        (((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans h2))
    _ = η := ENNReal.add_halves η

/-- **Changing the clock and the norming in probability.** If, in addition, the ratio of the two
normings tends to one in probability, then the self-normalized paths with the clocks `A` and `B` are
uniformly close in probability. -/
theorem tendsto_measure_dist_selfNormalizedPath
    (hA : ∀ n ω, Monotone fun j => A n j ω) (hA0 : ∀ n ω, A n 0 ω = 0)
    (hB : ∀ n ω, Monotone fun j => B n j ω) (hB0 : ∀ n ω, B n 0 ω = 0)
    (hAX : ∀ n, ∀ᵐ ω ∂μ, ∀ j < K n, A n j ω = A n (j + 1) ω → X n j ω = 0)
    (hBX : ∀ n, ∀ᵐ ω ∂μ, ∀ j < K n, B n j ω = B n (j + 1) ω → X n j ω = 0)
    (hpos : Tendsto (fun n => μ {ω | A n (K n) ω ≤ 0 ∨ B n (K n) ω ≤ 0}) l (𝓝 0))
    (hAB : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ i ≤ K n,
      ε ≤ |A n i ω / A n (K n) ω - B n i ω / B n (K n) ω|}) l (𝓝 0))
    (hstep : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ j < K n,
      ε ≤ B n (j + 1) ω / B n (K n) ω - B n j ω / B n (K n) ω}) l (𝓝 0))
    (hr : ∀ ε > 0, Tendsto (fun n => μ {ω | ε ≤ |√(A n (K n) ω) / √(B n (K n) ω) - 1|}) l (𝓝 0))
    (hE : AsympEquicontinuousInMeasure μ
      (fun n ω => selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n)) l)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε ≤ dist
      (selfNormalizedPath (fun j => B n j ω) (fun j => X n j ω) (K n))
      (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n))}) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨δ, hδ, h1⟩ := hE 1 one_pos (η / 2) hη2
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / δ).trans hm
  set c : ℝ := min 1 (ε / (4 * m)) with hc
  have hc0 : 0 < c := lt_min one_pos (by positivity)
  have h2 := (hpos.add (tendsto_measure_dist_clock hA hA0 hB hB0 hAX hBX hpos hAB hstep hE
    (ε := ε / 4) (by positivity))).add (hr c hc0)
  rw [add_zero, add_zero] at h2
  filter_upwards [h1, ENNReal.tendsto_nhds_zero.1 h2 _ hη2] with n h1 h2
  have hsub : {ω | ε ≤ dist
      (selfNormalizedPath (fun j => B n j ω) (fun j => X n j ω) (K n))
      (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n))} ⊆
      {ω | ∃ s t, dist s t < δ ∧ 1 ≤ dist
        (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n) s)
        (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n) t)} ∪
      ({ω | A n (K n) ω ≤ 0 ∨ B n (K n) ω ≤ 0} ∪ {ω | ε / 4 ≤ dist
        (reclockedPath (fun j => A n j ω) (fun j => B n j ω) (fun j => X n j ω) (K n))
        (selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n))} ∪
        {ω | c ≤ |√(A n (K n) ω) / √(B n (K n) ω) - 1|}) := fun ω hω => by
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    obtain ⟨c1, ⟨⟨c2, c3⟩, c4⟩, c5⟩ := hcon
    set ξ := selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n) with hξ
    set ζ := reclockedPath (fun j => A n j ω) (fun j => B n j ω) (fun j => X n j ω) (K n) with hζ
    set ρ := √(A n (K n) ω) / √(B n (K n) ω) with hρ
    have hsA : 0 < √(A n (K n) ω) := Real.sqrt_pos.2 c2
    have hsB : 0 < √(B n (K n) ω) := Real.sqrt_pos.2 c3
    have hξ0 : ξ 0 = 0 := by
      have h5 := clockedSum_apply (x := fun j => X n j ω) (K := 0) (i := 0) (hA n ω) (by simp) le_rfl
      rw [hξ, selfNormalizedPath_apply]
      have h6 : clockedSum (fun j => A n j ω) (fun j => X n j ω) (K n) 0 = 0 := by
        unfold clockedSum
        refine Finset.sum_eq_zero fun j _ => ?_
        have h7 : 0 ≤ A n j ω := (hA0 n ω).ge.trans (hA n ω (Nat.zero_le j))
        have h8 : (0 - A n j ω) / (A n (j + 1) ω - A n j ω) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hA n ω (Nat.le_succ j)])
        rw [max_eq_left ((min_le_right _ _).trans h8), zero_smul]
      rw [show ((0 : unitInterval) : ℝ) * A n (K n) ω = 0 by simp, h6, smul_zero]
    have hb := norm_le_of_forall_dist_lt hξ0 hm hδ c1
    refine absurd hω (not_le.2 (lt_of_le_of_lt (b := 3 * ε / 4) ?_ (by linarith)))
    refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
    have e : selfNormalizedPath (fun j => B n j ω) (fun j => X n j ω) (K n) t = ρ • ζ t := by
      rw [selfNormalizedPath_apply]
      change _ = ρ • (√(A n (K n) ω))⁻¹ • clockedSum (fun j => B n j ω) (fun j => X n j ω) (K n)
        (t * B n (K n) ω)
      rw [smul_smul, hρ]
      congr 1
      field_simp
    have h3 : ‖ζ t - ξ t‖ ≤ ε / 4 := by
      rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist t).trans c4.le
    have h4 : |ρ - 1| ≤ 1 := c5.le.trans (min_le_left _ _)
    have h5 : |ρ - 1| * m ≤ ε / 4 := by
      calc _ ≤ ε / (4 * m) * m := by
            gcongr; exact c5.le.trans (min_le_right _ _)
        _ = ε / 4 := by field_simp
    have h6 : |ρ| ≤ 2 := by
      have := abs_add_le (ρ - 1) 1
      rw [sub_add_cancel, abs_one] at this; linarith
    rw [dist_eq_norm, e, show ρ • ζ t - ξ t = ρ • (ζ t - ξ t) + (ρ - 1) • ξ t by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h7 : |ρ| * ‖ζ t - ξ t‖ ≤ 2 * (ε / 4) := mul_le_mul h6 h3 (norm_nonneg _) two_pos.le
    have h8 : |ρ - 1| * ‖ξ t‖ ≤ |ρ - 1| * m := by gcongr; exact hb t
    linarith
  calc _ ≤ _ := measure_mono hsub
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add h1
        (((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)).trans h2))
    _ = η := ENNReal.add_halves η

/-- A sequence with an almost surely positive limit in probability is bounded away from zero in
probability. -/
theorem exists_measure_lt_le [IsFiniteMeasure μ] {V : ι → Ω → ℝ} {Q : Ω → ℝ} (hQm : AEMeasurable Q μ)
    (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω) (hV : TendstoInMeasure μ V l Q) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ c > 0, ∀ᶠ n in l, μ {ω | V n ω < c} ≤ η := by
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have h1 : Tendsto (fun k : ℕ => μ {ω | Q ω ≤ 1 / ((k : ℝ) + 1)}) atTop
      (𝓝 (μ (⋂ k : ℕ, {ω | Q ω ≤ 1 / ((k : ℝ) + 1)}))) := by
    refine tendsto_measure_iInter_atTop (fun k => nullMeasurableSet_le hQm aemeasurable_const)
      (fun i j hij ω hω => ?_) ⟨0, measure_ne_top _ _⟩
    exact le_trans (show Q ω ≤ _ from hω) (one_div_le_one_div_of_le (by positivity)
      (by have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith))
  have h2 : μ (⋂ k : ℕ, {ω | Q ω ≤ 1 / ((k : ℝ) + 1)}) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hQ0)
    have h3 : ∀ k : ℕ, Q ω ≤ 1 / ((k : ℝ) + 1) := fun k => mem_iInter.1 hω k
    exact not_lt.2 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h3)
  rw [h2] at h1
  obtain ⟨k, hk⟩ := (ENNReal.tendsto_nhds_zero.1 h1 _ hη2).exists
  set d : ℝ := 1 / ((k : ℝ) + 1) with hd
  have hd0 : 0 < d := by positivity
  refine ⟨d / 2, half_pos hd0, ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (tendstoInMeasure_iff_norm.1 hV (d / 2) (half_pos hd0)) _
    hη2] with n hn
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le {ω | Q ω ≤ d}
    {ω | d / 2 ≤ ‖V n ω - Q ω‖}).trans ((add_le_add hk hn).trans_eq (ENNReal.add_halves η)))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_le, Real.norm_eq_abs, abs_lt] at hcon hω
  linarith [hcon.1, hcon.2.1]

/-- **Clocks that are uniformly close and have a positive total.** If `A i - B i` tends to zero in
probability, uniformly in `i ≤ K`, if the largest step of `A` tends to zero in probability, and if
`A K → Q > 0` in probability, then the normalized clocks satisfy the assumptions of
`tendsto_measure_dist_selfNormalizedPath`. -/
theorem tendsto_measure_clock_of_sub [IsFiniteMeasure μ]
    (hB : ∀ n ω, Monotone fun j => B n j ω) (hB0 : ∀ n ω, B n 0 ω = 0) {Q : Ω → ℝ}
    (hQm : AEMeasurable Q μ) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n => A n (K n)) l Q)
    (hAB : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ i ≤ K n, ε ≤ |A n i ω - B n i ω|}) l (𝓝 0))
    (hstep : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ j < K n, ε ≤ A n (j + 1) ω - A n j ω}) l (𝓝 0)) :
    Tendsto (fun n => μ {ω | A n (K n) ω ≤ 0 ∨ B n (K n) ω ≤ 0}) l (𝓝 0) ∧
    (∀ ε > 0, Tendsto (fun n => μ {ω | ∃ i ≤ K n,
      ε ≤ |A n i ω / A n (K n) ω - B n i ω / B n (K n) ω|}) l (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n => μ {ω | ∃ j < K n,
      ε ≤ B n (j + 1) ω / B n (K n) ω - B n j ω / B n (K n) ω}) l (𝓝 0)) ∧
    ∀ ε > 0, Tendsto (fun n => μ {ω | ε ≤ |√(A n (K n) ω) / √(B n (K n) ω) - 1|}) l (𝓝 0) := by
  -- off a set of small probability, `A K ≥ c`, and all errors are at most `κ`
  have key : ∀ s : ι → Set Ω, (∀ c > 0, ∃ κ > 0, ∀ n ω, c ≤ A n (K n) ω →
      (∀ i ≤ K n, |A n i ω - B n i ω| < κ) → (∀ j < K n, A n (j + 1) ω - A n j ω < κ) → ω ∉ s n) →
      Tendsto (fun n => μ (s n)) l (𝓝 0) := fun s hs => by
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
    obtain ⟨c, hc, h1⟩ := exists_measure_lt_le hQm hQ0 hQ hη2
    obtain ⟨κ, hκ, h2⟩ := hs c hc
    have h3 := (hAB κ hκ).add (hstep κ hκ)
    rw [add_zero] at h3
    filter_upwards [h1, ENNReal.tendsto_nhds_zero.1 h3 _ hη2] with n h1 h3
    have hsub : s n ⊆ {ω | A n (K n) ω < c} ∪ ({ω | ∃ i ≤ K n, κ ≤ |A n i ω - B n i ω|} ∪
        {ω | ∃ j < K n, κ ≤ A n (j + 1) ω - A n j ω}) := fun ω hω => by
      by_contra hcon
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le, not_lt] at hcon
      exact h2 n ω hcon.1 hcon.2.1 hcon.2.2 hω
    calc _ ≤ _ := measure_mono hsub
      _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add h1
          ((measure_union_le _ _).trans h3))
      _ = η := ENNReal.add_halves η
  have hB1 : ∀ n ω i, 0 ≤ B n i ω := fun n ω i => (hB0 n ω).ge.trans (hB n ω (Nat.zero_le i))
  refine ⟨key _ fun c hc => ⟨c / 2, half_pos hc, fun n ω h1 h2 _ => ?_⟩, fun ε hε => key _ fun c hc =>
    ⟨min (c / 2) (ε * c / 4), by positivity, fun n ω h1 h2 _ => ?_⟩, fun ε hε => key _ fun c hc =>
    ⟨min (c / 2) (ε * c / 8), by positivity, fun n ω h1 h2 h3 => ?_⟩, fun ε hε => key _ fun c hc =>
    ⟨min (c / 2) (ε * c / 4), by positivity, fun n ω h1 h2 _ => ?_⟩⟩
  · have h4 := abs_lt.1 (h2 (K n) le_rfl)
    simp only [mem_ofPred_eq, not_or, not_le]
    constructor <;> linarith [h4.2]
  · have h4 := abs_lt.1 ((h2 (K n) le_rfl).trans_le (min_le_left _ _))
    have h5 := (h2 (K n) le_rfl).trans_le (min_le_right _ _)
    have hAK : 0 < A n (K n) ω := hc.trans_le h1
    have hBK : 0 < B n (K n) ω := by linarith [h4.2]
    simp only [mem_ofPred_eq, not_exists, not_and, not_le]
    intro i hi
    have h6 := (h2 i hi).trans_le (min_le_right _ _)
    have h7 : B n i ω / B n (K n) ω ≤ 1 := (div_le_one hBK).2 (hB n ω hi)
    have h8 : 0 ≤ B n i ω / B n (K n) ω := div_nonneg (hB1 n ω i) hBK.le
    have e : A n i ω / A n (K n) ω - B n i ω / B n (K n) ω = ((A n i ω - B n i ω) -
        B n i ω / B n (K n) ω * (A n (K n) ω - B n (K n) ω)) / A n (K n) ω := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hAK, div_lt_iff₀ hAK]
    calc _ ≤ |A n i ω - B n i ω| + |B n i ω / B n (K n) ω * (A n (K n) ω - B n (K n) ω)| := abs_sub _ _
      _ ≤ ε * c / 4 + 1 * (ε * c / 4) := by
          rw [abs_mul, abs_of_nonneg h8]
          exact add_le_add h6.le (mul_le_mul h7 h5.le (abs_nonneg _) zero_le_one)
      _ < ε * c := by nlinarith [mul_pos hε hc]
      _ ≤ ε * A n (K n) ω := by gcongr
  · have h4 := abs_lt.1 ((h2 (K n) le_rfl).trans_le (min_le_left _ _))
    have hBK : c / 2 < B n (K n) ω := by linarith [h4.2]
    have hBK0 : 0 < B n (K n) ω := (half_pos hc).trans hBK
    simp only [mem_ofPred_eq, not_exists, not_and, not_le]
    intro j hj
    have h5 := abs_lt.1 ((h2 j hj.le).trans_le (min_le_right _ _))
    have h6 := abs_lt.1 ((h2 (j + 1) hj).trans_le (min_le_right _ _))
    have h7 := (h3 j hj).trans_le (min_le_right _ _)
    rw [← sub_div, div_lt_iff₀ hBK0]
    nlinarith [h5.1, h5.2, h6.1, h6.2]
  · have h4 := abs_lt.1 ((h2 (K n) le_rfl).trans_le (min_le_left _ _))
    have h5 := (h2 (K n) le_rfl).trans_le (min_le_right _ _)
    have hAK : 0 < A n (K n) ω := hc.trans_le h1
    have hBK : c / 2 < B n (K n) ω := by linarith [h4.2]
    have hBK0 : 0 < B n (K n) ω := (half_pos hc).trans hBK
    have hsB := Real.sqrt_pos.2 hBK0
    have hsA := Real.sqrt_nonneg (A n (K n) ω)
    simp only [mem_ofPred_eq, not_le]
    have e : √(A n (K n) ω) / √(B n (K n) ω) - 1 =
        (A n (K n) ω - B n (K n) ω) / (√(B n (K n) ω) * (√(A n (K n) ω) + √(B n (K n) ω))) := by
      rw [eq_div_iff (by positivity), div_sub_one hsB.ne', div_mul_eq_mul_div,
        div_eq_iff hsB.ne']
      nlinarith [Real.mul_self_sqrt hAK.le, Real.mul_self_sqrt hBK0.le]
    rw [e, abs_div, abs_of_pos (by positivity : 0 < √(B n (K n) ω) * (√(A n (K n) ω) + √(B n (K n) ω))),
      div_lt_iff₀ (by positivity)]
    have h6 : B n (K n) ω ≤ √(B n (K n) ω) * (√(A n (K n) ω) + √(B n (K n) ω)) := by
      nlinarith [Real.mul_self_sqrt hBK0.le, mul_nonneg hsB.le hsA]
    calc _ < ε * c / 4 := h5
      _ < ε * B n (K n) ω := by nlinarith
      _ ≤ _ := by gcongr

/-- **A deterministic clock.** Let `b` be a deterministic increasing clock, and let `m n t` be the last
index at which it is at most `t b K`. If `A (m n t) / A K → t` in probability for every `t ∈ [0, 1]`,
then the normalized clocks `A i / A K` and `b i / b K` are uniformly close in probability. -/
theorem tendsto_measure_clock_of_deterministic
    (hA : ∀ n ω, Monotone fun j => A n j ω) (hA0 : ∀ n ω, A n 0 ω = 0) {b : ι → ℕ → ℝ}
    (hb : ∀ n, Monotone (b n)) (hb0 : ∀ n, b n 0 = 0) (hbK : ∀ᶠ n in l, 0 < b n (K n))
    (hpos : Tendsto (fun n => μ {ω | A n (K n) ω ≤ 0}) l (𝓝 0))
    {m : ι → ℝ → ℕ}
    (hm : ∀ n t, 0 ≤ t → b n (m n t) ≤ t * b n (K n))
    (hm' : ∀ n t, ∀ i ≤ K n, b n i ≤ t * b n (K n) → i ≤ m n t)
    (h : ∀ t : unitInterval, ∀ ε > 0, Tendsto (fun n => μ {ω | ε ≤
      |A n (m n t) ω / A n (K n) ω - t|}) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ∃ i ≤ K n,
      ε ≤ |A n i ω / A n (K n) ω - b n i / b n (K n)|}) l (𝓝 0) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (4 / ε)
  have hM0 : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 4 / ε).trans hM
  have hM1 : 1 / (M : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hM0]; rw [div_lt_iff₀ hε] at hM; linarith
  let t : ℕ → unitInterval := fun k => ⟨min 1 ((k : ℝ) / M), le_min zero_le_one (by positivity),
    min_le_left _ _⟩
  have ht : ∀ k ≤ M, (t k : ℝ) = k / M := fun k hk =>
    min_eq_right ((div_le_one hM0).2 (by exact_mod_cast hk))
  have h1 : Tendsto (fun n => μ {ω | A n (K n) ω ≤ 0} + ∑ k ∈ Finset.range (M + 1),
      μ {ω | ε / 4 ≤ |A n (m n (t k)) ω / A n (K n) ω - t k|}) l (𝓝 0) := by
    simpa using hpos.add (tendsto_finsetSum _ fun k _ => h (t k) (ε / 4) (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hbK] with n hbn
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le {ω | A n (K n) ω ≤ 0}
    (⋃ k ∈ Finset.range (M + 1), {ω | ε / 4 ≤ |A n (m n (t k)) ω / A n (K n) ω - t k|})).trans
      (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
  by_contra hcon
  simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le, Finset.mem_range] at hcon
  obtain ⟨hAK, hk⟩ := hcon
  obtain ⟨i, hi, hiε⟩ := hω
  refine absurd hiε (not_le.2 ?_)
  set r := b n i / b n (K n) with hr
  have hr0 : 0 ≤ r := div_nonneg ((hb0 n).ge.trans (hb n (Nat.zero_le i))) hbn.le
  have hr1 : r ≤ 1 := (div_le_one hbn).2 (hb n hi)
  have hbi : b n i = r * b n (K n) := by rw [hr]; field_simp
  have hA1 : 0 ≤ A n i ω / A n (K n) ω :=
    div_nonneg ((hA0 n ω).ge.trans (hA n ω (Nat.zero_le i))) hAK.le
  have hA2 : A n i ω / A n (K n) ω ≤ 1 := (div_le_one hAK).2 (hA n ω hi)
  have hfl := Nat.floor_le (mul_nonneg hr0 hM0.le)
  have hfl' := Nat.lt_floor_add_one (r * M)
  set k := ⌊r * M⌋₊ with hkdef
  have hkM : k ≤ M := by
    have : (k : ℝ) ≤ M := hfl.trans (by nlinarith)
    exact_mod_cast this
  have hr2 : (k : ℝ) / M ≤ r := (div_le_iff₀ hM0).2 hfl
  have hr3 : r < ((k : ℝ) + 1) / M := (lt_div_iff₀ hM0).2 hfl'
  rw [abs_lt]
  constructor
  · -- the lower bound
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0] at hr3
      simp only [CharP.cast_eq_zero, zero_add] at hr3
      linarith
    · have h2 := abs_lt.1 (hk (k - 1) (by omega))
      rw [ht (k - 1) (by omega), Nat.cast_sub h0, Nat.cast_one] at h2
      have h3 : m n ((k - 1 : ℝ) / M) ≤ i := by
        by_contra h4
        have h5 := (hb n (not_le.1 h4).le).trans (hm n _ (div_nonneg (by
          have : (1 : ℝ) ≤ k := by exact_mod_cast h0
          linarith) hM0.le))
        rw [hbi] at h5
        have h6 := le_of_mul_le_mul_right h5 hbn
        have h7 : ((k : ℝ) - 1) / M < k / M := by gcongr; linarith
        linarith
      have h4 : A n (m n ((k - 1 : ℝ) / M)) ω / A n (K n) ω ≤ A n i ω / A n (K n) ω := by
        gcongr; exact hA n ω h3
      have h5 : ((k : ℝ) - 1) / M = ((k : ℝ) + 1) / M - 2 * (1 / M) := by field_simp; ring
      rw [h5] at h2 h4
      linarith [h2.1]
  · -- the upper bound
    rcases hkM.eq_or_lt with h0 | h0
    · have : (1 : ℝ) ≤ r := by rw [h0, div_self hM0.ne'] at hr2; exact hr2
      linarith
    · have h2 := abs_lt.1 (hk (k + 1) (by omega))
      rw [ht (k + 1) h0, Nat.cast_add, Nat.cast_one] at h2
      have h3 : i ≤ m n (((k : ℝ) + 1) / M) := hm' n _ i hi (by rw [hbi]; gcongr)
      have h4 : A n i ω / A n (K n) ω ≤ A n (m n (((k : ℝ) + 1) / M)) ω / A n (K n) ω := by
        gcongr; exact hA n ω h3
      have h5 : ((k : ℝ) + 1) / M = (k : ℝ) / M + 1 / M := by ring
      rw [h5] at h2 h4
      linarith [h2.2]

end Probability

end MartingaleLimit
