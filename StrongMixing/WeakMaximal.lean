/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Maximal

/-!
# A maximal inequality for probabilities, with far terms in `L¹`

`StrongMixing.Maximal` bounds the second moment of the maximum of the partial sums. For the strong law of
large numbers with variables that have only a moment of order below two, one needs a bound for
probabilities in which the dependence beyond a lag `p` enters only through `E |E[Y k | 𝒢 (k - p)]|`. The
inequality here is the one behind Theorem 3.2 of Rio (2017), stated for adapted variables with no other
condition on the dependence.

## Main results

* `indicator_runningMaxSum_le`: the inequality for one path.
* `sq_mul_measureReal_le_runningMaxSum_le`: the maximal inequality.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace StrongMixing

/-- The projection on `[0, 1]`. -/
noncomputable def unitClip (y : ℝ) : ℝ := max 0 (min 1 y)

theorem unitClip_nonneg (y : ℝ) : 0 ≤ unitClip y := le_max_left _ _

theorem unitClip_le_one (y : ℝ) : unitClip y ≤ 1 := max_le zero_le_one (min_le_left _ _)

@[fun_prop]
theorem continuous_unitClip : Continuous unitClip := by unfold unitClip; fun_prop

theorem unitClip_mono : Monotone unitClip := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem unitClip_sub_le {y z : ℝ} (h : y ≤ z) : unitClip z - unitClip y ≤ z - y := by
  unfold unitClip
  rcases max_cases 0 (min 1 y) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases max_cases 0 (min 1 z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases min_cases 1 y with ⟨h3, _⟩ | ⟨h3, _⟩ <;> rcases min_cases 1 z with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
    rw [h1, h2] <;> linarith

/-- The weight of the next term: it depends on the last partial sum and on the running maximum, and
vanishes at the start. -/
noncomputable def runningMaxWeight (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  unitClip (∑ i ∈ Finset.range k, x i) - unitClip (runningMaxSum x k - 1)

theorem runningMaxWeight_zero (x : ℕ → ℝ) : runningMaxWeight x 0 = 0 := by simp [runningMaxWeight, runningMaxSum, unitClip]

theorem abs_runningMaxWeight_le (x : ℕ → ℝ) (k : ℕ) : |runningMaxWeight x k| ≤ 1 := by
  rw [runningMaxWeight, abs_le]
  constructor <;> linarith [unitClip_nonneg (∑ i ∈ Finset.range k, x i), unitClip_nonneg (runningMaxSum x k - 1),
    unitClip_le_one (∑ i ∈ Finset.range k, x i), unitClip_le_one (runningMaxSum x k - 1)]

theorem abs_runningMaxWeight_succ_sub_le (x : ℕ → ℝ) (k : ℕ) : |runningMaxWeight x (k + 1) - runningMaxWeight x k| ≤ |x k| := by
  have h1 := sum_le_runningMaxSum x (le_refl k)
  have h2 : runningMaxSum x k ≤ runningMaxSum x (k + 1) := le_max_left _ _
  have e : ∑ i ∈ Finset.range (k + 1), x i = ∑ i ∈ Finset.range k, x i + x k := Finset.sum_range_succ _ _
  have h3 := unitClip_sub_le (sub_le_sub_right h2 1)
  have h4 := unitClip_mono (sub_le_sub_right h2 1)
  simp only [runningMaxWeight, e]
  rcases le_or_gt 0 (x k) with hx | hx
  · have h5 : runningMaxSum x (k + 1) ≤ runningMaxSum x k + x k := by
      rw [runningMaxSum, e]; exact max_le (by linarith) (by linarith)
    have h6 := unitClip_sub_le (le_add_of_nonneg_right hx : ∑ i ∈ Finset.range k, x i ≤ _ + x k)
    have h7 := unitClip_mono (le_add_of_nonneg_right hx : ∑ i ∈ Finset.range k, x i ≤ _ + x k)
    rw [abs_of_nonneg hx, abs_le]
    constructor <;> linarith
  · have h5 : runningMaxSum x (k + 1) = runningMaxSum x k := by
      rw [runningMaxSum, e]; exact max_eq_left (by linarith)
    have h6 := unitClip_sub_le (by linarith : ∑ i ∈ Finset.range k, x i + x k ≤ ∑ i ∈ Finset.range k, x i)
    have h7 := unitClip_mono (by linarith : ∑ i ∈ Finset.range k, x i + x k ≤ ∑ i ∈ Finset.range k, x i)
    rw [h5, abs_of_neg hx, abs_le]
    constructor <;> linarith

/-- The square of the positive part, continued by its tangent from one on. -/
theorem unitClip_mul_add_le (y x : ℝ) : unitClip (y + x) * (2 * (y + x) - unitClip (y + x)) ≤
    unitClip y * (2 * y - unitClip y) + 2 * unitClip y * x + x ^ 2 := by
  have key : ∀ z b : ℝ, 0 ≤ b → b ≤ 1 → (b - unitClip z) * (z - unitClip z) ≤ 0 := fun z b h0 h1 => by
    unfold unitClip
    rcases max_cases 0 (min 1 z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rcases min_cases 1 z with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
      rw [h2] <;> nlinarith
  have h := key y (unitClip (y + x)) (unitClip_nonneg _) (unitClip_le_one _)
  nlinarith [sq_nonneg (unitClip (y + x) - unitClip y - x)]

/-- **The inequality for one path.** -/
theorem indicator_runningMaxSum_le (x : ℕ → ℝ) (n : ℕ) : (if 2 ≤ runningMaxSum x n then (1 : ℝ) else 0) ≤
    ∑ k ∈ Finset.range n, (x k ^ 2 + 2 * (runningMaxWeight x k * x k)) := by
  set S : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, x i with hS
  set g : ℕ → ℝ := fun k => unitClip (runningMaxSum x k - 1) with hg
  have eS : ∀ k, S (k + 1) = S k + x k := fun k => Finset.sum_range_succ _ _
  have h1 : (if 2 ≤ runningMaxSum x n then (1 : ℝ) else 0) ≤ g n := by
    split_ifs with h
    · simp only [hg, unitClip]
      rw [min_eq_left (by linarith)]; exact le_max_right _ _
    · exact unitClip_nonneg _
  have h2 : ∀ n, g n ≤ g n * (2 * S n - 1) - 2 * ∑ k ∈ Finset.range n, g k * x k := fun n => by
    induction n with
    | zero => simp [hg, unitClip, runningMaxSum]
    | succ n ih =>
      rw [Finset.sum_range_succ, eS]
      have h3 : g (n + 1) - g n ≤ (g (n + 1) - g n) * (2 * (S n + x n) - 1) := by
        rcases max_cases (runningMaxSum x n) (S (n + 1)) with ⟨h4, _⟩ | ⟨h4, h5⟩
        · have : g (n + 1) = g n := by
            simp only [hg, runningMaxSum]; exact congrArg (fun z => unitClip (z - 1)) h4
          simp [this]
        · have h6 : g (n + 1) = unitClip (S n + x n - 1) := by
            simp only [hg, runningMaxSum]; rw [← eS]; exact congrArg (fun z => unitClip (z - 1)) h4
          have h7 : 0 ≤ g (n + 1) - g n :=
            sub_nonneg.2 (unitClip_mono (sub_le_sub_right (le_max_left _ _) 1))
          rcases le_or_gt (S n + x n) 1 with h8 | h8
          · have h9 : g (n + 1) = 0 := by
              rw [h6, unitClip]; exact max_eq_left ((min_le_right _ _).trans (by linarith))
            have h10 : g n = 0 := le_antisymm (by linarith) (unitClip_nonneg _)
            simp [h9, h10]
          · nlinarith
      nlinarith
  have h3 : ∀ n, unitClip (S n) * (2 * S n - unitClip (S n)) ≤
      ∑ k ∈ Finset.range n, (x k ^ 2 + 2 * (unitClip (S k) * x k)) := fun n => by
    induction n with
    | zero => simp [hS, unitClip]
    | succ n ih =>
      rw [Finset.sum_range_succ, eS]
      have := unitClip_mul_add_le (S n) (x n)
      nlinarith
  have h4 : g n * (2 * S n - 1) ≤ unitClip (S n) * (2 * S n - unitClip (S n)) := by
    have h5 : 0 ≤ g n := unitClip_nonneg _
    have h6 : g n ≤ 1 := unitClip_le_one _
    unfold unitClip
    rcases max_cases 0 (min 1 (S n)) with ⟨h7, _⟩ | ⟨h7, _⟩ <;> rcases min_cases 1 (S n) with ⟨h8, _⟩ | ⟨h8, _⟩ <;>
      rw [h7] <;> rcases le_total 0 (2 * S n - 1) with h9 | h9 <;> nlinarith [sq_nonneg (S n - 1)]
  have e : ∑ k ∈ Finset.range n, (x k ^ 2 + 2 * (runningMaxWeight x k * x k)) =
      ∑ k ∈ Finset.range n, (x k ^ 2 + 2 * (unitClip (S k) * x k)) - 2 * ∑ k ∈ Finset.range n, g k * x k := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [runningMaxWeight, hS, hg]; ring
  rw [e]
  linarith [h2 n, h3 n]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ}

theorem stronglyMeasurable_runningMaxWeight_of_lt {Ω : Type*} {m : MeasurableSpace Ω} {Y : ℕ → Ω → ℝ} {n : ℕ}
    (h : ∀ i < n, StronglyMeasurable (Y i)) : StronglyMeasurable fun ω => runningMaxWeight (fun i => Y i ω) n := by
  have h1 : StronglyMeasurable fun ω => ∑ i ∈ Finset.range n, Y i ω :=
    Finset.stronglyMeasurable_fun_sum _ fun i hi => h i (Finset.mem_range.1 hi)
  exact (continuous_unitClip.comp_stronglyMeasurable h1).sub
    (continuous_unitClip.comp_stronglyMeasurable ((stronglyMeasurable_runningMaxSum_of_lt h).sub
      stronglyMeasurable_const))

/-- The product of the weight and the next term, by telescoping back to the lag `p`. -/
theorem integral_runningMaxWeight_mul_le {x : ℝ} (hx : 0 < x) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) {p : ℕ} (hp : 1 ≤ p) (k : ℕ) :
    ∫ ω, runningMaxWeight (fun i => x⁻¹ * Y i ω) k * Y k ω ∂μ ≤
      x⁻¹ * ∑ j ∈ (Finset.range k).filter (fun j => k < j + p), ∫ ω, ‖Y j ω‖ * ‖(μ[Y k | 𝒢 j]) ω‖ ∂μ +
        if p ≤ k then ∫ ω, ‖(μ[Y k | 𝒢 (k - p)]) ω‖ ∂μ else 0 := by
  set w : ℕ → Ω → ℝ := fun j ω => runningMaxWeight (fun i => x⁻¹ * Y i ω) j with hw
  have hwm : ∀ j m, (∀ i < j, i ≤ m) → StronglyMeasurable[𝒢 m] (w j) := fun j m h =>
    stronglyMeasurable_runningMaxWeight_of_lt fun i hi => ((hYm i).mono (𝒢.mono (h i hi))).const_mul _
  have hwb : ∀ j ω, ‖w j ω‖ ≤ 1 := fun j ω => abs_runningMaxWeight_le _ _
  have hYi : Integrable (Y k) μ := (hY k).integrable one_le_two
  have hwL : ∀ j, MemLp (w j) 2 μ := fun j => MemLp.of_bound
    (((hwm j j fun i hi => hi.le).mono (𝒢.le j)).aestronglyMeasurable) 1 (.of_forall (hwb j))
  have hwi : ∀ j, Integrable (fun ω => w j ω * Y k ω) μ := fun j => (hwL j).integrable_mul (hY k)
  have hE : ∀ m, MemLp (μ[Y k | 𝒢 m]) 2 μ := fun m => (hY k).condExp one_le_two
  -- a product with a variable that is known at time `m`
  have hpull : ∀ {f g : Ω → ℝ} {m : ℕ}, MemLp f 2 μ → MemLp g 2 μ → StronglyMeasurable[𝒢 m] f →
      (∀ ω, ‖f ω‖ ≤ ‖g ω‖) → ∫ ω, f ω * Y k ω ∂μ ≤ ∫ ω, ‖g ω‖ * ‖(μ[Y k | 𝒢 m]) ω‖ ∂μ :=
    fun {f g m} hf hg hfm hfg => by
      have h1 := abs_integral_inner_le (𝒢.le m) hf hfm (hY k)
      simp only [RCLike.inner_apply, conj_trivial] at h1
      simp only [mul_comm (Y k _)] at h1
      refine (le_abs_self _).trans (h1.trans (integral_mono (hf.norm.integrable_mul (hE m).norm)
        (hg.norm.integrable_mul (hE m).norm) fun ω => ?_))
      exact mul_le_mul_of_nonneg_right (hfg ω) (norm_nonneg _)
  have hinc : ∀ j, ∫ ω, (w (j + 1) ω - w j ω) * Y k ω ∂μ ≤ x⁻¹ * ∫ ω, ‖Y j ω‖ * ‖(μ[Y k | 𝒢 j]) ω‖ ∂μ := by
    intro j
    have h1 := hpull (m := j) ((hwL (j + 1)).sub (hwL j)) ((hY j).const_mul x⁻¹)
      ((hwm (j + 1) j fun i hi => Nat.lt_succ_iff.1 hi).sub (hwm j j fun i hi => hi.le))
      fun ω => abs_runningMaxWeight_succ_sub_le _ _
    simp only [norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hx.le), mul_assoc] at h1
    rwa [integral_const_mul] at h1
  have htel : ∀ m, m ≤ k → ∫ ω, w k ω * Y k ω ∂μ ≤ ∫ ω, w m ω * Y k ω ∂μ +
      x⁻¹ * ∑ j ∈ Finset.Ico m k, ∫ ω, ‖Y j ω‖ * ‖(μ[Y k | 𝒢 j]) ω‖ ∂μ := fun m hm => by
    have h1 : ∀ ω, w k ω * Y k ω = w m ω * Y k ω + ∑ j ∈ Finset.Ico m k, (w (j + 1) ω - w j ω) * Y k ω :=
      fun ω => by rw [← Finset.sum_mul, Finset.sum_Ico_sub (fun j => w j ω) hm]; ring
    have h2 : ∀ j, Integrable (fun ω => (w (j + 1) ω - w j ω) * Y k ω) μ := fun j =>
      ((hwL (j + 1)).sub (hwL j)).integrable_mul (hY k)
    simp_rw [h1]
    rw [integral_add (hwi m) (integrable_finsetSum _ fun j _ => h2 j), integral_finsetSum _ fun j _ => h2 j,
      Finset.mul_sum]
    exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => hinc j)
  by_cases hpk : p ≤ k
  · have e : (Finset.range k).filter (fun j => k < j + p) = Finset.Ico (k - p + 1) k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [e, ite_eq_left hpk, add_comm]
    refine (htel (k - p + 1) (by omega)).trans (add_le_add ?_ le_rfl)
    have h1 := hpull (m := k - p) (hwL (k - p + 1)) (memLp_const (1 : ℝ))
      (hwm _ _ fun i hi => Nat.lt_succ_iff.1 hi) fun ω => by simpa using hwb (k - p + 1) ω
    simpa using h1
  · have e : (Finset.range k).filter (fun j => k < j + p) = Finset.Ico 0 k := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [e, ite_eq_right hpk, add_zero]
    refine (htel 0 (Nat.zero_le k)).trans (le_of_eq ?_)
    simp [hw, runningMaxWeight_zero]

/-- **Maximal inequality for probabilities** (Rio 1995). The dependence at lags below `p` enters through
products, and the dependence at the lag `p` only through a conditional mean. -/
theorem sq_mul_measureReal_le_runningMaxSum_le {x : ℝ} (hx : 0 < x) (hY : ∀ i, MemLp (Y i) 2 μ)
    (hYm : ∀ i, StronglyMeasurable[𝒢 i] (Y i)) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    x ^ 2 * μ.real {ω | 2 * x ≤ runningMaxSum (fun i => Y i ω) n} ≤
      ∑ k ∈ Finset.range n, (∫ ω, Y k ω ^ 2 ∂μ +
        2 * ∑ j ∈ (Finset.range k).filter (fun j => k < j + p), ∫ ω, ‖Y j ω‖ * ‖(μ[Y k | 𝒢 j]) ω‖ ∂μ +
        2 * x * if p ≤ k then ∫ ω, ‖(μ[Y k | 𝒢 (k - p)]) ω‖ ∂μ else 0) := by
  have hscale : ∀ (y : ℕ → ℝ) n, runningMaxSum (fun i => x⁻¹ * y i) n = x⁻¹ * runningMaxSum y n := fun y n => by
    induction n with
    | zero => simp [runningMaxSum]
    | succ n ih =>
      rw [runningMaxSum, runningMaxSum, ih, ← Finset.mul_sum, mul_max_of_nonneg _ _ (inv_nonneg.2 hx.le)]
  have hwm : ∀ k, StronglyMeasurable fun ω => runningMaxWeight (fun i => x⁻¹ * Y i ω) k := fun k =>
    stronglyMeasurable_runningMaxWeight_of_lt fun i _ => ((hYm i).mono (𝒢.le i)).const_mul _
  have hwL : ∀ k, MemLp (fun ω => runningMaxWeight (fun i => x⁻¹ * Y i ω) k) 2 μ := fun k =>
    MemLp.of_bound (hwm k).aestronglyMeasurable 1 (.of_forall fun ω => abs_runningMaxWeight_le _ _)
  have hi : ∀ k, Integrable (fun ω => runningMaxWeight (fun i => x⁻¹ * Y i ω) k * Y k ω) μ := fun k =>
    (hwL k).integrable_mul (hY k)
  have hi2 : ∀ k, Integrable (fun ω => Y k ω ^ 2 + 2 * x * (runningMaxWeight (fun i => x⁻¹ * Y i ω) k * Y k ω)) μ :=
    fun k => (hY k).integrable_sq.add ((hi k).const_mul _)
  have hrm : StronglyMeasurable fun ω => runningMaxSum (fun i => Y i ω) n :=
    stronglyMeasurable_runningMaxSum_of_lt fun i _ => (hYm i).mono (𝒢.le i)
  have hA : MeasurableSet {ω | 2 * x ≤ runningMaxSum (fun i => Y i ω) n} :=
    measurableSet_le measurable_const hrm.measurable
  have h1 : x ^ 2 * μ.real {ω | 2 * x ≤ runningMaxSum (fun i => Y i ω) n} ≤ ∫ ω, ∑ k ∈ Finset.range n,
      (Y k ω ^ 2 + 2 * x * (runningMaxWeight (fun i => x⁻¹ * Y i ω) k * Y k ω)) ∂μ := by
    rw [← integral_indicator_one hA, ← integral_const_mul]
    refine integral_mono (((integrable_indicator_iff hA).2 (integrable_const _).integrableOn).const_mul _)
      (integrable_finsetSum _ fun k _ => hi2 k) fun ω => ?_
    have h2 := mul_le_mul_of_nonneg_left (indicator_runningMaxSum_le (fun i => x⁻¹ * Y i ω) n) (sq_nonneg x)
    rw [hscale, Finset.mul_sum] at h2
    have e : (2 ≤ x⁻¹ * runningMaxSum (fun i => Y i ω) n) ↔ 2 * x ≤ runningMaxSum (fun i => Y i ω) n := by
      rw [inv_mul_eq_div, le_div_iff₀ hx]
    simp only [e] at h2
    refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)))
    · simp [Set.indicator_apply]
    · field_simp
  refine h1.trans ?_
  rw [integral_finsetSum _ fun k _ => hi2 k]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_add (hY k).integrable_sq ((hi k).const_mul _), integral_const_mul]
  have h3 := mul_le_mul_of_nonneg_left (integral_runningMaxWeight_mul_le hx hY hYm hp k) (by positivity : 0 ≤ 2 * x)
  rw [mul_add, ← mul_assoc (2 * x) x⁻¹, mul_assoc 2 x x⁻¹, mul_inv_cancel₀ hx.ne', mul_one] at h3
  linarith

end StrongMixing
