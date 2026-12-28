/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.MartingaleCLT
import MartingaleLimit.WindowSums
import Mathlib.Algebra.Polynomial.Cardinal

/-!
# The functional law of the iterated logarithm for martingales

Let `X` be square-integrable martingale differences with partial sums `S` and conditional variance
process `V n = ∑_{j<n} E[X j ² | ℱ j]`. The rescaled path `η n` on `[0, 1]` takes the value
`S k / √(2 V n log log V n)` at time `V k / V n` for `k ≤ n` and is linear in between. Suppose that
`|X j| ≤ B j` with `B j` known at time `j`. Almost surely on the event where `V n → ∞` and
`B n ² log log V (n + 1) / V (n + 1) → 0`, the sequence `η` is relatively compact in `C([0, 1])`, and
its set of limit points is Strassen's ball: the functions `x t = ∫_0^t h` with `∫ h ² ≤ 1`.

The usual proofs embed the martingale in a Brownian motion. The proof here works with the martingale
itself, by exponential inequalities for weighted sums (`MartingaleLimit.WindowSums`) and duality in
the Cameron–Martin space (`MartingaleLimit.StrassenBall`).

## Main statements

* `ae_functional_iteratedLog`: the functional law of the iterated logarithm.
* `ae_functional_iteratedLog_of_abs_le`: bounded increments.
* `ae_limsup_functional_iteratedLog`: for every continuous functional `Φ`, the limsup of `Φ (η n)`
  is the maximum of `Φ` over Strassen's ball.
* `sSup_eval_one_strassenBall`: for `Φ x = x 1` this maximum is `1`, which is the classical law.
* `ae_tendsto_infDist_strassenBall`: the distance of `η n` to the ball tends to zero.

## References

* V. Strassen (1964), *An invariance principle for the law of the iterated logarithm*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 3.
* P. Hall and C. C. Heyde (1980), *Martingale Limit Theory and Its Application*, Chapter 4. The
  condition on the increments here is the one of Stout's law of the iterated logarithm.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal unitInterval

namespace MartingaleLimit

/-! ### Consequences of a compact cluster set -/

section Cluster

variable {E : Type*} [TopologicalSpace E] {η : ℕ → E} {K : Set E}

/-- If a sequence is relatively compact with set of limit points `K`, then for every continuous
real function `Φ`, the limsup of `Φ (η n)` is the supremum of `Φ` over `K`. -/
theorem limsup_comp_eq_sSup_image (hc : IsCompact (closure (range η)))
    (hK : ∀ x, MapClusterPt x atTop η ↔ x ∈ K) {Φ : E → ℝ} (hΦ : Continuous Φ) :
    limsup (fun n => Φ (η n)) atTop = sSup (Φ '' K) := by
  have hmem : ∀ n, η n ∈ closure (range η) := fun n => subset_closure (mem_range_self n)
  have hsub : K ⊆ closure (range η) := fun x hx =>
    isClosed_closure.mem_of_mapClusterPt ((hK x).2 hx) (Eventually.of_forall hmem)
  have hne : K.Nonempty := by
    obtain ⟨x, -, hx⟩ := hc.exists_mapClusterPt_of_frequently
      (Eventually.of_forall hmem : ∀ᶠ n in atTop, η n ∈ closure (range η)).frequently
    exact ⟨x, (hK x).1 hx⟩
  have hbdd : BddAbove (Φ '' closure (range η)) := (hc.image hΦ).bddAbove
  have hbdd' : BddBelow (Φ '' closure (range η)) := (hc.image hΦ).bddBelow
  have hbK : BddAbove (Φ '' K) := hbdd.mono (image_mono hsub)
  have hb1 : IsBoundedUnder (· ≤ ·) atTop fun n => Φ (η n) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, eventually_map.2 (Eventually.of_forall fun n => hM (mem_image_of_mem Φ (hmem n)))⟩
  have hb2 : IsCoboundedUnder (· ≤ ·) atTop fun n => Φ (η n) := by
    obtain ⟨M, hM⟩ := hbdd'
    exact IsBoundedUnder.isCoboundedUnder_le
      ⟨M, eventually_map.2 (Eventually.of_forall fun n => hM (mem_image_of_mem Φ (hmem n)))⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (csSup_le (hne.image Φ) ?_)
  · refine limsup_le_of_le hb2 ?_
    by_contra hcon
    have h1 : ∃ᶠ n in atTop, η n ∈ closure (range η) ∩ {x | sSup (Φ '' K) + ε ≤ Φ x} :=
      (not_eventually.1 hcon).mono fun n hn => ⟨hmem n, (not_le.1 hn).le⟩
    obtain ⟨x, hx, hx'⟩ := (hc.inter_right
      (isClosed_le continuous_const hΦ)).exists_mapClusterPt_of_frequently h1
    have h2 := le_csSup hbK (mem_image_of_mem Φ ((hK x).1 hx'))
    have h3 : sSup (Φ '' K) + ε ≤ Φ x := hx.2
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have h1 : ∃ᶠ n in atTop, η n ∈ {y | Φ x - ε / 2 < Φ y} :=
      ((hK x).2 hx).frequently ((isOpen_lt continuous_const hΦ).mem_nhds (by
        change Φ x - ε / 2 < Φ x; linarith))
    have h2 : Φ x - ε / 2 ≤ limsup (fun n => Φ (η n)) atTop :=
      le_limsup_of_frequently_le (h1.mono fun n hn => le_of_lt hn) hb1
    linarith

open scoped Pointwise in
/-- The version of `limsup_comp_eq_sSup_image` for the liminf. -/
theorem liminf_comp_eq_sInf_image (hc : IsCompact (closure (range η)))
    (hK : ∀ x, MapClusterPt x atTop η ↔ x ∈ K) {Φ : E → ℝ} (hΦ : Continuous Φ) :
    liminf (fun n => Φ (η n)) atTop = sInf (Φ '' K) := by
  have hmem : ∀ n, Φ (η n) ∈ Φ '' closure (range η) := fun n =>
    mem_image_of_mem Φ (subset_closure (mem_range_self n))
  obtain ⟨M, hM⟩ := (hc.image hΦ).bddAbove
  obtain ⟨m, hm⟩ := (hc.image hΦ).bddBelow
  have hu : IsBoundedUnder (· ≤ ·) atTop fun n => Φ (η n) :=
    ⟨M, eventually_map.2 (Eventually.of_forall fun n => hM (hmem n))⟩
  have hl : IsBoundedUnder (· ≥ ·) atTop fun n => Φ (η n) :=
    ⟨m, eventually_map.2 (Eventually.of_forall fun n => hm (hmem n))⟩
  have hl' : IsBoundedUnder (· ≤ ·) atTop fun n => -Φ (η n) :=
    ⟨-m, eventually_map.2 (Eventually.of_forall fun n => neg_le_neg (hm (hmem n)))⟩
  have hu' : IsBoundedUnder (· ≥ ·) atTop fun n => -Φ (η n) :=
    ⟨-M, eventually_map.2 (Eventually.of_forall fun n => neg_le_neg (hM (hmem n)))⟩
  have h1 := limsup_comp_eq_sSup_image hc hK hΦ.neg
  have h2 : -liminf (fun n => Φ (η n)) atTop = limsup (fun n => -Φ (η n)) atTop :=
    (OrderIso.neg ℝ).liminf_apply hl hu.isCoboundedUnder_ge hl' hu'.isCoboundedUnder_le
  have h3 : (fun x => -Φ x) '' K = -(Φ '' K) := by
    rw [← image_neg_eq_neg, image_image]
  have h4 : limsup (fun n => -Φ (η n)) atTop = sSup ((fun x => -Φ x) '' K) := h1
  rw [h3, ← h2, Real.sSup_neg] at h4
  exact neg_injective h4

/-- A relatively compact sequence approaches its set of limit points. -/
theorem tendsto_infDist_of_mapClusterPt {E : Type*} [PseudoMetricSpace E] {η : ℕ → E} {K : Set E}
    (hc : IsCompact (closure (range η))) (hK : ∀ x, MapClusterPt x atTop η ↔ x ∈ K) :
    Tendsto (fun n => Metric.infDist (η n) K) atTop (𝓝 0) := by
  have hmem : ∀ n, η n ∈ closure (range η) := fun n => subset_closure (mem_range_self n)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le Metric.infDist_nonneg, fun ε hε => ?_⟩
  by_contra hcon
  have h1 : ∃ᶠ n in atTop, η n ∈ closure (range η) ∩ {x | ε ≤ Metric.infDist x K} :=
    (not_eventually.1 hcon).mono fun n hn => ⟨hmem n, not_lt.1 hn⟩
  obtain ⟨x, hx, hx'⟩ := (hc.inter_right (isClosed_le continuous_const
    (Metric.continuous_infDist_pt K))).exists_mapClusterPt_of_frequently h1
  have h2 : ε ≤ Metric.infDist x K := hx.2
  rw [Metric.infDist_zero_of_mem ((hK x).1 hx')] at h2
  exact absurd h2 (not_le.2 hε)

end Cluster

/-- The largest value at time `1` of an element of Strassen's ball is `1`. With
`ae_limsup_functional_iteratedLog` this gives the law of the iterated logarithm. -/
theorem sSup_eval_one_strassenBall : sSup ((fun x : C(I, ℝ) => x 1) '' strassenBall) = 1 := by
  refine IsGreatest.csSup_eq ⟨⟨polyPath 1, polyPath_mem ?_, ?_⟩, ?_⟩
  · simp [polyL2Norm]
  · have h := setIntegral_Iic_eq_intervalIntegral (fun s => (1 : Polynomial ℝ).eval s) 1
    have e : polyPath 1 1 = ∫ s in Iic (1 : I), (1 : Polynomial ℝ).eval (s : ℝ) := rfl
    simp only [e, h]
    simp
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := abs_sub_le_of_mem_strassenBall hx 1 0
    have h2 : x 0 = 0 := (mem_strassenBall_iff_polyPairing_le.1 hx).1
    rw [h2] at h1
    simpa using (le_abs_self _).trans h1

/-- The least value at time `1` of an element of Strassen's ball is `-1`. -/
theorem sInf_eval_one_strassenBall : sInf ((fun x : C(I, ℝ) => x 1) '' strassenBall) = -1 := by
  refine IsLeast.csInf_eq ⟨⟨polyPath (-1), polyPath_mem ?_, ?_⟩, ?_⟩
  · simp [polyL2Norm]
  · have h := setIntegral_Iic_eq_intervalIntegral (fun s => (-1 : Polynomial ℝ).eval s) 1
    have e : polyPath (-1) 1 = ∫ s in Iic (1 : I), (-1 : Polynomial ℝ).eval (s : ℝ) := rfl
    simp only [e, h]
    simp
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := abs_sub_le_of_mem_strassenBall hx 1 0
    have h2 : x 0 = 0 := (mem_strassenBall_iff_polyPairing_le.1 hx).1
    rw [h2] at h1
    have h3 := (neg_abs_le _).trans' (neg_le_neg h1)
    simpa using h3

/-- The rescaled path at the time `v k / s` is the partial sum of the first `k` increments over the
boundary, if the increments vanish where the clock does not move. -/
theorem lilScaledPath_div {x v : ℕ → ℝ} (hv : Monotone v) (hx : ∀ j, v (j + 1) = v j → x j = 0)
    {n k : ℕ} (hkn : k ≤ n) {s : ℝ} (hs : 0 < s) (h : v k / s ∈ I) :
    lilScaledPath x v n s ⟨v k / s, h⟩ = (∑ j ∈ Finset.range k, x j) / lilBoundary s := by
  rw [lilScaledPath_apply]
  congr 1
  simp only
  rw [div_mul_cancel₀ _ hs.ne', realClockedSum, ← Finset.sum_range_add_sum_Ico _ hkn,
    Finset.sum_eq_zero (s := Finset.Ico k n), add_zero]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h1 := hv (Nat.succ_le_iff.2 (Finset.mem_range.1 hj))
    rcases (hv j.le_succ).eq_or_lt with h2 | h2
    · rw [hx j h2.symm, mul_zero]
    · rw [min_eq_left, max_eq_right zero_le_one, one_mul]
      rw [one_le_div (sub_pos.2 h2)]
      exact sub_le_sub_right h1 _
  · intro j hj
    have h1 := hv (Finset.mem_Ico.1 hj).1
    rw [max_eq_left, zero_mul]
    exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1)
      (sub_nonneg.2 (hv j.le_succ)))

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

private instance : Countable (Polynomial ℚ) :=
  Cardinal.mk_le_aleph0_iff.1 (by simp)

private theorem ae_imp_of_imp {Q : Prop} {R : Ω → Prop} (h : Q → ∀ᵐ ω ∂μ, R ω) :
    ∀ᵐ ω ∂μ, Q → R ω := by
  by_cases hQ : Q
  · filter_upwards [h hQ] with ω hω _ using hω
  · exact ae_of_all _ fun _ h => absurd h hQ

/-- The functional law of the iterated logarithm in the setting where the bounds hold everywhere. -/
theorem IsDominatedMartingaleDifference.ae_functional_iteratedLog [IsProbabilityMeasure μ] {X B q : ℕ → Ω → ℝ}
    (h : IsDominatedMartingaleDifference X B q ℱ μ) :
    ∀ᵐ ω ∂μ, IsLilRegular (X · ω) (q · ω) (B · ω) →
      IsCompact (closure (range fun n =>
        lilScaledPath (X · ω) (cumulativeClock (q · ω)) n (cumulativeClock (q · ω) n))) ∧
      ∀ y, MapClusterPt y atTop
        (fun n => lilScaledPath (X · ω) (cumulativeClock (q · ω)) n (cumulativeClock (q · ω) n)) ↔ y ∈ strassenBall := by
  -- the exceptional sets are countably many
  have hU : ∀ᵐ ω ∂μ, ∀ (p : Polynomial ℚ) (a c ρ : ℚ) (m : ℕ), 0 ≤ a → a ≤ c → 1 < ρ →
      IsLilRegular (X · ω) (q · ω) (B · ω) → ∀ᶠ k : ℕ in atTop, ∀ n,
        |polyWindowSum (p.map (algebraMap ℚ ℝ)) a c ((ρ : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n| ≤
          (√(∫ t in (a : ℝ)..c, (p.map (algebraMap ℚ ℝ)).eval t ^ 2) + 1 / ((m : ℝ) + 1)) *
            lilBoundary ((ρ : ℝ) ^ k) := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun a => ae_all_iff.2 fun c => ae_all_iff.2 fun ρ =>
      ae_all_iff.2 fun m => ae_imp_of_imp fun ha => ae_imp_of_imp fun hac => ae_imp_of_imp fun hρ => ?_
    have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hac' : (a : ℝ) ≤ c := by exact_mod_cast hac
    have hρ' : (1 : ℝ) < ρ := by exact_mod_cast hρ
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    filter_upwards [h.ae_eventually_polyWindowSum_le (p.map (algebraMap ℚ ℝ)) ha' hac' hρ' hm,
      h.ae_eventually_polyWindowSum_le (-p.map (algebraMap ℚ ℝ)) ha' hac' hρ' hm] with ω h1 h2 hreg
    filter_upwards [h1 hreg, h2 hreg] with k h1 h2 n
    have e : polyWindowSum (-p.map (algebraMap ℚ ℝ)) a c ((ρ : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n =
        -polyWindowSum (p.map (algebraMap ℚ ℝ)) a c ((ρ : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n := by
      rw [polyWindowSum, polyWindowSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [polyWindowWeight, Polynomial.eval_neg]
      split_ifs <;> ring
    have h3 := h2 n
    simp only [Polynomial.eval_neg, neg_sq] at h3
    rw [e] at h3
    exact abs_le.2 ⟨by linarith, h1 n⟩
  have hL : ∀ᵐ ω ∂μ, ∀ (p : Polynomial ℚ) (R m : ℕ), 2 ≤ R →
      IsLilRegular (X · ω) (q · ω) (B · ω) → ∃ᶠ k : ℕ in atTop, ∀ᶠ n in atTop,
        (√(∫ t in (1 / R : ℝ)..1, (p.map (algebraMap ℚ ℝ)).eval t ^ 2) - 1 / ((m : ℝ) + 1)) *
            lilBoundary ((R : ℝ) ^ k) ≤
          polyWindowSum (p.map (algebraMap ℚ ℝ)) (1 / R) 1 ((R : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun R => ae_all_iff.2 fun m =>
      ae_imp_of_imp fun hR => ?_
    exact h.ae_frequently_le_polyWindowSum _ hR (by positivity)
  filter_upwards [hU, hL] with ω hU hL hreg
  refine hreg.isCompact_closure_and_mapClusterPt_iff (fun p a c ρ ha hac hρ ε hε => ?_)
    fun p R hR ε hε => ?_
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    filter_upwards [hU p a c ρ m ha hac hρ hreg] with k hk n
    refine (hk n).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine (hL p R m hR hreg).mono fun k hk => hk.mono fun n hn => le_trans ?_ hn
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

variable [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}

/-- **The functional law of the iterated logarithm for martingales.** Let `|X j| ≤ B j` with `B j`
known at time `j`, and let `V n = ∑_{j<n} E[X j ² | ℱ j]`. Let `η n` be the path on `[0, 1]` with
value `S k / √(2 V n log log V n)` at time `V k / V n`, linear in between. Almost surely on the event
where `V n → ∞` and `B n ² log log V (n + 1) / V (n + 1) → 0`, the sequence `η` is relatively compact
in `C([0, 1])`, and its limit points are exactly the elements of Strassen's ball. -/
theorem ae_functional_iteratedLog {B : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      Tendsto (fun n => B n ω ^ 2 *
        Real.log (Real.log (compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω)) /
          compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω) atTop (𝓝 0) →
      IsCompact (closure (range fun n =>
        lilScaledPath (X · ω) (fun k => compensator (fun j ω => X j ω ^ 2) ℱ μ k ω) n
          (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω))) ∧
      ∀ y, MapClusterPt y atTop (fun n =>
        lilScaledPath (X · ω) (fun k => compensator (fun j ω => X j ω ^ 2) ℱ μ k ω) n
          (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω)) ↔ y ∈ strassenBall := by
  -- versions for which the conditions hold everywhere
  set A : ℕ → Set Ω := fun j => {ω | |X j ω| ≤ B j ω} with hA
  have hAm : ∀ j, MeasurableSet[ℱ (j + 1)] (A j) := fun j =>
    measurableSet_le (continuous_abs.measurable.comp (hXm j).measurable)
      ((hBm j).mono (ℱ.mono j.le_succ)).measurable
  set Y : ℕ → Ω → ℝ := fun j => (A j).indicator (X j) with hY
  have hYX : ∀ j, Y j =ᵐ[μ] X j := fun j => by
    filter_upwards [hXB j] with ω hω using indicator_of_mem (show ω ∈ A j from hω) _
  set q : ℕ → Ω → ℝ := fun j ω => max 0 (condSecondMoment X ℱ μ j ω) with hq
  have hvar := ae_all_iff.2 (ae_condSecondMoment (ℱ := ℱ) hX hBm hXB)
  have hsetup : IsDominatedMartingaleDifference Y (fun j ω => |B j ω|) q ℱ μ :=
    { meas := fun j => (hXm j).indicator (hAm j)
      memLp := fun j => (hX j).ae_eq (hYX j).symm
      condExp_eq_zero := fun j => (condExp_congr_ae (hYX j)).trans (hmd j)
      meas_bound := fun j => continuous_abs.comp_stronglyMeasurable (hBm j)
      abs_le_bound := fun j ω => by
        by_cases hω : ω ∈ A j
        · simp only [hY, indicator_of_mem hω]
          exact (show |X j ω| ≤ B j ω from hω).trans (le_abs_self _)
        · simp only [hY, indicator_of_notMem hω, abs_zero, abs_nonneg]
      meas_var := fun j =>
        (measurable_const.max stronglyMeasurable_condExp.measurable).stronglyMeasurable
      var_nonneg := fun j ω => le_max_left _ _
      var_eq := fun j => by
        have h1 : μ[fun ω => Y j ω ^ 2 | ℱ j] =ᵐ[μ] condSecondMoment X ℱ μ j :=
          condExp_congr_ae ((hYX j).fun_comp (· ^ 2))
        filter_upwards [h1, hvar] with ω h2 h3
        rw [h2]
        exact max_eq_right (h3 j).1 }
  filter_upwards [hsetup.ae_functional_iteratedLog, hvar, ae_all_iff.2 hYX,
    ae_all_iff.2 fun j => ae_eq_zero_of_condExp_sq_eq_zero (ℱ.le j) (hX j)] with ω h1 h2 h3 h4 hV hB
  have e1 : ∀ j, q j ω = condSecondMoment X ℱ μ j ω := fun j => max_eq_right (h2 j).1
  have e2 : cumulativeClock (q · ω) = fun k => compensator (fun j ω => X j ω ^ 2) ℱ μ k ω := by
    funext k
    exact Finset.sum_congr rfl fun j _ => e1 j
  have e3 : (Y · ω) = (X · ω) := funext h3
  rw [e2, e3] at h1
  refine h1
    { nonneg := fun j => le_max_left _ _
      le_sq := fun j => by rw [e1, sq_abs]; exact (h2 j).2
      abs_le_bound := fun j => by
        have := hsetup.abs_le_bound j ω
        rwa [h3 j] at this
      eq_zero := fun j hj => h4 j (by rw [← hj, e1]; rfl)
      tendsto := by rw [e2]; exact hV
      small := by
        rw [e2]
        simp only [sq_abs]
        exact hB }

/-- **The functional law of the iterated logarithm for bounded martingale differences.** -/
theorem ae_functional_iteratedLog_of_abs_le (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {b : ℝ} (hXb : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ b) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      IsCompact (closure (range fun n =>
        lilScaledPath (X · ω) (fun k => compensator (fun j ω => X j ω ^ 2) ℱ μ k ω) n
          (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω))) ∧
      ∀ y, MapClusterPt y atTop (fun n =>
        lilScaledPath (X · ω) (fun k => compensator (fun j ω => X j ω ^ 2) ℱ μ k ω) n
          (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω)) ↔ y ∈ strassenBall := by
  have hX : ∀ j, MemLp (X j) 2 μ := fun j =>
    MemLp.of_bound ((hXm j).mono (ℱ.le _)).aestronglyMeasurable b (hXb j)
  filter_upwards [ae_functional_iteratedLog (B := fun _ _ => b) hXm hX hmd
    (fun _ => stronglyMeasurable_const) hXb] with ω h hV
  refine h hV ?_
  have h1 : Tendsto (fun v : ℝ => Real.log (Real.log v) / v) atTop (𝓝 0) := by
    have h2 : Tendsto (fun v : ℝ => Real.log v / v) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
        with v h3 h4
      exact div_nonneg (Real.log_nonneg h3) h4.le
    · filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
        with v h3 h4
      gcongr
      exact Real.log_le_self (by linarith)
  have h3 := (h1.comp (hV.comp (tendsto_add_atTop_nat 1))).const_mul (b ^ 2)
  rw [mul_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply]
  ring

/-- **Limsup of continuous functionals.** Under the conditions of the functional law, the limsup of
`Φ (η n)` is the supremum of `Φ` over Strassen's ball, simultaneously for all continuous `Φ`. For
`Φ x = x 1` this is the law of the iterated logarithm. -/
theorem ae_limsup_functional_iteratedLog {B : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      Tendsto (fun n => B n ω ^ 2 *
        Real.log (Real.log (compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω)) /
          compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω) atTop (𝓝 0) →
      ∀ Φ : C(I, ℝ) → ℝ, Continuous Φ → limsup (fun n => Φ
        (lilScaledPath (X · ω) (fun k => compensator (fun j ω => X j ω ^ 2) ℱ μ k ω) n
          (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω))) atTop = sSup (Φ '' strassenBall) := by
  filter_upwards [ae_functional_iteratedLog hXm hX hmd hBm hXB] with ω h h1 h2 Φ hΦ
  exact limsup_comp_eq_sSup_image (h h1 h2).1 (h h1 h2).2 hΦ

/-- The rescaled paths approach Strassen's ball uniformly. -/
theorem ae_tendsto_infDist_strassenBall {B : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (hBm : ∀ j, StronglyMeasurable[ℱ j] (B j))
    (hXB : ∀ j, ∀ᵐ ω ∂μ, |X j ω| ≤ B j ω) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) atTop atTop →
      Tendsto (fun n => B n ω ^ 2 *
        Real.log (Real.log (compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω)) /
          compensator (fun j ω => X j ω ^ 2) ℱ μ (n + 1) ω) atTop (𝓝 0) →
      Tendsto (fun n => Metric.infDist
        (lilScaledPath (X · ω) (fun k => compensator (fun j ω => X j ω ^ 2) ℱ μ k ω) n
          (compensator (fun j ω => X j ω ^ 2) ℱ μ n ω)) strassenBall) atTop (𝓝 0) := by
  filter_upwards [ae_functional_iteratedLog hXm hX hmd hBm hXB] with ω h h1 h2
  exact tendsto_infDist_of_mapClusterPt (h h1 h2).1 (h h1 h2).2

end MartingaleLimit
