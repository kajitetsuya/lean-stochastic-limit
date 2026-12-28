/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.NormalReal

/-!
# Tails and moments of stable laws

* `HasLevyTriplet.attractedTo_self`: a law with a homogeneous Lévy measure is in its own domain of
  attraction, with the norming constants `n^(1/α)`.
* `HasLevyTriplet.tendsto_rpow_mul_normTailMass`: `x^α P(‖X‖ > x) → ν {‖x‖ > 1}`.
* `HasLevyTriplet.isRegularlyVaryingLaw`: such a law is regularly varying.
* `integrable_norm_rpow_of_tail`: moments of order `p < α` are finite if `x^α P(‖X‖ > x)` is bounded.
* `HasLevyTriplet.integrable_norm_rpow_iff`: a stable law of index `α` has a finite moment of order
  `p > 0` if and only if `p < α`.
-/

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal BoundedContinuousFunction

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Q : Measure E} {b : E} {ν : Measure E} {α : ℝ}

theorem HasLevyTriplet.attractedTo_self (hα : 0 < α) (h : HasLevyTriplet Q b 0 ν)
    (hν : IsHomogeneous α ν) :
    ∃ c, AttractedTo Q Q (fun n => if n = 0 then 1 else ((n : ℝ) ^ (1 / α))⁻¹) c := by
  have hQ := h.isProbabilityMeasure
  choose d hd using fun n : ℕ => h.convPow_eq_affineLaw hα hν (n := n + 1) n.succ_ne_zero
  refine ⟨fun n => -(((n : ℝ) ^ (1 / α))⁻¹ • d (n - 1)), fun t => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have ha : (n : ℝ) ^ (1 / α) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
  have h1 := hd (n - 1)
  rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hn)] at h1
  rw [ite_eq_right hn, h1, affineLaw_affineLaw, inv_mul_cancel₀ ha, add_neg_cancel, affineLaw_one_zero]

theorem HasLevyTriplet.tendstoAwayFromZero_self (hα : α ∈ Ioo (0 : ℝ) 2) (h : HasLevyTriplet Q b 0 ν)
    (hν : IsHomogeneous α ν) (hne : ν ≠ 0) :
    TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0) •
      Q.map ((if n = 0 then 1 else ((n : ℝ) ^ (1 / α))⁻¹) • ·)) atTop ν := by
  have hQ := h.isProbabilityMeasure
  refine (attractedTo_iff_tendstoAwayFromZero hα (fun n => ?_) hne hν h).1 (h.attractedTo_self hα.1 hν)
  split_ifs with hn
  · exact one_pos
  · exact inv_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) _)

/-- **The tail of a stable law**: `x^α P(‖X‖ > x)` converges to the Lévy measure of `{‖x‖ > 1}`. -/
theorem HasLevyTriplet.tendsto_rpow_mul_normTailMass (hα : α ∈ Ioo (0 : ℝ) 2)
    (h : HasLevyTriplet Q b 0 ν) (hν : IsHomogeneous α ν) (hne : ν ≠ 0) :
    Tendsto (fun x : ℝ => x ^ α * normTailMass Q x) atTop (𝓝 (normTailMass ν 1)) := by
  have hQ := h.isProbabilityMeasure
  have hN := hν.normTailMass_one_pos h.levyIntegrable.finiteTails h.singleton_zero hne
  have hr : ∀ n : ℕ, 0 < (if n = 0 then 1 else ((n : ℝ) ^ (1 / α))⁻¹) := fun n => by
    split_ifs with hn
    · exact one_pos
    · exact inv_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) _)
  obtain ⟨-, hpos, hlim⟩ := sequence_facts (V := normTailMass Q) (α := α)
    (fun _ _ hx hxy => normTailMass_anti (finiteTails_of_isFiniteMeasure Q) hx hxy) (normTailMass_nonneg Q)
    (tendsto_normTailMass_atTop Q) hα.1 hN (fun n => inv_pos.2 (hr n))
    fun _ hs => tendsto_mul_normTailMass hr h.levyIntegrable hν (h.tendstoAwayFromZero_self hα hν hne) hs
  obtain ⟨hc1, hc2⟩ := tendsto_ceil_inv_mul (Eventually.mono (eventually_gt_atTop 0) hpos)
    (tendsto_normTailMass_atTop Q)
  have h1 := (hlim.rpow_const (p := α) (Or.inl (Real.rpow_pos_of_pos hN _).ne')).inv₀
    (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN _) _).ne'
  have e1 : ((normTailMass ν 1 ^ (-1 / α)) ^ α)⁻¹ = normTailMass ν 1 := by
    rw [← Real.rpow_mul hN.le, div_mul_cancel₀ _ hα.1.ne', Real.rpow_neg_one, inv_inv]
  rw [e1] at h1
  have h2 := h1.mul hc2
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [hc1.eventually_ne_atTop 0, eventually_gt_atTop 0] with x hx hx0
  have hn0 : (0 : ℝ) < (⌈(normTailMass Q x)⁻¹⌉₊ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hx)
  rw [ite_eq_right hx, inv_inv, Real.div_rpow (Real.rpow_nonneg hn0.le _) hx0.le, ← Real.rpow_mul hn0.le,
    one_div_mul_cancel hα.1.ne', Real.rpow_one]
  generalize (⌈(normTailMass Q x)⁻¹⌉₊ : ℝ) = N at hn0
  field_simp

/-- A stable law of index `α < 2` is regularly varying. -/
theorem HasLevyTriplet.isRegularlyVaryingLaw (hα : α ∈ Ioo (0 : ℝ) 2) (h : HasLevyTriplet Q b 0 ν)
    (hν : IsHomogeneous α ν) (hne : ν ≠ 0) :
    IsRegularlyVaryingLaw Q ((normTailMass ν 1)⁻¹.toNNReal • ν) := by
  have hQ := h.isProbabilityMeasure
  obtain ⟨c, hc⟩ := h.attractedTo_self hα.1 hν
  refine (inDomainOfAttraction_iff hα hne hν h).1 ⟨_, c, fun n => ?_, hc⟩
  split_ifs with hn
  · exact one_pos
  · exact inv_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)) _)

/-! ### Moments -/

variable [IsProbabilityMeasure Q]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
/-- If `x^α P(‖X‖ > x)` is bounded for large `x`, moments of order `p < α` are finite. -/
theorem integrable_norm_rpow_of_tail {p K x₀ : ℝ} (hp : 0 < p) (hpα : p < α) (hx₀ : 1 ≤ x₀)
    (h : ∀ x, x₀ ≤ x → x ^ α * normTailMass Q x ≤ K) : Integrable (fun x : E => ‖x‖ ^ p) Q := by
  have hx0 : 0 < x₀ := by linarith
  have hK : 0 ≤ K := (mul_nonneg (by positivity) (normTailMass_nonneg _ _)).trans (h x₀ le_rfl)
  have hcont : Continuous fun x : E => ‖x‖ ^ p :=
    continuous_norm.rpow_const fun _ => Or.inr hp.le
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  -- compare with a geometric series over the shells
  let f : ℕ → E → ℝ≥0∞ := fun k => indicator {x : E | x₀ * 2 ^ k < ‖x‖} fun _ =>
    ENNReal.ofReal ((x₀ * 2 ^ (k + 1)) ^ p)
  have hpt : ∀ x : E, ‖‖x‖ ^ p‖ₑ ≤ ENNReal.ofReal (x₀ ^ p) + ∑' k, f k x := by
    intro x
    rw [Real.eNorm_of_nonneg (by positivity)]
    by_cases hx : ‖x‖ ≤ x₀
    · exact (ENNReal.ofReal_le_ofReal (by gcongr)).trans le_self_add
    · have hx : x₀ < ‖x‖ := not_le.1 hx
      classical
      have hex : ∃ k : ℕ, ‖x‖ ≤ x₀ * 2 ^ k := by
        obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖x‖ / x₀) one_lt_two
        exact ⟨k, by rw [div_lt_iff₀ hx0] at hk; linarith⟩
      obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
        have := Nat.find_spec hex
        rw [h0, pow_zero, mul_one] at this
        linarith
      have h1 : ‖x‖ ≤ x₀ * 2 ^ (k + 1) := hk ▸ Nat.find_spec hex
      have h2 : x₀ * 2 ^ k < ‖x‖ := not_le.1 (Nat.find_min hex (by omega))
      refine le_trans ?_ ((le_tsum (fun k => f k x) k).trans le_add_self)
      simp only [f]
      rw [indicator_of_mem (by exact h2)]
      exact ENNReal.ofReal_le_ofReal (by gcongr)
  have hq : (2 : ℝ) ^ (p - α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq0 : (0 : ℝ) < 2 ^ (p - α) := by positivity
  have hterm : ∀ k : ℕ, ∫⁻ x, f k x ∂Q ≤
      ENNReal.ofReal (x₀ ^ (p - α) * 2 ^ p * K * (2 ^ (p - α)) ^ k) := by
    intro k
    have hy : x₀ ≤ x₀ * 2 ^ k := le_mul_of_one_le_right hx0.le (one_le_pow₀ one_le_two)
    have h1 := h _ hy
    have hy0 : 0 < x₀ * 2 ^ k := by positivity
    simp only [f]
    rw [lintegral_indicator_const (measurableSet_norm_gt _),
      ← ENNReal.ofReal_toReal (measure_ne_top Q {x : E | x₀ * 2 ^ k < ‖x‖}),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    change _ * normTailMass Q (x₀ * 2 ^ k) ≤ _
    have e1 : (x₀ * 2 ^ (k + 1)) ^ p = 2 ^ p * (x₀ * 2 ^ k) ^ (p - α) * (x₀ * 2 ^ k) ^ α := by
      rw [mul_assoc, ← Real.rpow_add hy0, sub_add_cancel, ← Real.mul_rpow two_pos.le hy0.le]
      congr 1; ring
    have e2 : (x₀ * 2 ^ k) ^ (p - α) = x₀ ^ (p - α) * (2 ^ (p - α)) ^ k := by
      rw [Real.mul_rpow hx0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, mul_comm (k : ℝ)]
    calc _ = 2 ^ p * (x₀ * 2 ^ k) ^ (p - α) * ((x₀ * 2 ^ k) ^ α * normTailMass Q (x₀ * 2 ^ k)) := by
          rw [e1]; ring
      _ ≤ 2 ^ p * (x₀ * 2 ^ k) ^ (p - α) * K := by gcongr
      _ = _ := by rw [e2]; ring
  have hmeas : ∀ k, Measurable (f k) := fun k => measurable_const.indicator (measurableSet_norm_gt _)
  have hsum : Summable fun k : ℕ => x₀ ^ (p - α) * 2 ^ p * K * (2 ^ (p - α)) ^ k :=
    (summable_geometric_of_lt_one hq0.le hq).mul_left _
  calc ∫⁻ x, ‖‖x‖ ^ p‖ₑ ∂Q ≤ ∫⁻ x, (ENNReal.ofReal (x₀ ^ p) + ∑' k, f k x) ∂Q := lintegral_mono hpt
    _ = ENNReal.ofReal (x₀ ^ p) + ∑' k, ∫⁻ x, f k x ∂Q := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_tsum fun k => (hmeas k).aemeasurable]
    _ ≤ ENNReal.ofReal (x₀ ^ p) +
          ∑' k : ℕ, ENNReal.ofReal (x₀ ^ (p - α) * 2 ^ p * K * (2 ^ (p - α)) ^ k) := by
        gcongr with k; exact hterm k
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum]
        exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- **Moments of stable laws**: the moment of order `p > 0` is finite if and only if `p < α`. -/
theorem HasLevyTriplet.integrable_norm_rpow_iff (hα : α ∈ Ioo (0 : ℝ) 2)
    (h : HasLevyTriplet Q b 0 ν) (hν : IsHomogeneous α ν) (hne : ν ≠ 0) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x : E => ‖x‖ ^ p) Q ↔ p < α := by
  have hN := hν.normTailMass_one_pos h.levyIntegrable.finiteTails h.singleton_zero hne
  have hlim := h.tendsto_rpow_mul_normTailMass hα hν hne
  constructor
  · intro hi
    by_contra hpα
    have hpα : α ≤ p := not_lt.1 hpα
    -- the tail integral dominates `y^p P(‖X‖ > y)`
    have h1 : Tendsto (fun n : ℕ => ∫ x in {x : E | (n : ℝ) < ‖x‖}, ‖x‖ ^ p ∂Q) atTop (𝓝 0) := by
      have h2 := tendsto_setIntegral_of_antitone (μ := Q) (f := fun x : E => ‖x‖ ^ p)
        (s := fun n : ℕ => {x : E | (n : ℝ) < ‖x‖}) (fun n => measurableSet_norm_gt _)
        (fun n m hnm x (hx : (m : ℝ) < ‖x‖) => lt_of_le_of_lt (Nat.cast_le.2 hnm) hx)
        ⟨0, hi.integrableOn⟩
      have h3 : ⋂ n : ℕ, {x : E | (n : ℝ) < ‖x‖} = ∅ := by
        refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        exact lt_asymm hn (mem_iInter.1 hx n)
      rwa [h3, setIntegral_empty] at h2
    have h2 := hlim.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine absurd (le_of_tendsto_of_tendsto h2 h1 ?_) (not_le.2 hN)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Function.comp_apply]
    calc (n : ℝ) ^ α * normTailMass Q n ≤ (n : ℝ) ^ p * normTailMass Q n := by
          gcongr
          exact normTailMass_nonneg _ _
      _ = ∫ _ in {x : E | (n : ℝ) < ‖x‖}, (n : ℝ) ^ p ∂Q := by
          rw [setIntegral_const, normTailMass, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
          (measurableSet_norm_gt _) fun x (hx : (n : ℝ) < ‖x‖) => by gcongr
  · intro hpα
    obtain ⟨x₀, hx₀, hb⟩ := ((eventually_ge_atTop (1 : ℝ)).and
      (eventually_forall_ge_atTop.2 (hlim.eventually (ge_mem_nhds (lt_add_one _))))).exists
    exact integrable_norm_rpow_of_tail hp hpα hx₀ hb

end InfinitelyDivisible
