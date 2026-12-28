/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.IteratedLogLower
import MartingaleLimit.LILPath

/-!
# Window sums of a martingale at geometric scales

Let `X` be martingale differences with conditional variances `q j` and clock `V n = ∑_{j<n} q j`.
For a polynomial `p` and an interval `(a, c]`, consider the weighted sums `∑ p (V (j + 1) / s) X j`
over the indices with `V (j + 1) / s ∈ (a, c]`, at the scales `s = ρ ^ k`. On the event where the
sample path is regular (`IsLilRegular`), these sums are eventually at most
`((∫_a^c p²)^{1/2} + ε) √(2 s log log s)`, uniformly in the number of terms, and on the windows
`(1 / R, 1]` at the scales `R ^ k` they come close to this bound infinitely often.

The upper bound is Freedman's inequality and the Borel–Cantelli lemma. For the lower bound, let `M θ`
be the exponential process of `θ S`. The test function `M 1 - M (1 + η) / 4 - M (1 - η) / 4` has
conditional expectation at least `1/2` at the end of an epoch. It is negative unless the sum is in a
window around its target, and there it is at most `log s` to a power below one. This bounds the
conditional probability of the window from below by a nonsummable sequence. No stopping times are
needed, since the epochs are predictable sets of indices.

## Main statements

* `ae_eventually_polyWindowSum_le`: the upper bound.
* `ae_frequently_le_polyWindowSum`: the lower bound.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Polynomial
open scoped ENNReal NNReal

namespace MartingaleLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}

/-- Martingale differences with a predictable bound and a version of their conditional variances,
with the pointwise conditions holding everywhere. -/
structure IsDominatedMartingaleDifference (X B q : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) : Prop where
  meas : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)
  memLp : ∀ j, MemLp (X j) 2 μ
  condExp_eq_zero : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0
  meas_bound : ∀ j, StronglyMeasurable[ℱ j] (B j)
  abs_le_bound : ∀ j ω, |X j ω| ≤ B j ω
  meas_var : ∀ j, StronglyMeasurable[ℱ j] (q j)
  var_nonneg : ∀ j ω, 0 ≤ q j ω
  var_eq : ∀ j, q j =ᵐ[μ] μ[fun ω => X j ω ^ 2 | ℱ j]

namespace IsDominatedMartingaleDifference

variable {X B q : ℕ → Ω → ℝ} (h : IsDominatedMartingaleDifference X B q ℱ μ)
include h

theorem stronglyMeasurable_cumulativeClock {n i : ℕ} (hn : n ≤ i + 1) :
    StronglyMeasurable[ℱ i] fun ω => cumulativeClock (q · ω) n :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj =>
    (h.meas_var j).mono (ℱ.mono (by have := Finset.mem_range.1 hj; omega))

theorem measurable_polyWindowWeight (p : ℝ[X]) (a c s : ℝ) (j : ℕ) :
    Measurable[ℱ j] fun ω => polyWindowWeight p a c (cumulativeClock (q · ω) (j + 1) / s) := by
  have h1 : Measurable[ℱ j] fun ω => cumulativeClock (q · ω) (j + 1) / s :=
    (h.stronglyMeasurable_cumulativeClock le_rfl).measurable.div_const _
  refine Measurable.ite ((measurableSet_lt measurable_const h1).inter
    (measurableSet_le h1 measurable_const)) (p.continuous.measurable.comp h1) measurable_const

/-- The conditional variance of a transformed increment. -/
theorem condExp_mul {c : Ω → ℝ} {j : ℕ} [IsFiniteMeasure μ] (hc : Measurable[ℱ j] c) {M : ℝ}
    (hM : ∀ ω, |c ω| ≤ M) :
    MemLp (fun ω => c ω * X j ω) 2 μ ∧ μ[fun ω => c ω * X j ω | ℱ j] =ᵐ[μ] 0 ∧
      μ[fun ω => (c ω * X j ω) ^ 2 | ℱ j] =ᵐ[μ] fun ω => c ω ^ 2 * q j ω := by
  have hcs : StronglyMeasurable[ℱ j] c := hc.stronglyMeasurable
  have hcm : AEStronglyMeasurable c μ := (hcs.mono (ℱ.le j)).aestronglyMeasurable
  have hL : MemLp (fun ω => c ω * X j ω) 2 μ :=
    (h.memLp j).of_le_mul (c := M) (hcm.mul (h.memLp j).aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ω) (norm_nonneg _))
  refine ⟨hL, ?_, ?_⟩
  · filter_upwards [condExp_mul_of_stronglyMeasurable_left hcs (hL.integrable one_le_two)
      ((h.memLp j).integrable one_le_two), h.condExp_eq_zero j] with ω h1 h2
    change (μ[c * X j | ℱ j]) ω = _
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  · have e : (fun ω => (c ω * X j ω) ^ 2) = (fun ω => c ω ^ 2) * fun ω => X j ω ^ 2 := by
      funext ω; simp [mul_pow]
    have hi : Integrable ((fun ω => c ω ^ 2) * fun ω => X j ω ^ 2) μ := e ▸ hL.integrable_sq
    rw [e]
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hcs.pow 2) hi (h.memLp j).integrable_sq,
      h.var_eq j] with ω h1 h2
    change (μ[c ^ 2 * fun ω => X j ω ^ 2 | ℱ j]) ω = _
    rw [h1, Pi.mul_apply, h2, Pi.pow_apply]

/-! ### Upper bound -/

/-- **Upper bound for window sums.** -/
theorem ae_eventually_polyWindowSum_le [IsProbabilityMeasure μ] (p : ℝ[X]) {a c ρ ε : ℝ} (ha : 0 ≤ a)
    (hac : a ≤ c) (hρ : 1 < ρ) (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, IsLilRegular (X · ω) (q · ω) (B · ω) → ∀ᶠ k : ℕ in atTop, ∀ n,
      polyWindowSum p a c (ρ ^ k) (cumulativeClock (q · ω)) (X · ω) n ≤
        (√(∫ t in a..c, p.eval t ^ 2) + ε) * lilBoundary (ρ ^ k) := by
  set A := ∫ t in a..c, p.eval t ^ 2 with hA
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hac fun _ _ => sq_nonneg _
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := c)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  set M := max M₀ 1 with hMd
  have hM1 : 1 ≤ M := le_max_right _ _
  have hw : ∀ u, |polyWindowWeight p a c u| ≤ M := fun u => by
    unfold polyWindowWeight
    split_ifs with h1
    · exact (hM₀ u ⟨ha.trans h1.1.le, h1.2⟩).trans (le_max_left _ _)
    · simpa using zero_le_one.trans hM1
  set K := √A + ε with hK
  have hK0 : 0 < K := by positivity
  have hKsq : A + ε ^ 2 ≤ K ^ 2 := by
    rw [hK, add_sq, Real.sq_sqrt hA0]
    have : 0 ≤ 2 * √A * ε := by positivity
    linarith
  set γ := ε ^ 2 / (4 * M * K) with hγ
  have hγ0 : 0 < γ := by positivity
  set β := (A + ε ^ 2) / (A + ε ^ 2 / 2) with hβ
  have hβ1 : 1 < β := by
    rw [hβ, one_lt_div (by positivity)]
    have : 0 < ε ^ 2 := by positivity
    linarith
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hρ
  have hll : Tendsto (fun k : ℕ => Real.log (Real.log (ρ ^ k))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hpow)
  set g : ℕ → ℝ := fun k => γ * √(ρ ^ k / Real.log (Real.log (ρ ^ k))) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by positivity
  -- the truncated weights
  set w : ℕ → ℕ → Ω → ℝ := fun k j => {ω | B j ω ≤ g k}.indicator
    fun ω => polyWindowWeight p a c (cumulativeClock (q · ω) (j + 1) / ρ ^ k) with hwd
  have hwm : ∀ k j, Measurable[ℱ j] (w k j) := fun k j =>
    (h.measurable_polyWindowWeight p a c _ j).indicator
      (measurableSet_le (h.meas_bound j).measurable measurable_const)
  have hwM : ∀ k j ω, |w k j ω| ≤ M := fun k j ω => by
    have := norm_indicator_le_norm_self (s := {ω | B j ω ≤ g k})
      (fun ω => polyWindowWeight p a c (cumulativeClock (q · ω) (j + 1) / ρ ^ k)) ω
    exact this.trans (hw _)
  set Y : ℕ → ℕ → Ω → ℝ := fun k j ω => w k j ω * X j ω with hY
  have hYm : ∀ k j, StronglyMeasurable[ℱ (j + 1)] (Y k j) := fun k j =>
    ((hwm k j).stronglyMeasurable.mono (ℱ.mono j.le_succ)).mul (h.meas j)
  have hYb : ∀ k j ω, Y k j ω ≤ M * g k := fun k j ω => by
    refine (le_abs_self _).trans ?_
    by_cases h1 : B j ω ≤ g k
    · rw [abs_mul]
      exact mul_le_mul (hwM k j ω) ((h.abs_le_bound j ω).trans h1) (abs_nonneg _) (by linarith)
    · have : w k j ω = 0 := indicator_of_notMem h1 _
      rw [hY]
      simp only [this, zero_mul, abs_zero]
      exact mul_nonneg (by linarith) (hg0 k)
  set y : ℕ → ℝ := fun k => K * lilBoundary (ρ ^ k) with hy
  set E : ℕ → Set Ω := fun k => {ω | ∃ n, y k ≤ ∑ j ∈ Finset.range n, Y k j ω ∧
    compensator (fun j ω => Y k j ω ^ 2) ℱ μ n ω ≤ (A + ε ^ 2 / 4) * ρ ^ k} with hE
  have hP : ∀ᶠ k : ℕ in atTop, μ.real (E k) ≤ Real.log ρ ^ (-β) * (k : ℝ) ^ (-β) := by
    filter_upwards [hpow.eventually_gt_atTop 0, hll.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with k hs hl hk
    set s := ρ ^ k with hsd
    set l := Real.log (Real.log s) with hld
    have h1 := measureReal_exists_ge_le_freedman (μ := μ) (hYm k)
      (fun j => (h.condExp_mul (hwm k j) (hwM k j)).1)
      (fun j => (h.condExp_mul (hwm k j) (hwM k j)).2.1) (mul_nonneg (by linarith) (hg0 k))
      (hYb k) (x := y k) (v := (A + ε ^ 2 / 4) * s)
      (mul_nonneg hK0.le (Real.sqrt_nonneg _)) (by positivity)
    refine h1.trans ?_
    have hlogk : Real.log s = k * Real.log ρ := by rw [hsd, Real.log_pow]
    have hlρ : 0 < Real.log ρ := Real.log_pos hρ
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have e1 : Real.log ρ ^ (-β) * (k : ℝ) ^ (-β) = Real.exp (-(β * l)) := by
      rw [← Real.mul_rpow hlρ.le hk0.le, mul_comm, ← hlogk, Real.rpow_def_of_pos (by
        rw [hlogk]; positivity)]
      congr 1; rw [hld]; ring
    rw [e1]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hφ : lilBoundary s = √2 * (√s * √l) := by
      rw [lilBoundary, mul_assoc, Real.sqrt_mul zero_le_two, Real.sqrt_mul hs.le]
    have hs2 := Real.mul_self_sqrt hs.le
    have hl2 := Real.mul_self_sqrt hl.le
    have hsl : 0 < √l := Real.sqrt_pos.2 hl
    have e2 : y k ^ 2 = 2 * K ^ 2 * s * l := by
      rw [hy]
      simp only
      rw [mul_pow, lilBoundary, Real.sq_sqrt (by positivity)]
      ring
    have e3 : M * g k * y k / 3 = √2 / 12 * (ε ^ 2 * s) := by
      change M * (γ * √(s / l)) * (K * lilBoundary s) / 3 = _
      rw [hφ, Real.sqrt_div hs.le, hγ]
      calc _ = √2 / 12 * (ε ^ 2 * (√s * √s)) := by field_simp; ring
        _ = _ := by rw [hs2]
    have h2 : √2 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    rw [e2, e3, le_div_iff₀ (by positivity), hβ, div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    have h3 : (A + ε ^ 2 / 4) * s + √2 / 12 * (ε ^ 2 * s) ≤ (A + ε ^ 2 / 2) * s := by
      have : √2 / 12 * (ε ^ 2 * s) ≤ 3 / 12 * (ε ^ 2 * s) := by gcongr
      linarith
    calc (A + ε ^ 2) * l * (2 * ((A + ε ^ 2 / 4) * s + √2 / 12 * (ε ^ 2 * s))) ≤
          K ^ 2 * l * (2 * ((A + ε ^ 2 / 2) * s)) := by gcongr
      _ = _ := by ring
  have hsum : ∑' k, μ (E k) ≠ ∞ := by
    have h1 : Summable fun k : ℕ => Real.log ρ ^ (-β) * (k : ℝ) ^ (-β) :=
      (Real.summable_nat_rpow.2 (by linarith)).mul_left _
    have h2 : Summable fun k => μ.real (E k) :=
      Summable.of_norm_bounded_eventually_nat h1 (hP.mono fun k hk => by
        rwa [Real.norm_of_nonneg measureReal_nonneg])
    have h3 := h2.tsum_ofReal_ne_top
    simpa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] using h3
  have hcomp : ∀ k, ∀ᵐ ω ∂μ, ∀ n, compensator (fun j ω => Y k j ω ^ 2) ℱ μ n ω =
      ∑ j ∈ Finset.range n, w k j ω ^ 2 * q j ω := fun k => by
    filter_upwards [ae_all_iff.2 fun j => (h.condExp_mul (hwm k j) (hwM k j)).2.2] with ω h1 n
    exact Finset.sum_congr rfl fun j _ => h1 j
  filter_upwards [ae_eventually_notMem hsum, ae_all_iff.2 hcomp] with ω h1 h2 hreg
  have h3 := hpow.eventually (hreg.eventually_abs_sum_sq_sub_le p ha hac
    (show 0 < ε ^ 2 / 4 by positivity))
  have h4 := hpow.eventually (hreg.eventually_sq_le (C := max c 1) (le_max_right _ _)
    (show 0 < γ ^ 2 by positivity))
  filter_upwards [h1, h3, h4, hpow.eventually_gt_atTop 0, hll.eventually_gt_atTop 0]
    with k h1 h3 h4 hs hl n
  -- the truncation is not active
  have h5 : ∀ j, w k j ω = polyWindowWeight p a c (cumulativeClock (q · ω) (j + 1) / ρ ^ k) := fun j => by
    by_cases h6 : a < cumulativeClock (q · ω) (j + 1) / ρ ^ k ∧ cumulativeClock (q · ω) (j + 1) / ρ ^ k ≤ c
    · refine indicator_of_mem ?_ _
      have h7 : cumulativeClock (q · ω) j ≤ max c 1 * ρ ^ k :=
        (monotone_cumulativeClock hreg.nonneg j.le_succ).trans (((div_le_iff₀ hs).1 h6.2).trans (by
          gcongr; exact le_max_left _ _))
      have h8 := h4 j h7
      change B j ω ≤ g k
      refine le_of_sq_le_sq (h8.trans (le_of_eq ?_)) (hg0 k)
      rw [hg]
      simp only
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    · have h7 : polyWindowWeight p a c (cumulativeClock (q · ω) (j + 1) / ρ ^ k) = 0 := ite_eq_right h6
      rw [h7]
      by_cases h8 : ω ∈ {ω | B j ω ≤ g k}
      · rw [hwd]; simp only; rw [indicator_of_mem h8]; exact h7
      · exact indicator_of_notMem h8 _
  have h6 : compensator (fun j ω => Y k j ω ^ 2) ℱ μ n ω ≤ (A + ε ^ 2 / 4) * ρ ^ k := by
    rw [h2]
    obtain ⟨n', h7, h8⟩ := ((hreg.tendsto.eventually_ge_atTop (c * ρ ^ k)).and
      (eventually_ge_atTop n)).exists
    have h9 := (abs_le.1 (h3 n' h7)).1
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h8) fun j _ _ =>
      mul_nonneg (sq_nonneg _) (h.var_nonneg j ω)).trans ?_
    simp only [h5]
    linarith
  have h7 : polyWindowSum p a c (ρ ^ k) (cumulativeClock (q · ω)) (X · ω) n = ∑ j ∈ Finset.range n, Y k j ω :=
    Finset.sum_congr rfl fun j _ => by simp only [hY, h5]
  rw [h7]
  by_contra hcon
  exact h1 ⟨n, (not_le.1 hcon).le, h6⟩

/-! ### Exponential moments of small increments -/

/-- Exponential moments of a small transformed increment, from below and from above. -/
theorem condExp_exp_bounds [IsProbabilityMeasure μ] {d : Ω → ℝ} {j : ℕ} (hd : Measurable[ℱ j] d)
    {D γ : ℝ} (hD : ∀ ω, |d ω| ≤ D) (hγ : γ ≤ 1 / 4) (hdX : ∀ ω, |d ω * X j ω| ≤ γ) :
    (∀ᵐ ω ∂μ, 1 ≤ (μ[fun ω =>
      Real.exp (d ω * X j ω - (1 - 2 * γ) * (d ω ^ 2 * q j ω) / 2) | ℱ j]) ω) ∧
    ∀ᵐ ω ∂μ, (μ[fun ω =>
      Real.exp (d ω * X j ω - (1 + γ) * (d ω ^ 2 * q j ω) / 2) | ℱ j]) ω ≤ 1 := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hγ0 : 0 ≤ γ := (abs_nonneg _).trans (hdX hΩ.some)
  obtain ⟨hW, hW0, hWv⟩ := h.condExp_mul hd hD
  set W : Ω → ℝ := fun ω => d ω * X j ω with hWd
  set v : Ω → ℝ := fun ω => d ω ^ 2 * q j ω with hvd
  have hvm : Measurable[ℱ j] v := (hd.pow_const 2).mul (h.meas_var j).measurable
  have hv0 : ∀ ω, 0 ≤ v ω := fun ω => mul_nonneg (sq_nonneg _) (h.var_nonneg j ω)
  have hvγ : ∀ᵐ ω ∂μ, v ω ≤ γ ^ 2 := by
    have h1 := condExp_mono (m := ℱ j) hW.integrable_sq (integrable_const (γ ^ 2))
      (ae_of_all μ fun ω => sq_le_sq' (abs_le.1 (hdX ω)).1 (abs_le.1 (hdX ω)).2)
    rw [condExp_const (ℱ.le j)] at h1
    filter_upwards [h1, hWv] with ω h2 h3
    rwa [h3] at h2
  have hWm : Measurable W := (hd.mono (ℱ.le j) le_rfl).mul ((h.meas j).mono (ℱ.le _)).measurable
  -- the compensating factor
  have hy : ∀ α : ℝ, 0 ≤ α → Measurable[ℱ j] (fun ω => Real.exp (-(α * v ω / 2))) ∧
      ∀ ω, 0 ≤ Real.exp (-(α * v ω / 2)) ∧ Real.exp (-(α * v ω / 2)) ≤ 1 := fun α hα =>
    ⟨((hvm.const_mul _).div_const 2).neg.exp, fun ω => ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (neg_nonpos.2 (by have := hv0 ω; positivity))⟩⟩
  have hexp : ∀ α ω, Real.exp (W ω - α * v ω / 2) =
      Real.exp (-(α * v ω / 2)) * Real.exp (W ω) := fun α ω => by
    rw [← Real.exp_add]; congr 1; ring
  have hint : ∀ α : ℝ, 0 ≤ α → Integrable (fun ω => Real.exp (W ω - α * v ω / 2)) μ := fun α hα => by
    refine Integrable.of_bound (hWm.sub (((hvm.mono (ℱ.le j) le_rfl).const_mul _).div_const
      2)).exp.aestronglyMeasurable (Real.exp γ) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have h1 := (abs_le.1 (hdX ω)).2
    have h2 : 0 ≤ α * v ω / 2 := by have := hv0 ω; positivity
    change W ω - _ ≤ _
    have h3 : W ω ≤ γ := h1
    linarith
  have hWi := hW.integrable one_le_two
  have hbdd : ∀ {f : Ω → ℝ} {C : ℝ}, Measurable[ℱ j] f → (∀ ω, |f ω| ≤ C) →
      Integrable f μ ∧ Integrable (f * W) μ ∧ Integrable (f * fun ω => W ω ^ 2) μ := by
    intro f C hf hC
    have hfm := (hf.mono (ℱ.le j) le_rfl).aestronglyMeasurable (μ := μ)
    exact ⟨Integrable.of_bound hfm C (ae_of_all _ hC),
      hWi.bdd_mul hfm (ae_of_all _ hC), hW.integrable_sq.bdd_mul hfm (ae_of_all _ hC)⟩
  constructor
  · obtain ⟨hym, hyb⟩ := hy (1 - 2 * γ) (by linarith)
    set y : Ω → ℝ := fun ω => Real.exp (-((1 - 2 * γ) * v ω / 2)) with hyd
    have c0 := hbdd (hym.sub_const 1) (C := 1) fun ω => abs_le.2
      ⟨by linarith [(hyb ω).1], by linarith [(hyb ω).2]⟩
    have c1 := hbdd hym (C := 1) fun ω => abs_le.2 ⟨by linarith [(hyb ω).1], (hyb ω).2⟩
    have c2 := hbdd (hym.mul_const ((1 - γ) / 2)) (C := 1) fun ω => abs_le.2
      ⟨by nlinarith [(hyb ω).1, (hyb ω).2], by nlinarith [(hyb ω).1, (hyb ω).2]⟩
    have key := condExp_nonneg_of_quadratic (ℱ.le j) hW hW0
      ((hint (1 - 2 * γ) (by linarith)).sub (integrable_const 1))
      (hym.sub_const 1).stronglyMeasurable hym.stronglyMeasurable
      (hym.mul_const ((1 - γ) / 2)).stronglyMeasurable c0.1 c1.2.1 c2.2.2 (ae_of_all _ fun ω => by
        have h1 := mul_le_mul_of_nonneg_left (one_add_add_le_exp_of_abs_le hγ (hdX ω)) (hyb ω).1
        simp only [Pi.sub_apply]
        rw [hexp]
        change y ω * _ ≤ y ω * Real.exp (W ω) at h1
        change _ ≤ y ω * Real.exp (W ω) - 1
        have e : W ω = d ω * X j ω := rfl
        rw [← e] at h1
        linarith) (by
        filter_upwards [hWv, hvγ] with ω h1 h2
        rw [h1]
        have h3 := one_le_exp_neg_mul hγ0 hγ (hv0 ω) h2
        change 1 ≤ y ω * _ at h3
        change 0 ≤ y ω - 1 + y ω * ((1 - γ) / 2) * v ω
        linarith)
    have h2 := condExp_sub (hint (1 - 2 * γ) (by linarith)) (integrable_const (μ := μ) (1 : ℝ)) (ℱ j)
    rw [condExp_const (ℱ.le j)] at h2
    filter_upwards [key, h2] with ω h3 h4
    rw [h4] at h3
    exact sub_nonneg.1 h3
  · obtain ⟨hym, hyb⟩ := hy (1 + γ) (by linarith)
    set y : Ω → ℝ := fun ω => Real.exp (-((1 + γ) * v ω / 2)) with hyd
    have c0 := hbdd (hym.const_sub 1) (C := 1) fun ω => abs_le.2
      ⟨by linarith [(hyb ω).2], by linarith [(hyb ω).1]⟩
    have c1 := hbdd hym.neg (C := 1) fun ω => abs_le.2
      ⟨by have := (hyb ω).2; simp only [Pi.neg_apply]; linarith, by have := (hyb ω).1; simp only [Pi.neg_apply]; linarith⟩
    have c2 := hbdd (hym.mul_const (-((1 + γ) / 2))) (C := 1) fun ω => abs_le.2
      ⟨by nlinarith [(hyb ω).1, (hyb ω).2], by nlinarith [(hyb ω).1, (hyb ω).2]⟩
    have key := condExp_nonneg_of_quadratic (ℱ.le j) hW hW0
      ((integrable_const 1).sub (hint (1 + γ) (by linarith)))
      (hym.const_sub 1).stronglyMeasurable hym.neg.stronglyMeasurable
      (hym.mul_const (-((1 + γ) / 2))).stronglyMeasurable c0.1 c1.2.1 c2.2.2
      (ae_of_all _ fun ω => by
        have h0 : Real.exp (W ω) ≤ 1 + W ω + (1 + γ) * W ω ^ 2 / 2 := by
          have h1 := Real.exp_bound ((hdX ω).trans (hγ.trans (by norm_num))) (n := 3) (by norm_num)
          norm_num [Finset.sum_range_succ, Nat.factorial] at h1
          have h2 : |W ω| ^ 3 ≤ γ * W ω ^ 2 := by
            rw [pow_succ', sq_abs]; gcongr; exact hdX ω
          have h3 := (abs_le.1 h1).2
          have h4 := sq_nonneg (W ω)
          rw [← abs_mul] at h3
          change Real.exp (W ω) - _ ≤ |W ω| ^ 3 * _ at h3
          change Real.exp (W ω) - (1 + W ω + W ω ^ 2 / 2) ≤ _ at h3
          nlinarith [mul_nonneg hγ0 h4]
        have h1 := mul_le_mul_of_nonneg_left h0 (hyb ω).1
        simp only [Pi.sub_apply, Pi.neg_apply]
        rw [hexp]
        change _ ≤ 1 - y ω * Real.exp (W ω)
        change y ω * Real.exp (W ω) ≤ y ω * _ at h1
        linarith) (by
        filter_upwards [hWv] with ω h1
        rw [h1]
        have h3 : y ω * (1 + (1 + γ) * v ω / 2) ≤ 1 := by
          have h4 := Real.add_one_le_exp ((1 + γ) * v ω / 2)
          calc _ ≤ y ω * Real.exp ((1 + γ) * v ω / 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (hyb ω).1; linarith
            _ = 1 := by rw [hyd]; simp only; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linarith)
    have h2 := condExp_sub (integrable_const (μ := μ) (1 : ℝ)) (hint (1 + γ) (by linarith)) (ℱ j)
    rw [condExp_const (ℱ.le j)] at h2
    filter_upwards [key, h2] with ω h3 h4
    rw [h4] at h3
    exact sub_nonneg.1 h3

end IsDominatedMartingaleDifference

/-! ### Products of factors with conditional mean at least or at most one -/

section Products

variable [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} {C : ℕ → ℝ} {A : Set Ω} {G : ℕ → Set Ω}

private theorem prod_facts (hZm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n)) (hZ0 : ∀ n ω, 0 ≤ Z n ω)
    (hZC : ∀ n ω, Z n ω ≤ C n) (n : ℕ) :
    StronglyMeasurable[ℱ n] (fun ω => ∏ j ∈ Finset.range n, Z j ω) ∧
      (∀ ω, 0 ≤ ∏ j ∈ Finset.range n, Z j ω) ∧
      Integrable (fun ω => ∏ j ∈ Finset.range n, Z j ω) μ := by
  have h1 : StronglyMeasurable[ℱ n] (fun ω => ∏ j ∈ Finset.range n, Z j ω) :=
    Finset.stronglyMeasurable_fun_prod _ fun j hj =>
      (hZm j).mono (ℱ.mono (Nat.succ_le_iff.2 (Finset.mem_range.1 hj)))
  have h2 : ∀ ω, 0 ≤ ∏ j ∈ Finset.range n, Z j ω := fun ω => Finset.prod_nonneg fun j _ => hZ0 j ω
  refine ⟨h1, h2, Integrable.of_bound (h1.mono (ℱ.le n)).aestronglyMeasurable
    (∏ j ∈ Finset.range n, C j) (ae_of_all _ fun ω => ?_)⟩
  rw [Real.norm_of_nonneg (h2 ω)]
  exact Finset.prod_le_prod₀ (fun j _ => hZ0 j ω) fun j _ => hZC j ω

/-- One step, as an identity. -/
private theorem setIntegral_prod_succ (hZm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ0 : ∀ n ω, 0 ≤ Z n ω) (hZC : ∀ n ω, Z n ω ≤ C n) (hA : MeasurableSet A)
    (hAG : ∀ n, MeasurableSet[ℱ n] (A ∩ G n))
    (hZ1 : ∀ n ω, ω ∉ G n → Z n ω = 1) (n : ℕ) :
    ∫ ω in A, ∏ j ∈ Finset.range (n + 1), Z j ω ∂μ - ∫ ω in A, ∏ j ∈ Finset.range n, Z j ω ∂μ =
      ∫ ω in A ∩ G n, (∏ j ∈ Finset.range n, Z j ω) * ((μ[Z n | ℱ n]) ω - 1) ∂μ := by
  obtain ⟨m1, m2, m3⟩ := prod_facts (μ := μ) hZm hZ0 hZC n
  obtain ⟨-, -, m4⟩ := prod_facts (μ := μ) hZm hZ0 hZC (n + 1)
  have hZi : Integrable (Z n) μ := Integrable.of_bound ((hZm n).mono (ℱ.le _)).aestronglyMeasurable
    (C n) (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hZ0 n ω)]; exact hZC n ω)
  have e1 : ∀ ω, ∏ j ∈ Finset.range (n + 1), Z j ω - ∏ j ∈ Finset.range n, Z j ω =
      (∏ j ∈ Finset.range n, Z j ω) * (Z n ω - 1) := fun ω => by
    rw [Finset.prod_range_succ]; ring
  have hi : Integrable (fun ω => (∏ j ∈ Finset.range n, Z j ω) * (Z n ω - 1)) μ := by
    refine (m4.sub m3).congr (ae_of_all _ fun ω => ?_)
    exact e1 ω
  rw [← integral_sub m4.integrableOn m3.integrableOn]
  simp only [e1]
  have h1 : ∫ ω in A, (∏ j ∈ Finset.range n, Z j ω) * (Z n ω - 1) ∂μ =
      ∫ ω in A ∩ G n, (∏ j ∈ Finset.range n, Z j ω) * (Z n ω - 1) ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA inter_subset_left fun ω hω => ?_
    rw [hZ1 n ω fun h' => hω.2 ⟨hω.1, h'⟩, sub_self, mul_zero]
  rw [h1, ← setIntegral_condExp (ℱ.le n) hi (hAG n)]
  refine setIntegral_congr_ae (ℱ.le n _ (hAG n)) ?_
  have h2 := condExp_sub hZi (integrable_const (μ := μ) (1 : ℝ)) (ℱ n)
  rw [condExp_const (ℱ.le n)] at h2
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := μ) (g := fun ω => Z n ω - 1) m1 hi
    (hZi.sub (integrable_const 1)), h2] with ω h3 h4 _
  change (μ[(fun ω => ∏ j ∈ Finset.range n, Z j ω) * fun ω => Z n ω - 1 | ℱ n]) ω = _
  rw [h3, Pi.mul_apply]
  congr 1

private theorem le_setIntegral_prod (hZm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ0 : ∀ n ω, 0 ≤ Z n ω) (hZC : ∀ n ω, Z n ω ≤ C n) (hA : MeasurableSet A)
    (hAG : ∀ n, MeasurableSet[ℱ n] (A ∩ G n))
    (hZ1 : ∀ n ω, ω ∉ G n → Z n ω = 1) (h1 : ∀ n, ∀ᵐ ω ∂μ, 1 ≤ (μ[Z n | ℱ n]) ω) (n : ℕ) :
    μ.real A ≤ ∫ ω in A, ∏ j ∈ Finset.range n, Z j ω ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := setIntegral_prod_succ (μ := μ) hZm hZ0 hZC hA hAG hZ1 n
    have h3 : 0 ≤ ∫ ω in A ∩ G n, (∏ j ∈ Finset.range n, Z j ω) * ((μ[Z n | ℱ n]) ω - 1) ∂μ := by
      refine integral_nonneg_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [h1 n] with ω h4
      exact mul_nonneg ((prod_facts (μ := μ) hZm hZ0 hZC n).2.1 ω) (sub_nonneg.2 h4)
    linarith

private theorem setIntegral_prod_le (hZm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ0 : ∀ n ω, 0 ≤ Z n ω) (hZC : ∀ n ω, Z n ω ≤ C n) (hA : MeasurableSet A)
    (hAG : ∀ n, MeasurableSet[ℱ n] (A ∩ G n))
    (hZ1 : ∀ n ω, ω ∉ G n → Z n ω = 1) (h1 : ∀ n, ∀ᵐ ω ∂μ, (μ[Z n | ℱ n]) ω ≤ 1) (n : ℕ) :
    ∫ ω in A, ∏ j ∈ Finset.range n, Z j ω ∂μ ≤ μ.real A := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := setIntegral_prod_succ (μ := μ) hZm hZ0 hZC hA hAG hZ1 n
    have h3 : ∫ ω in A ∩ G n, (∏ j ∈ Finset.range n, Z j ω) * ((μ[Z n | ℱ n]) ω - 1) ∂μ ≤ 0 := by
      refine integral_nonpos_of_ae (ae_restrict_of_ae ?_)
      filter_upwards [h1 n] with ω h4
      exact mul_nonpos_of_nonneg_of_nonpos ((prod_facts (μ := μ) hZm hZ0 hZC n).2.1 ω)
        (sub_nonpos.2 h4)
    linarith

end Products

/-! ### The test function -/

/-- The test function `e^{x - w} - e^{(1 + η) x - ⋯} / 4 - e^{(1 - η) x - ⋯} / 4`. -/
private noncomputable def testFun (η x w : ℝ) : ℝ :=
  Real.exp (x - (1 - 2 * η ^ 2) * w) -
    Real.exp ((1 + η) * x - (1 + η ^ 2) * (1 + η) ^ 2 * w) / 4 -
    Real.exp ((1 - η) * x - (1 + η ^ 2) * (1 - η) ^ 2 * w) / 4

private theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith

private theorem exp_sub_exp_div_four_nonpos {s t : ℝ} (h : s + 2 ≤ t) :
    Real.exp s - Real.exp t / 4 ≤ 0 := by
  have h1 := Real.exp_le_exp.2 h
  rw [Real.exp_add] at h1
  nlinarith [Real.exp_pos s, four_le_exp_two]

private theorem testFun_le {η x w W : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hw : 0 ≤ w) (hwW : w ≤ W) :
    testFun η x w ≤ Real.exp (2 / η + (1 + 10 * η) * W) := by
  have h2 := Real.exp_pos ((1 + η) * x - (1 + η ^ 2) * (1 + η) ^ 2 * w)
  have h3 := Real.exp_pos ((1 - η) * x - (1 + η ^ 2) * (1 - η) ^ 2 * w)
  unfold testFun
  rcases le_or_gt x (2 * w * (1 + 4 * η) + 2 / η) with h1 | h1
  · have h4 : Real.exp (x - (1 - 2 * η ^ 2) * w) ≤ Real.exp (2 / η + (1 + 10 * η) * W) := by
      refine Real.exp_le_exp.2 ?_
      have h5 : (1 + 10 * η) * w ≤ (1 + 10 * η) * W := by gcongr
      have h6 : 2 * η ^ 2 * w ≤ 2 * η * w := by gcongr; nlinarith
      linarith
    linarith
  · have h4 : η * (2 / η) = 2 := by field_simp
    have h5 := mul_lt_mul_of_pos_left h1 hη
    have h6 := exp_sub_exp_div_four_nonpos (s := x - (1 - 2 * η ^ 2) * w)
      (t := (1 + η) * x - (1 + η ^ 2) * (1 + η) ^ 2 * w) (by
        have h7 : (1 + η ^ 2) * (1 + η) ^ 2 - (1 - 2 * η ^ 2) ≤ 2 * η + 8 * η ^ 2 := by
          nlinarith [pow_pos hη 2, pow_pos hη 3, pow_pos hη 4,
            mul_le_mul_of_nonneg_left hη1 (pow_pos hη 2).le,
            mul_le_mul_of_nonneg_left hη1 (pow_pos hη 3).le]
        have h8 := mul_le_mul_of_nonneg_right h7 hw
        linarith)
    linarith [Real.exp_pos (2 / η + (1 + 10 * η) * W)]

private theorem testFun_nonpos {η x w : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hw : 1 / (2 * η ^ 2) ≤ w)
    (hx : x ≤ 2 * w * (1 - 4 * η)) : testFun η x w ≤ 0 := by
  have hw0 : 0 ≤ w := (by positivity : 0 ≤ 1 / (2 * η ^ 2)).trans hw
  have h2 := Real.exp_pos ((1 + η) * x - (1 + η ^ 2) * (1 + η) ^ 2 * w)
  rw [div_le_iff₀ (by positivity)] at hw
  have h6 := exp_sub_exp_div_four_nonpos (s := x - (1 - 2 * η ^ 2) * w)
    (t := (1 - η) * x - (1 + η ^ 2) * (1 - η) ^ 2 * w) (by
      have h7 : 2 * η - 4 * η ^ 2 ≤ (1 - 2 * η ^ 2) - (1 + η ^ 2) * (1 - η) ^ 2 := by
        nlinarith [pow_pos hη 2, pow_pos hη 3, pow_pos hη 4,
          mul_le_mul_of_nonneg_left hη1 (pow_pos hη 2).le,
          mul_le_mul_of_nonneg_left hη1 (pow_pos hη 3).le]
      have h8 := mul_le_mul_of_nonneg_right h7 hw0
      have h9 := mul_le_mul_of_nonneg_left hx hη.le
      linarith)
  unfold testFun
  linarith

namespace IsDominatedMartingaleDifference

variable {X B q : ℕ → Ω → ℝ} (h : IsDominatedMartingaleDifference X B q ℱ μ)
include h

/-- **One epoch.** Let `S = ∑ c j X j` with small bounded weights `c j` known at time `j`, which
vanish outside the predictable sets `G j`, and let `w = r² ∑ c j ² q j / 2`. Let `A` be an event
that is known at each time `j` at which the epoch is active. Given `A`, the event that `w` is large
and `r S ≤ 2 w (1 - 4 η)` misses at least the fraction `exp (-(2 / η + (1 + 10 η) W)) / 2`. -/
private theorem measureReal_epoch_le [IsProbabilityMeasure μ] {c : ℕ → Ω → ℝ}
    (hcm : ∀ j, Measurable[ℱ j] (c j)) {M r η W : ℝ} (hcM : ∀ j ω, |c j ω| ≤ M) (hr : 0 < r)
    (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hcX : ∀ j ω, |r * c j ω * X j ω| ≤ η ^ 2 / 2) {N : ℕ}
    (hW : ∀ ω, r ^ 2 * (∑ j ∈ Finset.range N, c j ω ^ 2 * q j ω) / 2 ≤ W)
    {A E : Set Ω} {G : ℕ → Set Ω} (hA : MeasurableSet A) (hE : MeasurableSet E)
    (hAG : ∀ n, MeasurableSet[ℱ n] (A ∩ G n)) (hcG : ∀ n ω, ω ∉ G n → c n ω = 0)
    (hE1 : ∀ ω ∈ E, 1 / (2 * η ^ 2) ≤ r ^ 2 * (∑ j ∈ Finset.range N, c j ω ^ 2 * q j ω) / 2)
    (hE2 : ∀ ω ∈ E, r * ∑ j ∈ Finset.range N, c j ω * X j ω ≤
      2 * (r ^ 2 * (∑ j ∈ Finset.range N, c j ω ^ 2 * q j ω) / 2) * (1 - 4 * η)) :
    μ.real (A ∩ E) ≤ (1 - 1 / (2 * Real.exp (2 / η + (1 + 10 * η) * W))) * μ.real A := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hM : 0 ≤ M := (abs_nonneg _).trans (hcM 0 hΩ.some)
  have hγ : η ^ 2 ≤ 1 / 4 := by nlinarith
  -- the three exponential processes
  set Z : ℝ → ℝ → ℕ → Ω → ℝ := fun θ α j ω =>
    Real.exp (θ * r * c j ω * X j ω - α * ((θ * r * c j ω) ^ 2 * q j ω) / 2) with hZ
  have hd : ∀ θ, 0 ≤ θ → θ ≤ 2 → ∀ j, (Measurable[ℱ j] fun ω => θ * r * c j ω) ∧
      (∀ ω, |θ * r * c j ω| ≤ 2 * r * M) ∧ ∀ ω, |θ * r * c j ω * X j ω| ≤ η ^ 2 := by
    intro θ h0 h2 j
    refine ⟨(hcm j).const_mul _, fun ω => ?_, fun ω => ?_⟩
    · rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul (by gcongr) (hcM j ω) (abs_nonneg _) (by positivity)
    · have e : θ * r * c j ω * X j ω = θ * (r * c j ω * X j ω) := by ring
      rw [e, abs_mul, abs_of_nonneg h0]
      have := mul_le_mul h2 (hcX j ω) (abs_nonneg _) zero_le_two
      linarith
  have hZm : ∀ θ, 0 ≤ θ → θ ≤ 2 → ∀ α n, StronglyMeasurable[ℱ (n + 1)] (Z θ α n) :=
      fun θ h0 h2 α n => by
    have h3 := (hd θ h0 h2 n).1
    have h4 : Measurable[ℱ n] fun ω => α * ((θ * r * c n ω) ^ 2 * q n ω) / 2 :=
      (((h3.pow_const 2).mul (h.meas_var n).measurable).const_mul _).div_const _
    exact (((h3.mono (ℱ.mono n.le_succ) le_rfl).mul (h.meas n).measurable).sub
      (h4.mono (ℱ.mono n.le_succ) le_rfl)).exp.stronglyMeasurable
  have hZ0 : ∀ θ α n ω, 0 ≤ Z θ α n ω := fun θ α n ω => (Real.exp_pos _).le
  have hZC : ∀ θ, 0 ≤ θ → θ ≤ 2 → ∀ α, 0 ≤ α → ∀ n ω, Z θ α n ω ≤ Real.exp (η ^ 2) :=
      fun θ h0 h2 α hα n ω => by
    refine Real.exp_le_exp.2 ?_
    have h3 := (abs_le.1 ((hd θ h0 h2 n).2.2 ω)).2
    have h4 : 0 ≤ α * ((θ * r * c n ω) ^ 2 * q n ω) / 2 := by
      have := h.var_nonneg n ω
      positivity
    linarith
  have hZ1 : ∀ θ α n ω, ω ∉ G n → Z θ α n ω = 1 := fun θ α n ω hω => by
    rw [hZ]
    simp only
    rw [hcG n ω hω]
    simp
  have hprod : ∀ θ α ω, ∏ j ∈ Finset.range N, Z θ α j ω =
      Real.exp (θ * (r * ∑ j ∈ Finset.range N, c j ω * X j ω) -
        α * θ ^ 2 * (r ^ 2 * (∑ j ∈ Finset.range N, c j ω ^ 2 * q j ω) / 2)) := fun θ α ω => by
    rw [hZ]
    simp only
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_div]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hα1 : 0 ≤ 1 - 2 * η ^ 2 := by linarith
  have k1 := le_setIntegral_prod (μ := μ) (hZm 1 zero_le_one one_le_two (1 - 2 * η ^ 2)) (hZ0 _ _)
    (hZC 1 zero_le_one one_le_two _ hα1) hA hAG (hZ1 _ _) (fun n => (h.condExp_exp_bounds
      (hd 1 zero_le_one one_le_two n).1 (hd 1 zero_le_one one_le_two n).2.1 hγ
      (hd 1 zero_le_one one_le_two n).2.2).1) N
  have hupper : ∀ θ, 0 ≤ θ → θ ≤ 2 →
      ∫ ω in A, ∏ j ∈ Finset.range N, Z θ (1 + η ^ 2) j ω ∂μ ≤ μ.real A := fun θ h0 h2 =>
    setIntegral_prod_le (μ := μ) (hZm θ h0 h2 (1 + η ^ 2)) (hZ0 _ _)
      (hZC θ h0 h2 _ (by positivity)) hA hAG (hZ1 _ _) (fun n => (h.condExp_exp_bounds
      (hd θ h0 h2 n).1 (hd θ h0 h2 n).2.1 hγ (hd θ h0 h2 n).2.2).2) N
  have k2 := hupper (1 + η) (by linarith) (by linarith)
  have k3 := hupper (1 - η) (by linarith) (by linarith)
  have i1 := (prod_facts (μ := μ) (hZm 1 zero_le_one one_le_two (1 - 2 * η ^ 2)) (hZ0 _ _)
    (hZC 1 zero_le_one one_le_two _ hα1) N).2.2
  have i2 := (prod_facts (μ := μ) (hZm (1 + η) (by linarith) (by linarith) (1 + η ^ 2)) (hZ0 _ _)
    (hZC (1 + η) (by linarith) (by linarith) _ (by positivity)) N).2.2
  have i3 := (prod_facts (μ := μ) (hZm (1 - η) (by linarith) (by linarith) (1 + η ^ 2)) (hZ0 _ _)
    (hZC (1 - η) (by linarith) (by linarith) _ (by positivity)) N).2.2
  -- the test function
  set x : Ω → ℝ := fun ω => r * ∑ j ∈ Finset.range N, c j ω * X j ω with hx
  set w : Ω → ℝ := fun ω => r ^ 2 * (∑ j ∈ Finset.range N, c j ω ^ 2 * q j ω) / 2 with hwd
  have hw0 : ∀ ω, 0 ≤ w ω := fun ω => by
    have : 0 ≤ ∑ j ∈ Finset.range N, c j ω ^ 2 * q j ω :=
      Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (h.var_nonneg j ω)
    positivity
  have eF : ∀ ω, testFun η (x ω) (w ω) = ∏ j ∈ Finset.range N, Z 1 (1 - 2 * η ^ 2) j ω -
      (∏ j ∈ Finset.range N, Z (1 + η) (1 + η ^ 2) j ω) / 4 -
      (∏ j ∈ Finset.range N, Z (1 - η) (1 + η ^ 2) j ω) / 4 := fun ω => by
    rw [hprod, hprod, hprod, testFun, one_mul, one_pow, mul_one]
  have iF : Integrable (fun ω => testFun η (x ω) (w ω)) μ := by
    simp only [eF]
    exact (i1.sub (i2.div_const 4)).sub (i3.div_const 4)
  have hF : μ.real A / 2 ≤ ∫ ω in A, testFun η (x ω) (w ω) ∂μ := by
    simp only [eF]
    have i4 : Integrable (fun ω => ∏ j ∈ Finset.range N, Z 1 (1 - 2 * η ^ 2) j ω -
        (∏ j ∈ Finset.range N, Z (1 + η) (1 + η ^ 2) j ω) / 4) μ := i1.sub (i2.div_const 4)
    rw [integral_sub i4.integrableOn (i3.div_const 4).integrableOn,
      integral_sub i1.integrableOn (i2.div_const 4).integrableOn, integral_div, integral_div]
    linarith
  set D := Real.exp (2 / η + (1 + 10 * η) * W) with hD
  have hD0 : 0 < D := Real.exp_pos _
  have hF2 : ∫ ω in A, testFun η (x ω) (w ω) ∂μ ≤ D * μ.real (A \ E) := by
    rw [← integral_inter_add_sdiff hE iF.integrableOn]
    have h1 : ∫ ω in A ∩ E, testFun η (x ω) (w ω) ∂μ ≤ 0 :=
      setIntegral_nonpos (hA.inter hE) fun ω hω =>
        testFun_nonpos hη hη1 (hE1 ω hω.2) (hE2 ω hω.2)
    have h2 : ∫ ω in A \ E, testFun η (x ω) (w ω) ∂μ ≤ ∫ _ω in A \ E, D ∂μ :=
      setIntegral_mono iF.integrableOn (integrable_const _).integrableOn fun ω =>
        testFun_le hη hη1 (hw0 ω) (hW ω)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h2
    linarith
  have h1 : μ.real (A ∩ E) + μ.real (A \ E) = μ.real A := measureReal_inter_add_sdiff hE
  have h2 : 1 / (2 * D) * μ.real A ≤ μ.real (A \ E) := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith
  linarith

end IsDominatedMartingaleDifference

/-- A Borel–Cantelli lemma: if each new event removes a fraction `p k` of the intersection of the
previous ones, with `∑ p k = ∞`, then the intersection is null. -/
private theorem measure_iInter_eq_zero [IsProbabilityMeasure μ] {A : ℕ → Set Ω} {p : ℕ → ℝ}
    (hp : ∀ k, 0 ≤ p k) (hps : ¬Summable p)
    (hA : ∀ k, μ.real (A (k + 1)) ≤ (1 - p k) * μ.real (A k)) : μ (⋂ k, A k) = 0 := by
  have h1 : ∀ k, μ.real (A k) ≤ Real.exp (-∑ i ∈ Finset.range k, p i) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine (hA k).trans ?_
      rw [Finset.sum_range_succ, neg_add, Real.exp_add, mul_comm]
      refine (mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (p k)) measureReal_nonneg).trans ?_
      gcongr
  have h2 : Tendsto (fun k => Real.exp (-∑ i ∈ Finset.range k, p i)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((not_summable_iff_tendsto_nat_atTop_of_nonneg hp).1 hps)
  have h3 : μ.real (⋂ k, A k) ≤ 0 := ge_of_tendsto' h2 fun k =>
    (measureReal_mono (iInter_subset A k)).trans (h1 k)
  exact (measureReal_eq_zero_iff).1 (le_antisymm h3 measureReal_nonneg)

namespace IsDominatedMartingaleDifference

variable {X B q : ℕ → Ω → ℝ} (h : IsDominatedMartingaleDifference X B q ℱ μ)
include h

/-- A deterministic time by which the clock has passed `s`, except on a small part of the event where
it does. -/
private theorem exists_time [IsProbabilityMeasure μ] (s : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ N, μ {ω | (∃ n, s < cumulativeClock (q · ω) n) ∧ cumulativeClock (q · ω) N ≤ s} ≤ δ := by
  have hm : ∀ n, MeasurableSet {ω | s < cumulativeClock (q · ω) n} := fun n =>
    measurableSet_lt measurable_const
      ((h.stronglyMeasurable_cumulativeClock n.le_succ).mono (ℱ.le n)).measurable
  set F : ℕ → Set Ω := fun N => {ω | (∃ n, s < cumulativeClock (q · ω) n) ∧ cumulativeClock (q · ω) N ≤ s} with hF
  have hFm : ∀ N, MeasurableSet (F N) := fun N => by
    have e : F N = (⋃ n, {ω | s < cumulativeClock (q · ω) n}) ∩ {ω | s < cumulativeClock (q · ω) N}ᶜ := by
      ext ω; simp [hF]
    rw [e]
    exact (MeasurableSet.iUnion hm).inter (hm N).compl
  have hanti : Antitone F := fun M N hMN ω hω =>
    ⟨hω.1, (monotone_cumulativeClock (fun j => h.var_nonneg j ω) hMN).trans hω.2⟩
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun N => (hFm N).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ N, F N = ∅ := by
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨n, hn⟩ := (mem_iInter.1 hω 0).1
    exact absurd (mem_iInter.1 hω n).2 (not_le.2 hn)
  rw [h2, measure_empty] at h1
  exact (h1.eventually_le_const hδ).exists

/-- The lower bound with explicit constants. -/
private theorem ae_frequently_le_polyWindowSum_aux [IsProbabilityMeasure μ] (p : ℝ[X]) {R : ℕ}
    (hR : 2 ≤ R) {A d : ℝ} (hA : A = ∫ t in (1 / R : ℝ)..1, p.eval t ^ 2) (hA0 : 0 < A)
    (hd : 0 < d) (hd1 : d ≤ 1 / 2) :
    ∀ᵐ ω ∂μ, IsLilRegular (X · ω) (q · ω) (B · ω) → ∃ᶠ k : ℕ in atTop, ∀ᶠ n in atTop,
      (1 - 2 * d) * √A * lilBoundary ((R : ℝ) ^ k) ≤
        polyWindowSum p (1 / R) 1 ((R : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n := by
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hR1 : (1 : ℝ) < R := by linarith
  have hRi : (0 : ℝ) < 1 / R := by positivity
  have hRi1 : (1 : ℝ) / R ≤ 1 := by rw [div_le_one hR0]; linarith
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.continuous.continuousOn
  set M := max M₀ 1 with hMd
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  have hw : ∀ u, |polyWindowWeight p (1 / R) 1 u| ≤ M := fun u => by
    unfold polyWindowWeight
    split_ifs with h1
    · exact (hM₀ u ⟨hRi.le.trans h1.1.le, h1.2⟩).trans (le_max_left _ _)
    · simpa using hM0.le
  set η := d / 40 with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 4 := by rw [hη]; linarith
  set κ := 1 - d with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hκ1 : κ ≤ 1 := by rw [hκ]; linarith
  have hexp : (1 + 10 * η) * ((1 + η) * κ ^ 2) ≤ 1 := by
    have h1 : (1 + 10 * η) * (1 + η) ≤ 1 + d := by rw [hη]; nlinarith
    calc _ = (1 + 10 * η) * (1 + η) * κ ^ 2 := by ring
      _ ≤ (1 + d) * κ ^ 2 := by gcongr
      _ = (1 + d) * (1 - d) * κ := by rw [hκ]; ring
      _ ≤ 1 * 1 := by gcongr; nlinarith
      _ = 1 := mul_one 1
  have hcoef : 1 - 2 * d ≤ κ * ((1 - η) * (1 - 4 * η)) := by
    rw [hκ, hη]; nlinarith [mul_pos hd hd, mul_pos (mul_pos hd hd) hd]
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hR1
  have hll : Tendsto (fun k : ℕ => Real.log (Real.log ((R : ℝ) ^ k))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hpow)
  set s : ℕ → ℝ := fun k => (R : ℝ) ^ k with hs
  have hs0 : ∀ k, 0 < s k := fun k => pow_pos hR0 k
  set l : ℕ → ℝ := fun k => Real.log (Real.log (s k)) with hl
  set γ := η ^ 2 * √A / (4 * M) with hγ
  have hγ0 : 0 < γ := by positivity
  set g : ℕ → ℝ := fun k => γ * √(s k / l k) with hg
  set r : ℕ → ℝ := fun k => κ * √(2 * l k / (A * s k)) with hr
  -- the weights
  set v : ℕ → ℕ → Ω → ℝ := fun k j ω => polyWindowWeight p (1 / R) 1 (cumulativeClock (q · ω) (j + 1) / s k)
    with hv
  have hvm : ∀ k j, Measurable[ℱ j] (v k j) := fun k j => h.measurable_polyWindowWeight p _ _ _ j
  set U : ℕ → ℕ → Ω → ℝ := fun k n ω => ∑ i ∈ Finset.range n, v k i ω ^ 2 * q i ω with hU
  have hUm : ∀ k j, Measurable[ℱ j] (U k (j + 1)) := fun k j =>
    Finset.measurable_fun_sum _ fun i hi =>
      ((((hvm k i).pow_const 2).mul (h.meas_var i).measurable).mono
        (ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) le_rfl)
  set Good : ℕ → ℕ → Set Ω := fun k j =>
    {ω | B j ω ≤ g k} ∩ {ω | U k (j + 1) ω ≤ (1 + η) * (A * s k)} with hGood
  have hGm : ∀ k j, MeasurableSet[ℱ j] (Good k j) := fun k j =>
    (measurableSet_le (h.meas_bound j).measurable measurable_const).inter
      (measurableSet_le (hUm k j) measurable_const)
  set c : ℕ → ℕ → Ω → ℝ := fun k j => (Good k j).indicator (v k j) with hc
  have hcm : ∀ k j, Measurable[ℱ j] (c k j) := fun k j => (hvm k j).indicator (hGm k j)
  have hcM : ∀ k j ω, |c k j ω| ≤ M := fun k j ω =>
    (norm_indicator_le_norm_self (v k j) ω).trans (hw _)
  -- the time horizons
  choose N hN using fun k : ℕ => h.exists_time (s k)
    (show (0 : ℝ≥0∞) < ENNReal.ofReal ((1 / 2) ^ k) from ENNReal.ofReal_pos.2 (by positivity))
  set S : ℕ → ℕ → Ω → ℝ := fun k n ω => ∑ j ∈ Finset.range n, c k j ω * X j ω with hS
  set Q : ℕ → ℕ → Ω → ℝ := fun k n ω => ∑ j ∈ Finset.range n, c k j ω ^ 2 * q j ω with hQ
  have hSm : ∀ k n, Measurable[ℱ n] (S k n) := fun k n =>
    Finset.measurable_fun_sum _ fun i hi => by
      have hi' := Finset.mem_range.1 hi
      exact ((hcm k i).mono (ℱ.mono hi'.le) le_rfl).mul
        ((h.meas i).mono (ℱ.mono (Nat.succ_le_iff.2 hi'))).measurable
  have hQm : ∀ k n, Measurable[ℱ n] (Q k n) := fun k n =>
    Finset.measurable_fun_sum _ fun i hi =>
      (((hcm k i).pow_const 2).mul (h.meas_var i).measurable).mono
        (ℱ.mono (Finset.mem_range.1 hi).le) le_rfl
  have hVm : ∀ n i, n ≤ i + 1 → Measurable[ℱ i] fun ω => cumulativeClock (q · ω) n := fun n i hn =>
    (h.stronglyMeasurable_cumulativeClock hn).measurable
  -- the event that epoch `k` is complete but its sum is too small
  set F : ℕ → ℕ → ℕ → Set Ω := fun k n m => {ω | s k < cumulativeClock (q · ω) n} ∩
    ({ω | (1 - η) * (A * s k) ≤ Q k m ω} ∩
      {ω | r k * S k m ω ≤ 2 * (r k ^ 2 * Q k m ω / 2) * (1 - 4 * η)}) with hF
  have hFm : ∀ k n m i, n ≤ i + 1 → m ≤ i → MeasurableSet[ℱ i] (F k n m) := fun k n m i hn hm => by
    have m1 := (hQm k m).mono (ℱ.mono hm) le_rfl
    have m2 := (hSm k m).mono (ℱ.mono hm) le_rfl
    exact (measurableSet_lt measurable_const (hVm n i hn)).inter
      ((measurableSet_le measurable_const m1).inter (measurableSet_le (m2.const_mul _)
        ((((m1.const_mul _).div_const 2).const_mul 2).mul_const _)))
  set E : ℕ → Set Ω := fun k => F k (N k) (N k) with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    ℱ.le (N k) _ (hFm k (N k) (N k) (N k) (Nat.le_succ _) le_rfl)
  -- outside its window an epoch does not change
  have hc0 : ∀ k j ω, ¬(s k / R < cumulativeClock (q · ω) (j + 1) ∧ cumulativeClock (q · ω) (j + 1) ≤ s k) →
      c k j ω = 0 := fun k j ω hj => by
    have h1 : v k j ω = 0 := ite_eq_right fun h' => hj ⟨by
      have := (lt_div_iff₀ (hs0 k)).1 h'.1
      rwa [one_div_mul_eq_div] at this, (div_le_one (hs0 k)).1 h'.2⟩
    rw [hc]
    simp only
    by_cases h2 : ω ∈ Good k j
    · rw [indicator_of_mem h2, h1]
    · rw [indicator_of_notMem h2]
  have hstop : ∀ k n m ω, s k < cumulativeClock (q · ω) (n + 1) →
      S k m ω = S k (min m n) ω ∧ Q k m ω = Q k (min m n) ω := fun k n m ω hn => by
    have h1 : ∀ j, n ≤ j → c k j ω = 0 := fun j hj => hc0 k j ω fun h' =>
      absurd h'.2 (not_le.2 (hn.trans_le (monotone_cumulativeClock (fun j => h.var_nonneg j ω)
        (Nat.succ_le_succ hj))))
    rcases le_total m n with h2 | h2
    · rw [min_eq_left h2]; exact ⟨rfl, rfl⟩
    · rw [min_eq_right h2]
      simp only [hS, hQ]
      rw [← Finset.sum_range_add_sum_Ico _ h2, ← Finset.sum_range_add_sum_Ico _ h2]
      constructor <;>
      · rw [add_eq_left]
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [h1 j (Finset.mem_Ico.1 hj).1]; simp
  have hEG : ∀ i k n, i < k → MeasurableSet[ℱ n] (E i ∩ {ω | s k / R < cumulativeClock (q · ω) (n + 1)}) := by
    intro i k n hik
    have hsk : s i ≤ s k / R := by
      rw [le_div_iff₀ hR0, hs]
      simp only
      rw [← pow_succ]
      exact pow_le_pow_right₀ hR1.le hik
    have hGn : MeasurableSet[ℱ n] {ω | s k / R < cumulativeClock (q · ω) (n + 1)} :=
      measurableSet_lt measurable_const (hVm (n + 1) n le_rfl)
    have e : E i ∩ {ω | s k / R < cumulativeClock (q · ω) (n + 1)} =
        F i (min (N i) (n + 1)) (min (N i) n) ∩ {ω | s k / R < cumulativeClock (q · ω) (n + 1)} := by
      ext ω
      simp only [hE, hF, mem_inter_iff, mem_ofPred_eq, and_congr_left_iff]
      intro h1
      have h2 := hsk.trans_lt h1
      obtain ⟨h3, h4⟩ := hstop i n (N i) ω h2
      rw [h3, h4]
      have h5 : s i < cumulativeClock (q · ω) (N i) ↔ s i < cumulativeClock (q · ω) (min (N i) (n + 1)) := by
        rcases le_total (N i) (n + 1) with h6 | h6
        · rw [min_eq_left h6]
        · rw [min_eq_right h6]
          exact ⟨fun _ => h2, fun _ => h2.trans_le
            (monotone_cumulativeClock (fun j => h.var_nonneg j ω) h6)⟩
      rw [h5]
    rw [e]
    exact (hFm i _ _ n (min_le_right _ _) (min_le_right _ _)).inter hGn
  -- large scales
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, ∀ k ≥ k₀, 0 < l k ∧ 1 / (2 * η ^ 2) ≤ (1 - η) * κ ^ 2 * l k ∧ 2 ≤ k := by
    refine eventually_atTop.1 ?_
    have h1 : 0 < (1 - η) * κ ^ 2 := by
      have : 0 < 1 - η := by linarith
      positivity
    exact (hll.eventually_gt_atTop 0).and (((hll.const_mul_atTop h1).eventually_ge_atTop _).and
      (eventually_ge_atTop 2))
  have hr0 : ∀ k ≥ k₀, 0 < r k := fun k hk => by
    have := (hk₀ k hk).1
    have := hs0 k
    positivity
  have hrsq : ∀ k ≥ k₀, r k ^ 2 * (A * s k) = 2 * κ ^ 2 * l k := fun k hk => by
    have h1 := (hk₀ k hk).1
    have h2 := hs0 k
    rw [hr]
    simp only
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  -- one epoch, given the previous ones
  have hepoch : ∀ k ≥ k₀, ∀ D : Set Ω, MeasurableSet D →
      (∀ n, MeasurableSet[ℱ n] (D ∩ {ω | s k / R < cumulativeClock (q · ω) (n + 1)})) →
      μ.real (D ∩ E k) ≤ (1 - 1 / (2 * (Real.exp (2 / η) * Real.log (s k)))) * μ.real D := by
    intro k hk D hD hDG
    obtain ⟨hl0, hl1, hk2⟩ := hk₀ k hk
    have hsk := hs0 k
    have hQle : ∀ ω, Q k (N k) ω ≤ (1 + η) * (A * s k) := fun ω => by
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_ite_succ_le
        (v := fun j => v k j ω ^ 2 * q j ω) (c := (1 + η) * (A * s k))
        (fun j => mul_nonneg (sq_nonneg _) (h.var_nonneg j ω)) (by positivity) (N k))
      by_cases h1 : ω ∈ Good k j
      · rw [hc]
        simp only
        rw [indicator_of_mem h1]
        exact (ite_eq_left (show ∑ i ∈ Finset.range (j + 1), v k i ω ^ 2 * q i ω ≤
          (1 + η) * (A * s k) from h1.2)).ge
      · rw [hc]
        simp only
        rw [indicator_of_notMem h1]
        have := mul_nonneg (sq_nonneg (v k j ω)) (h.var_nonneg j ω)
        split_ifs <;> simp [this]
    have key := h.measureReal_epoch_le (c := c k) (hcm k) (M := M) (r := r k) (η := η)
      (W := (1 + η) * κ ^ 2 * l k) (hcM k) (hr0 k hk) hη0 hη1 (N := N k) (A := D) (E := E k)
      (G := fun n => {ω | s k / R < cumulativeClock (q · ω) (n + 1)}) (fun j ω => ?_) (fun ω => ?_) hD (hEm k)
      hDG (fun n ω hω => hc0 k n ω fun h' => hω h'.1) (fun ω hω => ?_) (fun ω hω => hω.2.2)
    · refine key.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
      have hlog : 0 < Real.log (s k) := by
        have : (1 : ℝ) < s k := one_lt_pow₀ hR1 (by omega)
        exact Real.log_pos this
      have h1 : Real.exp (2 / η + (1 + 10 * η) * ((1 + η) * κ ^ 2 * l k)) ≤
          Real.exp (2 / η) * Real.log (s k) := by
        rw [Real.exp_add]
        gcongr
        rw [← Real.exp_log hlog]
        refine Real.exp_le_exp.2 ?_
        calc _ = (1 + 10 * η) * ((1 + η) * κ ^ 2) * l k := by ring
          _ ≤ 1 * l k := by gcongr
          _ = _ := one_mul _
      gcongr
    · by_cases h1 : ω ∈ Good k j
      · have h2 : |X j ω| ≤ g k := (h.abs_le_bound j ω).trans h1.1
        have h3 : r k * M * g k = κ * √2 * (η ^ 2 / 4) := by
          rw [hr, hg, hγ]
          simp only
          rw [Real.sqrt_div (by positivity), Real.sqrt_div hsk.le, Real.sqrt_mul zero_le_two,
            Real.sqrt_mul hA0.le]
          have := Real.sqrt_pos.2 hl0
          have := Real.sqrt_pos.2 hsk
          have := Real.sqrt_pos.2 hA0
          field_simp
        have h4 : √2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        rw [abs_mul, abs_mul, abs_of_pos (hr0 k hk)]
        calc _ ≤ r k * M * g k := by
              have := (hr0 k hk).le
              have := hcM k j ω
              gcongr
          _ = κ * √2 * (η ^ 2 / 4) := h3
          _ ≤ 1 * 2 * (η ^ 2 / 4) := by gcongr
          _ = _ := by ring
      · have h2 : c k j ω = 0 := indicator_of_notMem h1 _
        rw [h2, mul_zero, zero_mul, abs_zero]
        positivity
    · have h1 := mul_le_mul_of_nonneg_left (hQle ω) (sq_nonneg (r k))
      have h2 := hrsq k hk
      have e : r k ^ 2 * ((1 + η) * (A * s k)) = (1 + η) * (r k ^ 2 * (A * s k)) := by ring
      rw [e, h2] at h1
      change r k ^ 2 * Q k (N k) ω / 2 ≤ _
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (show _ ≤ Q k (N k) ω from hω.2.1) (sq_nonneg (r k))
      have h2 := hrsq k hk
      have e : r k ^ 2 * ((1 - η) * (A * s k)) = (1 - η) * (r k ^ 2 * (A * s k)) := by ring
      rw [e, h2] at h1
      change _ ≤ r k ^ 2 * Q k (N k) ω / 2
      linarith
  -- infinitely many epochs succeed
  have hio : ∀ᵐ ω ∂μ, ∀ K ≥ k₀, ∃ k ≥ K, ω ∉ E k := by
    refine ae_all_iff.2 fun K => ?_
    by_cases hK : k₀ ≤ K
    swap
    · exact ae_of_all _ fun ω h' => absurd h' hK
    set D : ℕ → Set Ω := fun m => ⋂ i ∈ Finset.range m, E (K + i) with hD
    have hDs : ∀ m, D (m + 1) = D m ∩ E (K + m) := fun m => by
      ext ω
      simp only [hD, mem_iInter, Finset.mem_range, mem_inter_iff]
      constructor
      · exact fun h' => ⟨fun i hi => h' i (hi.trans m.lt_succ_self), h' m m.lt_succ_self⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
        exacts [h1 i h3, h2]
    have hDm : ∀ m, MeasurableSet (D m) := fun m =>
      Finset.measurableSet_biInter _ fun i _ => hEm _
    have hDG : ∀ m k n, K + m ≤ k →
        MeasurableSet[ℱ n] (D m ∩ {ω | s k / R < cumulativeClock (q · ω) (n + 1)}) := by
      intro m k n hmk
      induction m with
      | zero =>
        have : D 0 = univ := by simp [hD]
        rw [this, univ_inter]
        exact measurableSet_lt measurable_const (hVm (n + 1) n le_rfl)
      | succ m ih =>
        rw [hDs, inter_inter_distrib_right]
        exact (ih (by omega)).inter (hEG _ k n (by omega))
    have hlogR : 0 < Real.log R := Real.log_pos hR1
    set C := 2 * (Real.exp (2 / η) * Real.log R) with hC
    have hC0 : 0 < C := by positivity
    have hp : ∀ m, 1 / (2 * (Real.exp (2 / η) * Real.log (s (K + m)))) =
        1 / C * (1 / ((m + K : ℕ) : ℝ)) := fun m => by
      rw [hs]
      simp only
      rw [Real.log_pow, hC, add_comm K m, one_div_mul_one_div]
      congr 1; ring
    have h0 : μ (⋂ m, D m) = 0 := by
      refine measure_iInter_eq_zero (p := fun m : ℕ => 1 / C * (1 / ((m + K : ℕ) : ℝ)))
        (fun m => by positivity) ?_ fun m => ?_
      · rw [summable_mul_left_iff (by positivity)]
        exact fun h' => Real.not_summable_one_div_natCast
          ((summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) K).1 h')
      · rw [hDs, ← hp]
        exact hepoch (K + m) (by omega) (D m) (hDm m) fun n => hDG m _ n le_rfl
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω _
    by_contra hcon
    push Not at hcon
    exact hω (mem_iInter.2 fun m => mem_iInter₂.2 fun i _ => hcon (K + i) (by omega))
  -- the horizons are long enough
  have hsum : ∑' k, μ {ω | (∃ n, s k < cumulativeClock (q · ω) n) ∧ cumulativeClock (q · ω) (N k) ≤ s k} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hN)
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
  filter_upwards [hio, ae_eventually_notMem hsum] with ω h1 h2 hreg
  have h3 := hpow.eventually (hreg.eventually_abs_sum_sq_sub_le p hRi.le hRi1
    (show 0 < η * A by positivity))
  have h4 := hpow.eventually (hreg.eventually_sq_le (C := 1) le_rfl
    (show 0 < γ ^ 2 by positivity))
  have hfr : ∃ᶠ k in atTop, ω ∉ E k := frequently_atTop.2 fun K => by
    obtain ⟨k, hk1, hk2⟩ := h1 (max K k₀) (le_max_right _ _)
    exact ⟨k, (le_max_left _ _).trans hk1, hk2⟩
  refine (hfr.and_eventually ((eventually_ge_atTop k₀).and (h2.and (h3.and h4)))).mono ?_
  rintro k ⟨hkE, hk, h2, h3, h4⟩
  obtain ⟨hl0, -, -⟩ := hk₀ k hk
  have hsk := hs0 k
  have hNk : s k < cumulativeClock (q · ω) (N k) := by
    by_contra h'
    exact h2 ⟨(hreg.tendsto.eventually_gt_atTop (s k)).exists, not_lt.1 h'⟩
  rw [← hA] at h3
  have hUle : ∀ n, U k n ω ≤ (1 + η) * (A * s k) := fun n => by
    obtain ⟨n', h5, h6⟩ := ((hreg.tendsto.eventually_ge_atTop (1 * s k)).and
      (eventually_ge_atTop n)).exists
    have h7 := (abs_le.1 (h3 n' h5)).1
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h6) fun j _ _ =>
      mul_nonneg (sq_nonneg _) (h.var_nonneg j ω)).trans ?_
    change _ ≤ s k * A - ∑ j ∈ Finset.range n', v k j ω ^ 2 * q j ω at h7
    linarith
  -- the truncation is not active
  have hcv : ∀ j, c k j ω = v k j ω := fun j => by
    by_cases h5 : cumulativeClock (q · ω) (j + 1) ≤ s k
    · refine indicator_of_mem (show ω ∈ Good k j from ⟨?_, hUle _⟩) _
      have h6 := h4 j (by
        rw [one_mul]; exact (monotone_cumulativeClock hreg.nonneg j.le_succ).trans h5)
      change B j ω ≤ g k
      refine le_of_sq_le_sq (h6.trans (le_of_eq ?_)) (by positivity)
      rw [hg]
      simp only
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    · rw [hc0 k j ω fun h' => h5 h'.2]
      exact (ite_eq_right fun h' => h5 ((div_le_one hsk).1 h'.2)).symm
  have hQk : (1 - η) * (A * s k) ≤ Q k (N k) ω := by
    have h7 := (abs_le.1 (h3 (N k) (by rw [one_mul]; exact hNk.le))).2
    have e : Q k (N k) ω = ∑ j ∈ Finset.range (N k), v k j ω ^ 2 * q j ω :=
      Finset.sum_congr rfl fun j _ => by rw [hcv]
    rw [e]
    change s k * A - ∑ j ∈ Finset.range (N k), v k j ω ^ 2 * q j ω ≤ _ at h7
    linarith
  have hbig : 2 * (r k ^ 2 * Q k (N k) ω / 2) * (1 - 4 * η) < r k * S k (N k) ω := by
    by_contra h'
    exact hkE ⟨hNk, hQk, not_lt.1 h'⟩
  have hrk := hr0 k hk
  have h5 : r k * ((1 - η) * (A * s k)) * (1 - 4 * η) ≤ S k (N k) ω := by
    have h6 : r k * (r k * Q k (N k) ω * (1 - 4 * η)) ≤ r k * S k (N k) ω := by
      linarith
    have h7 := le_of_mul_le_mul_left h6 hrk
    have h8 : 0 ≤ 1 - 4 * η := by linarith
    refine le_trans ?_ h7
    gcongr
  have h6 : r k * (A * s k) = κ * (√A * lilBoundary (s k)) := by
    have h7 : √(2 * l k / (A * s k)) * (A * s k) = √A * lilBoundary (s k) := by
      rw [lilBoundary, ← Real.sqrt_mul hA0.le]
      nth_rewrite 2 [← Real.sqrt_sq (show 0 ≤ A * s k by positivity)]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      change 2 * l k / (A * s k) * (A * s k) ^ 2 = A * (2 * s k * l k)
      field_simp
    rw [hr]
    simp only
    rw [mul_assoc, h7]
  have h7 : (1 - 2 * d) * √A * lilBoundary (s k) ≤ S k (N k) ω := by
    refine le_trans ?_ h5
    have h8 : 0 ≤ √A * lilBoundary (s k) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc _ = (1 - 2 * d) * (√A * lilBoundary (s k)) := by ring
      _ ≤ κ * ((1 - η) * (1 - 4 * η)) * (√A * lilBoundary (s k)) := by gcongr
      _ = (1 - η) * (1 - 4 * η) * (κ * (√A * lilBoundary (s k))) := by ring
      _ = _ := by rw [← h6]; ring
  filter_upwards [eventually_ge_atTop (N k)] with n hn
  refine h7.trans (le_of_eq ?_)
  rw [polyWindowSum, ← Finset.sum_range_add_sum_Ico _ hn]
  have h8 : ∑ j ∈ Finset.Ico (N k) n, polyWindowWeight p (1 / R) 1
      (cumulativeClock (q · ω) (j + 1) / (R : ℝ) ^ k) * X j ω = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have h9 : s k < cumulativeClock (q · ω) (j + 1) := hNk.trans_le (monotone_cumulativeClock hreg.nonneg
      ((Finset.mem_Ico.1 hj).1.trans j.le_succ))
    rw [polyWindowWeight, ite_eq_right (fun h' => absurd ((div_le_one hsk).1 h'.2) (not_le.2 h9)),
      zero_mul]
  rw [h8, add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [hcv]

/-- **Lower bound for window sums.** Along the scales `R ^ k`, the window sums over `(1 / R, 1]`
come close to `(∫_{1/R}^1 p²)^{1/2} √(2 s log log s)` infinitely often. -/
theorem ae_frequently_le_polyWindowSum [IsProbabilityMeasure μ] (p : ℝ[X]) {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, IsLilRegular (X · ω) (q · ω) (B · ω) → ∃ᶠ k : ℕ in atTop, ∀ᶠ n in atTop,
      (√(∫ t in (1 / R : ℝ)..1, p.eval t ^ 2) - ε) * lilBoundary ((R : ℝ) ^ k) ≤
        polyWindowSum p (1 / R) 1 ((R : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n := by
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hRi1 : (1 : ℝ) / R ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set A := ∫ t in (1 / R : ℝ)..1, p.eval t ^ 2 with hA
  rcases le_or_gt (√A) (ε / 3) with h1 | h1
  · have h2 := h.ae_eventually_polyWindowSum_le (-p) (a := 1 / R) (c := 1) (ρ := R) (ε := ε / 3)
      (by positivity) hRi1 (by linarith) (by positivity)
    filter_upwards [h2] with ω h2 hreg
    refine ((h2 hreg).mono fun k hk => Eventually.of_forall fun n => ?_).frequently
    have h3 := hk n
    have e1 : polyWindowSum (-p) (1 / R) 1 ((R : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n =
        -polyWindowSum p (1 / R) 1 ((R : ℝ) ^ k) (cumulativeClock (q · ω)) (X · ω) n := by
      rw [polyWindowSum, polyWindowSum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [polyWindowWeight, eval_neg]
      split_ifs <;> ring
    simp only [eval_neg, neg_sq] at h3
    rw [e1, ← hA] at h3
    have h4 : (√A - ε) * lilBoundary ((R : ℝ) ^ k) ≤
        -((√A + ε / 3) * lilBoundary ((R : ℝ) ^ k)) := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    linarith
  · have hA1 : 0 < √A := by linarith
    have hA0 : 0 < A := Real.sqrt_pos.1 hA1
    have hd : 0 < min (1 / 2) (ε / (2 * √A)) := lt_min (by norm_num) (by positivity)
    filter_upwards [h.ae_frequently_le_polyWindowSum_aux p hR hA hA0 hd (min_le_left _ _)]
      with ω h2 hreg
    refine (h2 hreg).mono fun k hk => hk.mono fun n hn => le_trans ?_ hn
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h3 : min (1 / 2) (ε / (2 * √A)) * (2 * √A) ≤ ε := by
      calc _ ≤ ε / (2 * √A) * (2 * √A) := by gcongr; exact min_le_right _ _
        _ = ε := by field_simp
    linarith

end IsDominatedMartingaleDifference

end MartingaleLimit
