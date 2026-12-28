/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.ClockCloseness

/-!
# Self-normalized functional limit theorems for one martingale

This file states the results of Hall and Heyde (1980), Section 4.2, for one square-integrable
martingale `S n = ∑_{j < n} X j` with `U n ^ 2 = ∑_{j < n} X j ^ 2` and a deterministic norming `s n`. Hall
and Heyde take `s n ^ 2 = E[U n ^ 2]`. Convergence is stable relative to the full σ-field.

## Main results

* `stableTendsto_selfNormalizedPath_martingale`: the interpolation `ξ n` of the points
  `(U i ^ 2 / U n ^ 2, S i / U n)` converges to a Brownian motion (Theorem 4.1).
* `tendsto_measure_dist_reclockedPath_martingale`: the interpolation of `(s i ^ 2 / s n ^ 2, S i / U n)`
  is uniformly close to `ξ n` in probability (Theorem 4.2, with convergence in probability of
  `U n ^ 2 / s n ^ 2` in place of almost sure convergence).
* `stableTendsto_reclockedPath_martingale`: so it converges to a Brownian motion, too.
* `tendsto_measure_dist_reclockedPath_of_variance`, `stableTendsto_reclockedPath_of_variance`: the same
  for `s n ^ 2 = E[S n ^ 2]`, with no assumption on `s n`.
* `tendsto_measure_dist_selfNormalizedPath_compensator`: for arrays, the paths normalized by the sums
  of squares and by the conditional variances are uniformly close in probability (Theorem 4.4, if the
  normalized conditional variance converges to a positive limit).

The closeness theorems take a Brownian motion as an argument, because their proofs use the
convergence of `ξ n` and Mathlib has no construction of a Brownian motion yet.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

/-- The path does not change if the martingale is scaled by `c > 0`. -/
theorem selfNormalizedPath_scale (a x : ℕ → ℝ) (K : ℕ) {c : ℝ} (hc : 0 < c) :
    selfNormalizedPath (fun i => c ^ 2 * a i) (fun j => c * x j) K = selfNormalizedPath a x K := by
  ext t
  have h : clockedSum (fun i => c ^ 2 * a i) (fun j => c * x j) K (t * (c ^ 2 * a K)) =
      c * clockedSum a x K (t * a K) := by
    unfold clockedSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ((t : ℝ) * (c ^ 2 * a K) - c ^ 2 * a j) / (c ^ 2 * a (j + 1) - c ^ 2 * a j) =
        (t * a K - a j) / (a (j + 1) - a j) := by
      rw [← mul_sub, show (t : ℝ) * (c ^ 2 * a K) - c ^ 2 * a j = c ^ 2 * (t * a K - a j) by ring,
        mul_div_mul_left _ _ (by positivity)]
    rw [e]; simp only [smul_eq_mul]; ring
  rw [selfNormalizedPath_apply, selfNormalizedPath_apply, h, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq hc.le]
  simp only [smul_eq_mul]
  field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- **Hall and Heyde (1980), Theorem 4.1**, with stable convergence: one martingale, the Lindeberg
condition (4.1), and `U n ^ 2 / s n ^ 2 → Q > 0` in probability. The book has `s n ^ 2 = E[U n ^ 2]`,
but the proof works for any deterministic `s n`, eventually positive. -/
theorem stableTendsto_selfNormalizedPath_martingale
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {s : ℕ → ℝ} (hpos : ∀ᶠ n in atTop, 0 < s n)
    (hL : ∀ ε > 0, Tendsto (fun n => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
      ∫ ω, {ω | ε * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => selfNormalizedPath
      (fun i => ∑ j ∈ Finset.range i, X j ω ^ 2) (fun j => X j ω) n) atTop
      (Kernel.const Ω (brownianPathLaw P hWc)) := by
  set Y : ℕ → ℕ → Ω → ℝ := fun n j ω => (s n)⁻¹ * X j ω with hY
  have hYs : ∀ n ω k, ∑ j ∈ Finset.range k, Y n j ω ^ 2 =
      (s n)⁻¹ ^ 2 * ∑ j ∈ Finset.range k, X j ω ^ 2 := fun n ω k => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_pow _ _ _
  have hYm : ∀ n j, StronglyMeasurable[ℱ (j + 1)] (Y n j) := fun n j => (hXm j).const_mul _
  have hY2 : ∀ n j, MemLp (Y n j) 2 μ := fun n j => (hX j).const_mul _
  have hYmd : ∀ n j, μ[Y n j | ℱ j] =ᵐ[μ] 0 := fun n j => by
    have e : Y n j = (s n)⁻¹ • X j := by funext ω; simp [hY]
    rw [e]; refine (condExp_smul _ _ _).trans ?_
    filter_upwards [hmd j] with ω h; simp [h]
  have hYL : CondLindeberg Y (fun _ => ℱ) (fun n => n) μ atTop := by
    intro δ hδ
    set R : ℕ → ℕ → Ω → ℝ := fun n j => {ω | δ < |Y n j ω|}.indicator fun ω => Y n j ω ^ 2 with hR
    have hRi : ∀ n j, Integrable (R n j) μ := fun n j => integrable_indicator_sq (hY2 n j) δ
    have hR0 : ∀ n j ω, 0 ≤ R n j ω := fun n j ω => indicator_nonneg (fun _ _ => sq_nonneg _) _
    have hCi : ∀ n, Integrable (compensator (R n) ℱ μ n) μ := fun n =>
      integrable_finsetSum _ fun j _ => integrable_condExp
    have hC0 : ∀ n, 0 ≤ᵐ[μ] compensator (R n) ℱ μ n := fun n => by
      filter_upwards [ae_all_iff.2 fun j => condExp_nonneg (μ := μ) (m := ℱ j)
        (ae_of_all _ (hR0 n j))] with ω h
      exact Finset.sum_nonneg fun j _ => h j
    have hI : ∀ᶠ n in atTop, ∫ ω, compensator (R n) ℱ μ n ω ∂μ = (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
        ∫ ω, {ω | δ * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ := by
      filter_upwards [hpos] with n hn
      unfold compensator
      rw [integral_finsetSum _ fun j _ => integrable_condExp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_condExp (ℱ.le j), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have e : δ < |Y n j ω| ↔ δ * s n < |X j ω| := by
        simp only [hY, abs_mul, abs_inv, abs_of_pos hn]
        rw [← div_eq_inv_mul, lt_div_iff₀ hn]
      by_cases h : δ < |Y n j ω|
      · simp only [hR]
        rw [indicator_of_mem (s := {ω | δ < |Y n j ω|}) h,
          indicator_of_mem (s := {ω | δ * s n < |X j ω|}) (e.1 h)]
        simp only [hY]; rw [mul_pow, inv_pow]
      · simp only [hR]
        rw [indicator_of_notMem (s := {ω | δ < |Y n j ω|}) h,
          indicator_of_notMem (s := {ω | δ * s n < |X j ω|}) (fun h' => h (e.2 h')), mul_zero]
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
    have h1 : ∀ n, eLpNorm (compensator (R n) ℱ μ n - 0) 1 μ =
        ENNReal.ofReal (∫ ω, compensator (R n) ℱ μ n ω ∂μ) := fun n => by
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hCi n).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hCi n)]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hC0 n] with ω h using Real.norm_of_nonneg h
    refine Tendsto.congr (fun n => (h1 n).symm) ?_
    have h2 := ENNReal.tendsto_ofReal ((hL δ hδ).congr' (hI.mono fun n h => h.symm))
    simpa using h2
  have key := stableTendsto_selfNormalizedPath_sum_sq_of_nested (μ := μ) (ℱ := fun _ => ℱ)
    (K := fun n => n) (X := Y) (fun _ _ => le_rfl) hYm (fun n j => (hY2 n j).integrable one_le_two)
    hYmd (hYL.condLindebergL1 hY2) hQ0 (hQ.congr' (Eventually.of_forall fun n =>
      ae_of_all _ fun ω => by simp only [hYs, inv_pow]) (ae_of_all _ fun _ => rfl)) hW hWm hWc
  refine key.congr_ae ?_
  filter_upwards [hpos] with n hn
  refine ae_of_all _ fun ω => ?_
  simp only [hYs]
  exact selfNormalizedPath_scale _ _ _ (inv_pos.2 hn)

/-- Off a set of small probability, the deterministic time change `m n → ∞` of a clock with
`U n / b n → Q > 0` follows the ratio of the deterministic clocks. -/
theorem tendsto_measure_ratio_of_tendstoInMeasure {U : ℕ → Ω → ℝ} {b : ℕ → ℝ} {Q : Ω → ℝ}
    (hb : ∀ᶠ n in atTop, 0 < b n) (hUm : ∀ n, AEMeasurable (U n) μ)
    (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω) (hQ : TendstoInMeasure μ (fun n ω => (b n)⁻¹ * U n ω) atTop Q)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hbm : ∀ n, b (m n) ≤ b n) {t : ℝ}
    (hr : Tendsto (fun n => b (m n) / b n) atTop (𝓝 t)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε ≤ |U (m n) ω / U n ω - t|}) atTop (𝓝 0) := by
  have hQm : AEMeasurable Q μ := hQ.aemeasurable fun n => (hUm n).const_mul _
  refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨c, hc, h1⟩ := exists_measure_lt_le hQm hQ0 hQ hη2
  have h2 : TendstoInMeasure μ (fun n ω => (b (m n))⁻¹ * U (m n) ω - (b n)⁻¹ * U n ω) atTop
      (fun ω => Q ω - Q ω) := by
    have h3 : TendstoInMeasure μ (fun n ω => (b (m n))⁻¹ * U (m n) ω) atTop Q := fun δ hδ =>
      (hQ δ hδ).comp hm
    exact h3.sub hQ
  rw [tendstoInMeasure_iff_norm] at h2
  have h4 := ENNReal.tendsto_nhds_zero.1 (h2 (ε / 2 * c) (by positivity)) _ hη2
  have h5 : ∀ᶠ n in atTop, |b (m n) / b n - t| < ε / 2 := by
    have := (Metric.tendsto_nhds.1 hr) (ε / 2) (half_pos hε)
    simpa [Real.dist_eq] using this
  filter_upwards [h1, h4, h5, hb, hm.eventually hb] with n h1 h4 h5 hbn hbmn
  refine (measure_mono fun ω hω => ?_).trans ((measure_union_le {ω | (b n)⁻¹ * U n ω < c}
    {ω | ε / 2 * c ≤ ‖(b (m n))⁻¹ * U (m n) ω - (b n)⁻¹ * U n ω - (Q ω - Q ω)‖}).trans
      ((add_le_add h1 h4).trans_eq (ENNReal.add_halves η)))
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_le, sub_self, sub_zero,
    Real.norm_eq_abs] at hcon
  obtain ⟨c1, c2⟩ := hcon
  set v := (b n)⁻¹ * U n ω with hv
  set w := (b (m n))⁻¹ * U (m n) ω with hw
  have hv0 : 0 < v := hc.trans_le c1
  have e1 : U n ω = b n * v := by rw [hv]; field_simp
  have e2 : U (m n) ω = b (m n) * w := by rw [hw]; field_simp
  refine absurd (show ε ≤ |U (m n) ω / U n ω - t| from hω) (not_le.2 ?_)
  rw [e1, e2]
  have e3 : b (m n) * w / (b n * v) - t = b (m n) / b n * ((w - v) / v) + (b (m n) / b n - t) := by
    field_simp; ring
  rw [e3]
  have h6 : |(w - v) / v| < ε / 2 := by
    rw [abs_div, abs_of_pos hv0, div_lt_iff₀ hv0]
    exact c2.trans_le (by gcongr)
  have h7 : |b (m n) / b n| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact (div_le_one hbn).2 (hbm n)
  calc _ ≤ |b (m n) / b n * ((w - v) / v)| + |b (m n) / b n - t| := abs_add_le _ _
    _ < 1 * (ε / 2) + ε / 2 := by
        rw [abs_mul]
        refine add_lt_add_of_le_of_lt (mul_le_mul h7 h6.le (abs_nonneg _) zero_le_one) h5
    _ = ε := by ring

section Norming

variable {X : ℕ → Ω → ℝ} {s : ℕ → ℝ} {Q : Ω → ℝ}

/-- If the sums of squares divided by `s n ^ 2` have a positive limit, then `s n` is positive in the end. -/
theorem eventually_norming_pos (hs : Monotone s) (hs0 : s 0 = 0) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q) :
    ∀ᶠ n in atTop, 0 < s n := by
  by_contra hc
  have h0 : ∀ n, s n = 0 := fun n => by
    refine le_antisymm (not_lt.1 fun h => hc ?_) (hs0 ▸ hs (Nat.zero_le n))
    filter_upwards [eventually_ge_atTop n] with m hm using h.trans_le (hs hm)
  obtain ⟨ns, -, h⟩ := hQ.exists_seq_tendsto_ae
  obtain ⟨ω, h1, h2⟩ := (h.and hQ0).exists
  simp only [h0] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero, zero_mul] at h1
  exact h2.ne (tendsto_nhds_unique tendsto_const_nhds h1)

/-- If the sums of squares divided by `s n ^ 2` have a positive limit, the Lindeberg condition implies that
`s n → ∞`. -/
theorem tendsto_norming_atTop (hX : ∀ j, MemLp (X j) 2 μ) (hs : Monotone s) (hs0 : s 0 = 0)
    (hL : ∀ ε > 0, Tendsto (fun n => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
      ∫ ω, {ω | ε * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q) :
    Tendsto s atTop atTop := by
  have hpos := eventually_norming_pos hs hs0 hQ0 hQ
  rcases tendsto_atTop_of_monotone hs with h | ⟨L, hsL⟩
  · exact h
  exfalso
  have hle : ∀ n, s n ≤ L := hs.ge_of_tendsto hsL
  obtain ⟨N, hN⟩ := hpos.exists
  have hL0 : 0 < L := hN.trans_le (hle N)
  have hind : ∀ j (c : ℝ), Integrable ({ω | c < |X j ω|}.indicator fun ω => X j ω ^ 2) μ :=
    fun j c => integrable_indicator_sq (hX j) c
  have hz : ∀ j, ∀ᵐ ω ∂μ, X j ω = 0 := fun j => by
    have h1 : ∀ k : ℕ, ∀ᵐ ω ∂μ, |X j ω| ≤ 1 / ((k : ℝ) + 1) * L := fun k => by
      have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      set I := ∫ ω, {ω | 1 / ((k : ℝ) + 1) * L < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ
      have h0 : 0 ≤ᵐ[μ] {ω | 1 / ((k : ℝ) + 1) * L < |X j ω|}.indicator (fun ω => X j ω ^ 2) :=
        ae_of_all _ fun ω => indicator_nonneg (fun _ _ => sq_nonneg _) _
      have h2 : Tendsto (fun n => (s n ^ 2)⁻¹ * I) atTop (𝓝 ((L ^ 2)⁻¹ * I)) :=
        ((hsL.pow 2).inv₀ (by positivity)).mul_const _
      have h3 : (L ^ 2)⁻¹ * I ≤ 0 := by
        refine le_of_tendsto_of_tendsto h2 (hL _ hk) ?_
        filter_upwards [eventually_gt_atTop j] with n hn
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∫ ω, {ω | 1 / ((k : ℝ) + 1) * s n <
          |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) (fun i _ => integral_nonneg fun ω =>
          indicator_nonneg (fun _ _ => sq_nonneg _) _) (Finset.mem_range.2 hn))
        refine integral_mono (hind _ _) (hind _ _) fun ω => ?_
        refine indicator_le_indicator_of_subset (fun ω h => ?_) (fun _ => sq_nonneg _) ω
        exact (mul_le_mul_of_nonneg_left (hle n) hk.le).trans_lt h
      have h4 : I = 0 := le_antisymm (by
        by_contra hI; push Not at hI
        exact absurd h3 (not_le.2 (mul_pos (by positivity) hI))) (integral_nonneg_of_ae h0)
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae h0 (hind _ _)).1 h4] with ω hω
      by_contra hc; push Not at hc
      rw [indicator_of_mem (s := {ω | 1 / ((k : ℝ) + 1) * L < |X j ω|}) hc] at hω
      have : X j ω = 0 := by simpa using hω
      rw [this, abs_zero] at hc
      exact absurd hc (not_lt.2 (by positivity))
    filter_upwards [ae_all_iff.2 h1] with ω hω
    have h5 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) * L) atTop (𝓝 (0 * L)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const L
    rw [zero_mul] at h5
    exact abs_nonpos_iff.1 (ge_of_tendsto' h5 hω)
  obtain ⟨ns, -, h⟩ := hQ.exists_seq_tendsto_ae
  obtain ⟨ω, h1, h2, h3⟩ := (h.and (hQ0.and (ae_all_iff.2 hz))).exists
  simp only [h3] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero] at h1
  exact h2.ne (tendsto_nhds_unique tendsto_const_nhds h1)

/-- If the sums of squares divided by `s n ^ 2` have a positive limit, the Lindeberg condition implies that
`s (n + 1) / s n → 1`. -/
theorem tendsto_norming_succ_div (hX : ∀ j, MemLp (X j) 2 μ) (hs : Monotone s) (hs0 : s 0 = 0)
    (hL : ∀ ε > 0, Tendsto (fun n => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
      ∫ ω, {ω | ε * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q) :
    Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 1) := by
  have hpos := eventually_norming_pos hs hs0 hQ0 hQ
  -- the last step is negligible
  have hr : TendstoInMeasure μ (fun n ω => X n ω / s (n + 1)) atTop 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have h1 := ((hL (ε / 2) (by positivity)).comp (tendsto_add_atTop_nat 1)).const_mul ((ε / 2) ^ 2)⁻¹
    rw [mul_zero] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hpos] with n hn
    set c := ε / 2 * s (n + 1) with hc
    have hc0 : 0 < c := by positivity
    set g := {ω | c < |X n ω|}.indicator (fun ω => X n ω ^ 2) with hg
    have hgi : Integrable g μ := integrable_indicator_sq (hX n) c
    have hg0 : 0 ≤ᵐ[μ] g := ae_of_all _ fun ω => indicator_nonneg (fun _ _ => sq_nonneg _) _
    have h3 : {ω | ε ≤ ‖X n ω / s (n + 1) - (0 : Ω → ℝ) ω‖} ⊆ {ω | c ^ 2 ≤ g ω} := fun ω h => by
      simp only [mem_ofPred_eq, Pi.zero_apply, sub_zero, norm_div, Real.norm_eq_abs, abs_of_pos hn] at h
      rw [le_div_iff₀ hn] at h
      have h' : c < |X n ω| := by rw [hc]; nlinarith
      simp only [mem_ofPred_eq, hg]
      rw [indicator_of_mem (s := {ω | c < |X n ω|}) h', ← sq_abs (X n ω)]
      exact pow_le_pow_left₀ hc0.le h'.le 2
    refine (measure_mono h3).trans ?_
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 := mul_meas_ge_le_integral_of_nonneg hg0 hgi (c ^ 2)
    have h5 : ∫ ω, g ω ∂μ ≤ ∑ j ∈ Finset.range (n + 1),
        ∫ ω, {ω | ε / 2 * s (n + 1) < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ :=
      Finset.single_le_sum (f := fun j => ∫ ω, {ω | ε / 2 * s (n + 1) < |X j ω|}.indicator
        (fun ω => X j ω ^ 2) ω ∂μ) (fun i _ => integral_nonneg fun ω =>
        indicator_nonneg (fun _ _ => sq_nonneg _) _) (Finset.self_mem_range_succ n)
    simp only [Function.comp_apply]
    rw [← mul_assoc, ← mul_inv, ← mul_pow, ← hc, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact h4.trans h5
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨a, ha, h1⟩ := (hQ.comp hns).exists_seq_tendsto_ae
  obtain ⟨b, hb, h2⟩ := ((hQ.comp (tendsto_add_atTop_nat 1)).comp (hns.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨c, hc, h3⟩ := (hr.comp ((hns.comp ha.tendsto_atTop).comp hb.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨fun n => a (b (c n)), ?_⟩
  obtain ⟨ω, h1, h2, h3, h4⟩ := (h1.and (h2.and (h3.and hQ0))).exists
  have h1 := (h1.comp hb.tendsto_atTop).comp hc.tendsto_atTop
  have h2 := h2.comp hc.tendsto_atTop
  have hm : Tendsto (fun n => ns (a (b (c n)))) atTop atTop :=
    ((hns.comp ha.tendsto_atTop).comp hb.tendsto_atTop).comp hc.tendsto_atTop
  have h5 := (((h2.sub (h3.pow 2)).div h1 h4.ne').inv₀ (by simp [h4.ne'])).sqrt
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_self h4.ne',
    inv_one, Real.sqrt_one] at h5
  refine h5.congr' ?_
  filter_upwards [hm.eventually hpos, h1.eventually (lt_mem_nhds h4)] with n hn hV
  simp only [Function.comp_apply] at hV ⊢
  set m := ns (a (b (c n)))
  have hn1 : 0 < s (m + 1) := hn.trans_le (hs m.le_succ)
  set U := ∑ j ∈ Finset.range m, X j ω ^ 2 with hU
  have hU0 : U ≠ 0 := fun h => by rw [h, mul_zero] at hV; exact hV.ne rfl
  have e : ((s (m + 1) ^ 2)⁻¹ * ∑ j ∈ Finset.range (m + 1), X j ω ^ 2 - (X m ω / s (m + 1)) ^ 2) /
      ((s m ^ 2)⁻¹ * U) = ((s (m + 1) / s m) ^ 2)⁻¹ := by
    rw [Finset.sum_range_succ, ← hU]; field_simp; ring
  refine (congrArg (fun z => √(z⁻¹)) e).trans ?_
  simp only [inv_inv]
  exact Real.sqrt_sq (by positivity)

omit [IsProbabilityMeasure μ] in
/-- The standard deviations of the partial sums as norming constants. -/
theorem norming_of_variance (hX : ∀ j, MemLp (X j) 2 μ)
    (hs : ∀ n, s n = √(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂μ)) :
    Monotone s ∧ s 0 = 0 ∧ ∀ j, s j = s (j + 1) → X j =ᵐ[μ] 0 := by
  have h0 : ∀ j, 0 ≤ ∫ ω, X j ω ^ 2 ∂μ := fun j => integral_nonneg fun _ => sq_nonneg _
  refine ⟨monotone_nat_of_le_succ fun n => ?_, by rw [hs]; simp, fun j hj => ?_⟩
  · rw [hs, hs, Finset.sum_range_succ]; exact Real.sqrt_le_sqrt (by linarith [h0 n])
  have h1 := congrArg (· ^ 2) hj
  simp only [hs] at h1
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => h0 i), Real.sq_sqrt (Finset.sum_nonneg fun i _ => h0 i),
    Finset.sum_range_succ] at h1
  have h2 : ∫ ω, X j ω ^ 2 ∂μ = 0 := by linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hX j).integrable_sq).1 h2] with ω h
  simpa using h

end Norming

/-- **Hall and Heyde (1980), Theorem 4.2**: a deterministic clock with a random norming. In the setting
of `stableTendsto_selfNormalizedPath_martingale`, let `s n` be nondecreasing with `s 0 = 0`. The other
assumptions imply `s n → ∞` and `s (n + 1) / s n → 1`. Then the interpolations of the points `(s i ^ 2 / s n ^ 2, S i / U n)` and
`(U i ^ 2 / U n ^ 2, S i / U n)` are uniformly close in probability. -/
theorem tendsto_measure_dist_reclockedPath_martingale
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {s : ℕ → ℝ} (hs : Monotone s) (hs0 : s 0 = 0)
    (hsX : ∀ j, s j = s (j + 1) → X j =ᵐ[μ] 0)
    (hL : ∀ ε > 0, Tendsto (fun n => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
      ∫ ω, {ω | ε * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε ≤ dist
      (reclockedPath (fun i => ∑ j ∈ Finset.range i, X j ω ^ 2) (fun i => s i ^ 2)
        (fun j => X j ω) n)
      (selfNormalizedPath (fun i => ∑ j ∈ Finset.range i, X j ω ^ 2) (fun j => X j ω) n)})
      atTop (𝓝 0) := by
  have hstop := tendsto_norming_atTop hX hs hs0 hL hQ0 hQ
  have hstep := tendsto_norming_succ_div hX hs hs0 hL hQ0 hQ
  classical
  have hpos : ∀ᶠ n in atTop, 0 < s n := hstop.eventually_gt_atTop 0
  have hs1 : ∀ n, 0 ≤ s n := fun n => hs0.ge.trans (hs (Nat.zero_le n))
  set b : ℕ → ℝ := fun i => s i ^ 2 with hbdef
  have hb : Monotone b := fun i j h => pow_le_pow_left₀ (hs1 i) (hs h) 2
  have hb0 : b 0 = 0 := by simp [hbdef, hs0]
  have hbtop : Tendsto b atTop atTop := (tendsto_pow_atTop two_ne_zero).comp hstop
  have hbpos : ∀ᶠ n in atTop, 0 < b n := hbtop.eventually_gt_atTop 0
  have hbstep : Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 1) := by
    simpa [hbdef, div_pow] using hstep.pow 2
  set U : ℕ → Ω → ℝ := fun i ω => ∑ j ∈ Finset.range i, X j ω ^ 2 with hU
  have hUmono : ∀ ω, Monotone fun i => U i ω := fun ω => sum_range_mono_of_nonneg fun j => sq_nonneg _
  have hU0 : ∀ ω, U 0 ω = 0 := fun ω => by simp [hU]
  have hXs : ∀ j, Measurable (X j) := fun j => ((hXm j).mono (ℱ.le _)).measurable
  have hUm : ∀ n, Measurable (U n) := fun n => Finset.measurable_fun_sum _ fun j _ => (hXs j).pow_const 2
  have hQm : AEMeasurable Q μ := hQ.aemeasurable fun n => ((hUm n).const_mul _).aemeasurable
  have hbX : ∀ᵐ ω ∂μ, ∀ j, b j = b (j + 1) → X j ω = 0 := ae_all_iff.2 fun j => by
    by_cases h : b j = b (j + 1)
    · have h1 : s j = s (j + 1) := (pow_left_inj₀ (hs1 _) (hs1 _) two_ne_zero).1 h
      exact (hsX j h1).mono fun ω hω _ => hω
    · exact ae_of_all _ fun ω h' => absurd h' h
  have hUpos : Tendsto (fun n => μ {ω | U n ω ≤ 0}) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun η hη => ?_
    obtain ⟨c, hc, h1⟩ := exists_measure_lt_le hQm hQ0 hQ hη
    filter_upwards [h1, hbpos] with n h1 hbn
    refine (measure_mono fun ω hω => ?_).trans h1
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hbn.le)
      (show U n ω ≤ 0 from hω)) hc
  -- the deterministic time change
  let m : ℕ → ℝ → ℕ := fun n t => Nat.findGreatest (fun j => b j ≤ t * b n) n
  have hmn : ∀ n t, m n t ≤ n := fun n t => Nat.findGreatest_le _
  have hmb : ∀ n t, 0 ≤ t → b (m n t) ≤ t * b n := fun n t ht =>
    Nat.findGreatest_spec (P := fun j => b j ≤ t * b n) (Nat.zero_le _)
      (by rw [hb0]; exact mul_nonneg ht (sq_nonneg _))
  have hmi : ∀ n t, ∀ i ≤ n, b i ≤ t * b n → i ≤ m n t := fun n t i hi h => Nat.le_findGreatest hi h
  have hclock : ∀ t : unitInterval, ∀ δ > 0, Tendsto (fun n => μ {ω | δ ≤
      |U (m n t) ω / U n ω - t|}) atTop (𝓝 0) := fun t δ hδ => by
    rcases t.2.1.eq_or_lt with ht | ht
    · -- at time zero
      refine tendsto_const_nhds.congr fun n => ?_
      symm
      rw [← ht]
      have h1 : b (m n 0) = 0 := le_antisymm (by simpa using hmb n 0 le_rfl) (sq_nonneg _)
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hbX)
      change ¬ ∀ j, _
      intro hcon
      have h2 : U (m n 0) ω = 0 := Finset.sum_eq_zero fun j hj => by
        have hj := Finset.mem_range.1 hj
        have h3 : ∀ i ≤ m n 0, b i = 0 := fun i hi => le_antisymm ((hb hi).trans h1.le) (sq_nonneg _)
        rw [hcon j (by rw [h3 j hj.le, h3 (j + 1) hj])]; simp
      have h4 : δ ≤ |U (m n 0) ω / U n ω - 0| := hω
      rw [h2, zero_div, sub_zero, abs_zero] at h4
      exact absurd h4 (not_le.2 hδ)
    · have hmtop : Tendsto (fun n => m n t) atTop atTop := by
        refine tendsto_atTop.2 fun J => ?_
        filter_upwards [(hbtop.const_mul_atTop ht).eventually_ge_atTop (b J), eventually_ge_atTop J]
          with n h1 h2 using hmi n t J h2 h1
      have hr : Tendsto (fun n => b (m n t) / b n) atTop (𝓝 t) := by
        have h1 : Tendsto (fun n => (t : ℝ) * min 1 (b (m n t) / b (m n t + 1))) atTop (𝓝 t) := by
          have h2 : Tendsto (fun k => b k / b (k + 1)) atTop (𝓝 1) := by
            simpa using hbstep.inv₀ one_ne_zero
          have h3 := (tendsto_const_nhds (x := (1 : ℝ))).min (h2.comp hmtop)
          simpa using h3.const_mul (t : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
        · filter_upwards [hbpos] with n hbn
          rcases (hmn n t).eq_or_lt with h2 | h2
          · rw [h2, div_self hbn.ne']
            exact (mul_le_of_le_one_right t.2.1 (min_le_left _ _)).trans t.2.2
          · have h3 : (t : ℝ) * b n < b (m n t + 1) := by
              by_contra h4
              exact absurd (hmi n t _ h2 (not_lt.1 h4)) (by omega)
            have h5 : 0 < b (m n t + 1) := (mul_pos ht hbn).trans h3
            rw [le_div_iff₀ hbn]
            calc (t : ℝ) * min 1 (b (m n t) / b (m n t + 1)) * b n
                ≤ t * (b (m n t) / b (m n t + 1)) * b n := by gcongr; exact min_le_right _ _
              _ = (t * b n) / b (m n t + 1) * b (m n t) := by ring
              _ ≤ 1 * b (m n t) := by
                  refine mul_le_mul_of_nonneg_right ((div_le_one h5).2 h3.le) (sq_nonneg _)
              _ = _ := one_mul _
        · filter_upwards [hbpos] with n hbn
          exact (div_le_iff₀ hbn).2 (hmb n t t.2.1)
      exact tendsto_measure_ratio_of_tendstoInMeasure hbpos (fun n => (hUm n).aemeasurable) hQ0 hQ hmtop
        (fun n => hb (hmn n t)) hr hδ
  have hAB := fun δ (hδ : (0 : ℝ) < δ) => tendsto_measure_clock_of_deterministic (μ := μ) (l := atTop)
    (A := fun _ => U) (K := fun n => n) (fun _ => hUmono) (fun _ => hU0) (b := fun _ => b) (fun _ => hb)
    (fun _ => hb0) hbpos hUpos (m := m) hmb hmi hclock hδ
  have hE := (stableTendsto_selfNormalizedPath_martingale hXm hX hmd hpos hL hQ0 hQ hW hWm
    hWc).asympEquicontinuousInMeasure le_rfl
      (fun n => (measurable_selfNormalizedPath (fun j => hUm j) hXs n).aemeasurable)
  refine tendsto_measure_dist_clock (A := fun _ => U) (B := fun _ i _ => b i) (X := fun _ => X)
    (K := fun n => n) (fun _ => hUmono) (fun _ => hU0) (fun _ _ => hb) (fun _ _ => hb0)
    (fun _ => ae_of_all _ fun ω j _ h => ?_) (fun _ => hbX.mono fun ω h j _ => h j) ?_ hAB
    (fun δ hδ => ?_) hE hε
  · simp only [hU, Finset.sum_range_succ] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · refine hUpos.congr' ?_
    filter_upwards [hbpos] with n hbn
    simp [not_le.2 hbn]
  · -- the steps of the deterministic clock
    have h1 : ∀ᶠ j in atTop, b (j + 1) - b j ≤ δ / 2 * b j := by
      filter_upwards [(Metric.tendsto_nhds.1 hbstep) (δ / 2) (half_pos hδ), hbpos] with j hj hbj
      rw [Real.dist_eq, div_sub_one hbj.ne', abs_div, abs_of_pos hbj, div_lt_iff₀ hbj] at hj
      exact (le_abs_self _).trans hj.le
    obtain ⟨J, hJ⟩ := eventually_atTop.1 h1
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hbpos, (hbtop.const_mul_atTop (half_pos hδ)).eventually_ge_atTop (b J)]
      with n hbn hn
    symm
    refine measure_mono_null (t := ∅) (Eq.subset ?_) measure_empty
    refine eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨j, hj, h2⟩ := hω
    rw [← sub_div, le_div_iff₀ hbn] at h2
    have h3 : b (j + 1) - b j ≤ δ / 2 * b n := by
      rcases le_or_gt J j with h4 | h4
      · exact (hJ j h4).trans (by gcongr; exact hb hj.le)
      · have h5 : b (j + 1) ≤ b J := hb h4
        have h6 : 0 ≤ b j := sq_nonneg _
        linarith
    nlinarith [mul_pos hδ hbn]

/-- **Convergence with a deterministic clock and a random norming.** In the setting of
`tendsto_measure_dist_reclockedPath_martingale`, the interpolation of `(s i ^ 2 / s n ^ 2, S i / U n)`
converges stably, relative to the full σ-field, to a Brownian motion. -/
theorem stableTendsto_reclockedPath_martingale
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {s : ℕ → ℝ} (hs : Monotone s) (hs0 : s 0 = 0)
    (hsX : ∀ j, s j = s (j + 1) → X j =ᵐ[μ] 0)
    (hL : ∀ ε > 0, Tendsto (fun n => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
      ∫ ω, {ω | ε * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => reclockedPath (fun i => ∑ j ∈ Finset.range i, X j ω ^ 2)
      (fun i => s i ^ 2) (fun j => X j ω) n) atTop (Kernel.const Ω (brownianPathLaw P hWc)) := by
  have hXs : ∀ j, Measurable (X j) := fun j => ((hXm j).mono (ℱ.le _)).measurable
  have hUm : ∀ n, Measurable fun ω => ∑ j ∈ Finset.range n, X j ω ^ 2 := fun n =>
    Finset.measurable_fun_sum _ fun j _ => (hXs j).pow_const 2
  refine (stableTendsto_selfNormalizedPath_martingale hXm hX hmd 
    (eventually_norming_pos hs hs0 hQ0 hQ) hL hQ0 hQ hW hWm hWc).congr_of_sub le_rfl
      (fun n => (measurable_selfNormalizedPath hUm hXs n).aemeasurable)
      (fun n => (ContinuousMap.measurable_iff_eval.2 fun t => ?_).aemeasurable)
      (tendstoInMeasure_iff_norm.2 fun ε hε => by
        simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero, ← dist_eq_norm] using
          tendsto_measure_dist_reclockedPath_martingale hXm hX hmd hs hs0 hsX hL
            hQ0 hQ hW hWm hWc hε)
  change Measurable fun ω => (√(∑ j ∈ Finset.range n, X j ω ^ 2))⁻¹ *
    ∑ j ∈ Finset.range n, max 0 (min 1 ((t * s n ^ 2 - s j ^ 2) / (s (j + 1) ^ 2 - s j ^ 2))) * X j ω
  exact (hUm n).sqrt.inv.mul (Finset.measurable_fun_sum _ fun j _ => (hXs j).const_mul _)

/-- **Hall and Heyde (1980), Theorem 4.2**: `tendsto_measure_dist_reclockedPath_martingale` when `s n` is
the standard deviation of the `n`-th partial sum. Nothing else is assumed about `s n`. -/
theorem tendsto_measure_dist_reclockedPath_of_variance
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {s : ℕ → ℝ}
    (hs : ∀ n, s n = √(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂μ))
    (hL : ∀ ε > 0, Tendsto (fun n => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
      ∫ ω, {ω | ε * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε ≤ dist
      (reclockedPath (fun i => ∑ j ∈ Finset.range i, X j ω ^ 2) (fun i => s i ^ 2)
        (fun j => X j ω) n)
      (selfNormalizedPath (fun i => ∑ j ∈ Finset.range i, X j ω ^ 2) (fun j => X j ω) n)})
      atTop (𝓝 0) :=
  have h := norming_of_variance hX hs
  tendsto_measure_dist_reclockedPath_martingale hXm hX hmd h.1 h.2.1 h.2.2 hL hQ0 hQ hW hWm hWc hε

/-- `stableTendsto_reclockedPath_martingale` when `s n` is the standard deviation of the `n`-th partial
sum. -/
theorem stableTendsto_reclockedPath_of_variance
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {s : ℕ → ℝ}
    (hs : ∀ n, s n = √(∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂μ))
    (hL : ∀ ε > 0, Tendsto (fun n => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n,
      ∫ ω, {ω | ε * s n < |X j ω|}.indicator (fun ω => X j ω ^ 2) ω ∂μ) atTop (𝓝 0))
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => (s n ^ 2)⁻¹ * ∑ j ∈ Finset.range n, X j ω ^ 2) atTop Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => reclockedPath (fun i => ∑ j ∈ Finset.range i, X j ω ^ 2)
      (fun i => s i ^ 2) (fun j => X j ω) n) atTop (Kernel.const Ω (brownianPathLaw P hWc)) :=
  have h := norming_of_variance hX hs
  stableTendsto_reclockedPath_martingale hXm hX hmd h.1 h.2.1 h.2.2 hL hQ0 hQ hW hWm hWc

section Array

variable {ι : Type*} {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {X : ι → ℕ → Ω → ℝ} {K : ι → ℕ}

/-- **Self-normalization by the sums of squares and by the conditional variances agree.** Under the
conditional Lindeberg condition and `∑_{j < K n} E[X n j ^ 2 | ℱ n j] → Q > 0` in probability, the two
self-normalized paths are uniformly close in probability. Hall and Heyde (1980), Theorem 4.4, has this
for one martingale with tightness in place of the limit `Q`. -/
theorem tendsto_measure_dist_selfNormalizedPath_compensator [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ l)
    {Q : Ω → ℝ} (hQm : Measurable[limitSigmaAlgebra ℱ l] Q) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) l Q)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ε ≤ dist
      (selfNormalizedPath (fun i => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ i ω)
        (fun j => X n j ω) (K n))
      (selfNormalizedPath (fun i => ∑ j ∈ Finset.range i, X n j ω ^ 2) (fun j => X n j ω) (K n))})
      l (𝓝 0) := by
  have hQm' : AEMeasurable Q μ := (hQm.mono limitSigmaAlgebra_le le_rfl).aemeasurable
  have hL1 := hL.condLindebergL1 hX
  have hXi : ∀ n j, Integrable (X n j) μ := fun n j => (hX n j).integrable one_le_two
  have hQ' := hL.tendstoInMeasure_sum_sq hXm hX hQm' hQ
  obtain ⟨hc1, hc2⟩ := tendsto_condVar_clock hXm hX hL hQm' hQ
  have hae := fun n => ae_sum_max_condExp_eq (μ := μ) (ℱ := ℱ n) (X n)
  have hXs : ∀ n j, Measurable (X n j) := fun n j => ((hXm n j).mono ((ℱ n).le _)).measurable
  have hWmono : ∀ n ω, Monotone fun i => ∑ j ∈ Finset.range i,
      max 0 ((μ[fun ω => X n j ω ^ 2 | ℱ n j]) ω) := fun n ω =>
    sum_range_mono_of_nonneg fun j => le_max_left _ _
  have hstep : ∀ δ > 0, Tendsto (fun n => μ {ω | ∃ j < K n, δ ≤
      ∑ i ∈ Finset.range (j + 1), X n i ω ^ 2 - ∑ i ∈ Finset.range j, X n i ω ^ 2}) l (𝓝 0) :=
    fun δ hδ => by
    have h1 := (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).1
      (hL1.tendsto_max hXi (Real.sqrt_pos.2 (half_pos hδ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun n => measure_mono fun ω hω => ?_
    obtain ⟨j, hj, h2⟩ := hω
    refine ⟨j, hj, ?_⟩
    rw [Finset.sum_range_succ, add_sub_cancel_left] at h2
    rw [Real.norm_eq_abs]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  obtain ⟨g1, g2, g3, g4⟩ := tendsto_measure_clock_of_sub (μ := μ) (l := l) (K := K)
    (A := fun n i ω => ∑ j ∈ Finset.range i, X n j ω ^ 2)
    (B := fun n i ω => ∑ j ∈ Finset.range i, max 0 ((μ[fun ω => X n j ω ^ 2 | ℱ n j]) ω))
    hWmono (fun _ _ => by simp) hQm' hQ0 hQ' hc2 hstep
  have hE := (stableTendsto_selfNormalizedPath_sum_sq hXm hXi hmd hL1 hQm hQ0 hQ' hW hWm
    hWc).asympEquicontinuousInMeasure limitSigmaAlgebra_le (fun n => (measurable_selfNormalizedPath
      (fun j => Finset.measurable_fun_sum _ fun i _ => (hXs n i).pow_const 2) (hXs n) _).aemeasurable)
  have h := tendsto_measure_dist_selfNormalizedPath (μ := μ) (l := l) (K := K) (X := X)
    (A := fun n i ω => ∑ j ∈ Finset.range i, X n j ω ^ 2)
    (B := fun n i ω => ∑ j ∈ Finset.range i, max 0 ((μ[fun ω => X n j ω ^ 2 | ℱ n j]) ω))
    (fun n ω => sum_range_mono_of_nonneg fun j => sq_nonneg _) (fun _ _ => by simp) hWmono
    (fun _ _ => by simp) (fun n => ae_of_all _ fun ω j _ h => by
      rw [Finset.sum_range_succ] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)) hc1 g1 g2 g3 g4 hE hε
  refine h.congr fun n => measure_congr ?_
  filter_upwards [hae n] with ω hω
  simp only [hω]

end Array

end MartingaleLimit
