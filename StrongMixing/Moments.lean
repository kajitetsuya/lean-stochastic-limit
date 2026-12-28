/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.FukNagaev
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Moment inequalities of Rosenthal type under strong mixing

For `p > 1`, the moment of order `p` of the maximum of the partial sums is bounded by the `p / 2`-th power of
the variance term plus `n ∫ mixingLength ^ (p - 1) q ^ p`, where `q` bounds the quantile functions of the
variables. For independent variables the second term is the sum of the moments of order `p`
(Rio 2017, Theorem 6.3).

## Main results

* `lintegral_iSup_rpow_le_of_covariance`: the inequality with the sum of the absolute covariances.
* `sum_sum_ofReal_abs_covariance_le`: the bound for that sum by the mixing rates and the tails.
* `lintegral_iSup_rpow_le_of_mixing`: the inequality in terms of the mixing rates and the tails.
* `exists_forall_lintegral_iSup_rpow_le`: the order `n ^ (p / 2)`.
* `lintegral_mixingLength_rpow_ne_top`, `lintegral_mixingLength_mul_ne_top`: sufficient conditions on the mixing
  rates, for bounded variables and for variables with higher moments.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace StrongMixing

theorem lintegral_Ioo_rpow {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    ∫⁻ t in Ioo 0 b, ENNReal.ofReal (t ^ (s - 1)) = ENNReal.ofReal (b ^ s / s) := by
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (s - 1)) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have h2 : IntegrableOn (fun t : ℝ => t ^ (s - 1)) (Ioo 0 b) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 h1).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal h2 ((ae_restrict_mem measurableSet_Ioo).mono fun t ht =>
    Real.rpow_nonneg ht.1.le _), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
    integral_rpow (.inl (by linarith))]
  congr 1
  rw [sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]

theorem lintegral_Ici_rpow_neg_two {s : ℝ} (hs : 0 < s) :
    ∫⁻ t in Ici s, ENNReal.ofReal (t ^ (-2 : ℝ)) = ENNReal.ofReal s⁻¹ := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hs) ((ae_restrict_mem measurableSet_Ioi).mono fun t ht =>
      Real.rpow_nonneg (hs.trans ht).le _), integral_Ioi_rpow_of_lt (by norm_num) hs]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

/-- The layer cake integral up to a level, for an extended nonnegative level. -/
theorem lintegral_indicator_rpow_le {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (y : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | ENNReal.ofReal (t / c) < y}.indicator (fun t => ENNReal.ofReal (t ^ (p - 2))) t ≤
      ENNReal.ofReal (c ^ (p - 1) / (p - 1)) * y ^ (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  rcases eq_or_ne y ∞ with rfl | hy
  · rw [ENNReal.top_rpow_of_pos hp1, ENNReal.mul_top]
    · exact le_top
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hm : MeasurableSet {t : ℝ | ENNReal.ofReal (t / c) < y} := measurableSet_lt (by fun_prop) measurable_const
  have hY : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  rw [lintegral_indicator hm, Measure.restrict_restrict hm]
  have h1 : {t : ℝ | ENNReal.ofReal (t / c) < y} ∩ Ioi 0 ⊆ Ioo 0 (c * y.toReal) := fun t ht => by
    refine ⟨ht.2, ?_⟩
    have h2 : ENNReal.ofReal (t / c) < y := ht.1
    rw [ENNReal.ofReal_lt_iff_lt_toReal (div_nonneg (le_of_lt ht.2) hc.le) hy, div_lt_iff₀ hc, mul_comm] at h2
    exact h2
  refine (lintegral_mono_set h1).trans (le_of_eq ?_)
  have h3 := lintegral_Ioo_rpow hp1 (mul_nonneg hc.le hY)
  rw [show p - 1 - 1 = p - 2 by ring] at h3
  rw [h3, Real.mul_rpow hc.le hY, mul_div_right_comm, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg hY hp1.le, ENNReal.ofReal_toReal hy]

/-- The integral of the polynomial term. -/
theorem lintegral_rpow_mul_one_add_le {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 + t ^ 2 / s ^ 2) ^ (-((p + 1) / 2)) * t ^ (p - 1)) ≤
      ENNReal.ofReal ((p + 1) / p * s ^ p) := by
  have h1 : ∀ t : ℝ, 0 < t → (1 + t ^ 2 / s ^ 2) ^ (-((p + 1) / 2)) ≤ 1 := fun t _ =>
    Real.rpow_le_one_of_one_le_of_nonpos (by have : 0 ≤ t ^ 2 / s ^ 2 := by positivity
                                             linarith) (by linarith)
  have h2 : ∀ t : ℝ, 0 < t → (1 + t ^ 2 / s ^ 2) ^ (-((p + 1) / 2)) * t ^ (p - 1) ≤ s ^ (p + 1) * t ^ (-2 : ℝ) :=
    fun t ht => by
    have h3 : (1 + t ^ 2 / s ^ 2) ^ (-((p + 1) / 2)) ≤ (t / s) ^ (-(p + 1)) := by
      have h4 : (t / s) ^ (-(p + 1)) = ((t / s) ^ 2) ^ (-((p + 1) / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rw [h4]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_pow]; linarith) (by linarith)
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    rw [Real.div_rpow ht.le hs.le, Real.rpow_neg hs.le, div_inv_eq_mul, mul_right_comm, ← Real.rpow_add ht, mul_comm]
    congr 2; ring
  rw [← Ioo_union_Ici_eq_Ioi hs]
  refine (lintegral_union_le _ _ _).trans ?_
  have h5 : ∫⁻ t in Ioo 0 s, ENNReal.ofReal ((1 + t ^ 2 / s ^ 2) ^ (-((p + 1) / 2)) * t ^ (p - 1)) ≤
      ENNReal.ofReal (s ^ p / p) := by
    rw [← lintegral_Ioo_rpow hp hs.le]
    refine setLIntegral_mono (by fun_prop) fun t ht => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht.1.le _) (h1 t ht.1)
  have h6 : ∫⁻ t in Ici s, ENNReal.ofReal ((1 + t ^ 2 / s ^ 2) ^ (-((p + 1) / 2)) * t ^ (p - 1)) ≤
      ENNReal.ofReal (s ^ p) := by
    refine (setLIntegral_mono (g := fun t => ENNReal.ofReal (s ^ (p + 1)) * ENNReal.ofReal (t ^ (-2 : ℝ)))
      (by fun_prop) fun t ht => ?_).trans ?_
    · rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (h2 t (hs.trans_le ht))
    · rw [lintegral_const_mul _ (by fun_prop), lintegral_Ici_rpow_neg_two hs, ← ENNReal.ofReal_mul (by positivity),
        Real.rpow_add_one hs.ne', mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
  refine (add_le_add h5 h6).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; field_simp; ring

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {𝒢 : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {a : ℕ → ℝ} {q : ℝ → ℝ≥0∞}

theorem lintegral_iSup_rpow_le_aux (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {p : ℝ} (hp : 1 < p) {n : ℕ} {v : ℝ}
    (hv0 : 0 < v) (hv : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ| ≤ v) :
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1) * v ^ (p / 2)) +
        ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
          (n * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set r := p + 1 with hr
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hXm' : ∀ i, Measurable (X i) := fun i => ((hXm i).mono (𝒢.le i)).measurable
  have hqm := hq.antitone.measurable
  have hLm : Measurable (mixingLength a) := (antitone_mixingLength a).measurable
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  set Z : Ω → ℝ := fun ω => (Finset.range (n + 1)).sup' hne fun k => |∑ i ∈ Finset.range k, X i ω| with hZ
  have hSm : ∀ k, Measurable fun ω => |∑ i ∈ Finset.range k, X i ω| := fun k =>
    continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun i _ => hXm' i)
  have hZm : Measurable Z := by
    have := Finset.measurable_sup' (s := Finset.range (n + 1)) hne (f := fun k ω =>
      |∑ i ∈ Finset.range k, X i ω|) fun k _ => hSm k
    convert this using 1
    ext ω; rw [Finset.sup'_apply]
  have hZle : ∀ ω k, k ≤ n → |∑ i ∈ Finset.range k, X i ω| ≤ Z ω := fun ω k hk =>
    Finset.le_sup' (fun k => |∑ i ∈ Finset.range k, X i ω|) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  have hZ0 : ∀ ω, 0 ≤ Z ω := fun ω => (abs_nonneg _).trans (hZle ω 0 (Nat.zero_le n))
  have hstep : ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (Z ω ^ p) ∂μ := by
    refine lintegral_mono fun ω => iSup₂_le fun k hk => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) (hZle ω k hk) hp0.le)
  refine hstep.trans ?_
  rw [lintegral_rpow_eq_lintegral_meas_le_mul μ (.of_forall hZ0) hZm.aemeasurable hp0]
  set s := 4 * √(r * v) with hs
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 16 * (r * v) := by rw [hs, mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  -- the tail bound at each level
  have htail : ∀ t ∈ Ioi (0 : ℝ), μ {ω | t ≤ Z ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
      4 * ENNReal.ofReal ((1 + t ^ 2 / s ^ 2) ^ (-((p + 1) / 2)) * t ^ (p - 1)) +
        ENNReal.ofReal 16 * (n * ∫⁻ u in Ioo 0 1, {t : ℝ | ENNReal.ofReal (t / (4 * r)) < mixingLength a u * q u}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 2))) t * q u) := fun t ht => by
    have ht0 : 0 < t := ht
    have h1 := measure_exists_le_abs_sum_le_fukNagaev (n := n) (v := v) (x := t / 4) (r := r) hq ha hXm hX2 hX0
      hmix hXq (by positivity) hr1 hv0 hv
    have h2 : {ω | t ≤ Z ω} = {ω | ∃ k ≤ n, 4 * (t / 4) ≤ |∑ i ∈ Finset.range k, X i ω|} := by
      ext ω
      simp only [mem_ofPred_eq, hZ, Finset.le_sup'_iff, Finset.mem_range, Nat.lt_succ_iff, mul_div_cancel₀ t (four_ne_zero (α := ℝ))]
    rw [h2]
    refine (mul_le_mul' h1 le_rfl).trans (le_of_eq ?_)
    rw [add_mul]
    congr 1
    · rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      have h3 : (t / 4) ^ 2 / (r * v) = t ^ 2 / s ^ 2 := by rw [hs2]; field_simp; norm_num
      rw [h3]
    · have h3 : Ioo 0 1 ∩ {u | ENNReal.ofReal (t / 4 / r) < mixingLength a u * q u} =
          {u | ENNReal.ofReal (t / 4 / r) < mixingLength a u * q u} ∩ Ioo 0 1 := inter_comm _ _
      have hm : MeasurableSet {u | ENNReal.ofReal (t / 4 / r) < mixingLength a u * q u} :=
        measurableSet_lt measurable_const (hLm.mul hqm)
      rw [h3, ← Measure.restrict_restrict hm, ← lintegral_indicator hm]
      have h4 : ∀ u, {t : ℝ | ENNReal.ofReal (t / (4 * r)) < mixingLength a u * q u}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 2))) t * q u = ENNReal.ofReal (t ^ (p - 2)) *
            {u | ENNReal.ofReal (t / 4 / r) < mixingLength a u * q u}.indicator q u := fun u => by
        rw [div_div]
        simp only [Set.indicator, mem_ofPred_eq]
        split_ifs <;> simp
      simp_rw [h4]
      rw [lintegral_const_mul _ (hqm.indicator hm)]
      have h5 : ENNReal.ofReal (4 / (t / 4)) * ENNReal.ofReal (t ^ (p - 1)) =
          ENNReal.ofReal 16 * ENNReal.ofReal (t ^ (p - 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num),
          show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one ht0.ne']
        congr 1; field_simp; norm_num
      rw [mul_right_comm, h5]; ring
  -- integration over the levels
  have hjm : Measurable fun z : ℝ × ℝ => {t : ℝ | ENNReal.ofReal (t / (4 * r)) < mixingLength a z.2 * q z.2}.indicator
      (fun t => ENNReal.ofReal (t ^ (p - 2))) z.1 * q z.2 := by
    have hm : MeasurableSet {z : ℝ × ℝ | ENNReal.ofReal (z.1 / (4 * r)) < mixingLength a z.2 * q z.2} :=
      measurableSet_lt (by fun_prop) ((hLm.mul hqm).comp measurable_snd)
    have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 ^ (p - 2)) := by fun_prop
    exact (h1.indicator hm).mul (hqm.comp measurable_snd)
  have hint2 : ∫⁻ t in Ioi (0 : ℝ), (∫⁻ u in Ioo 0 1,
      {t : ℝ | ENNReal.ofReal (t / (4 * r)) < mixingLength a u * q u}.indicator
        (fun t => ENNReal.ofReal (t ^ (p - 2))) t * q u) ≤
      ENNReal.ofReal ((4 * r) ^ (p - 1) / (p - 1)) * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p := by
    rw [lintegral_lintegral_swap (f := fun t u => {t : ℝ | ENNReal.ofReal (t / (4 * r)) < mixingLength a u * q u}.indicator
        (fun t => ENNReal.ofReal (t ^ (p - 2))) t * q u) hjm.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun u => ?_
    have hm : MeasurableSet {t : ℝ | ENNReal.ofReal (t / (4 * r)) < mixingLength a u * q u} :=
      measurableSet_lt (by fun_prop) measurable_const
    have h1 : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) := by fun_prop
    rw [lintegral_mul_const _ (h1.indicator hm)]
    refine (mul_le_mul' (lintegral_indicator_rpow_le hp (by positivity) _) le_rfl).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp1.le, mul_assoc, mul_assoc]
    congr 2
    conv_rhs => rw [show p = p - 1 + 1 by ring, ENNReal.rpow_add_of_nonneg _ _ hp1.le zero_le_one, ENNReal.rpow_one]
  refine (mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi htail)).trans ?_
  rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul' _ _ (by simp),
    lintegral_const_mul' _ _ (by simp), mul_add]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (lintegral_rpow_mul_one_add_le hp0 hs0))).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hp0.le]
    congr 1
    have h1 : s ^ p = 4 ^ p * (r ^ (p / 2) * v ^ (p / 2)) := by
      rw [hs, Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        Real.mul_rpow hr0.le hv0.le]
      ring_nf
    rw [h1, Real.rpow_add_one (by norm_num), Real.rpow_add_one hr0.ne']
    field_simp
    exact hr.symm
  · refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' le_rfl hint2))).trans (le_of_eq ?_)
    have h1 : ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * r ^ (p - 1)) =
        ENNReal.ofReal p * (ENNReal.ofReal 16 * ENNReal.ofReal ((4 * r) ^ (p - 1) / (p - 1))) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hp0.le, Real.mul_rpow (by norm_num) hr0.le,
        show p + 1 = p - 1 + 1 + 1 by ring, Real.rpow_add_one (by norm_num), Real.rpow_add_one (by norm_num)]
      congr 1; field_simp; norm_num
    rw [h1]; ring

/-- **Rosenthal-type inequality under strong mixing**, with the sum of the absolute covariances
(Rio 2017, Theorem 6.3, there for `p > 2`). -/
theorem lintegral_iSup_rpow_le_of_covariance (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1) *
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ|) ^ (p / 2)) +
        ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
          (n * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p) := by
  set v := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ| with hv
  have hv0 : 0 ≤ v := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal (4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1) * (v + ε) ^ (p / 2)) +
      ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
        (n * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1) * v ^ (p / 2)) +
        ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
          (n * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p))) := by
    refine Tendsto.add_const _ (ENNReal.tendsto_ofReal (Tendsto.const_mul _ ?_))
    have h2 : Continuous fun ε : ℝ => (v + ε) ^ (p / 2) :=
      (continuous_const.add continuous_id).rpow_const fun _ => .inr (by linarith)
    have h3 := h2.tendsto 0
    rw [add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 < ε := hε
  exact lintegral_iSup_rpow_le_aux hq ha hXm hX2 hX0 hmix hXq hp (by linarith) (by linarith)

/-- The sum of the absolute covariances is at most `4 n ∫ mixingLength q²`. Only the dependence between pairs of
variables matters, as in Rio (2017), Corollary 1.1. -/
theorem sum_sum_ofReal_abs_covariance_le (hq : IsQuantileBound q)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, TailMixingLE μ (X j) (X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ENNReal.ofReal |∫ ω, X i ω * X j ω ∂μ| ≤
      4 * (n * ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2) := by
  have hqm := hq.antitone.measurable
  set T : ℕ → ℝ≥0∞ := fun k => ∫⁻ u in Ioo 0 1, (Iio (2 * a k)).indicator 1 u * q u ^ 2 with hT
  have hIm : ∀ k, Measurable ((Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞)) := fun k =>
    measurable_one.indicator measurableSet_Iio
  have hcov : ∀ i k, ENNReal.ofReal |∫ ω, X i ω * X (i + k) ω ∂μ| ≤ 2 * T k := fun i k => by
    have h1 := (hmix i k).ofReal_abs_covariance_le (hXm i) (hXm (i + k))
      ((hX2 i).integrable one_le_two) ((hX2 _).integrable one_le_two) ((hX2 i).integrable_mul (hX2 (i + k)))
    rw [hX0, zero_mul, sub_zero] at h1
    refine h1.trans (mul_le_mul' le_rfl ?_)
    calc ∫⁻ u in Ioo 0 (2 * a k), normQuantile μ (X i) u * normQuantile μ (X (i + k)) u
        ≤ ∫⁻ u in Ioo 0 (2 * a k), q u ^ 2 := setLIntegral_mono (hqm.pow_const 2) fun u hu => by
          rw [sq]; exact mul_le_mul' (hXq _ u hu.1) (hXq _ u hu.1)
      _ ≤ T k := by
          simp only [hT]
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun u => ?_
          by_cases hu : u ∈ Ioo 0 (2 * a k)
          · rw [indicator_of_mem hu]
            by_cases hu1 : u < 1
            · rw [indicator_of_mem (show u ∈ Ioo 0 1 from ⟨hu.1, hu1⟩), indicator_of_mem (mem_Iio.2 hu.2)]
              simp
            · rw [hq.eq_zero u (not_lt.1 hu1)]; simp
          · rw [indicator_of_notMem hu]; exact zero_le
  have hsum : ∑' k, T k ≤ ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2 := by
    simp only [hT]
    rw [← lintegral_tsum (f := fun k u => (Iio (2 * a k)).indicator 1 u * q u ^ 2)
      fun k => ((hIm k).mul (hqm.pow_const 2)).aemeasurable]
    refine lintegral_mono fun u => ?_
    rw [ENNReal.tsum_mul_right]
    exact mul_le_mul' le_add_self le_rfl
  have hrow : ∀ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ENNReal.ofReal |∫ ω, X i ω * X j ω ∂μ| ≤
      4 * ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2 := fun i hi => by
    have hin : i ≤ n := (Finset.mem_range.1 hi).le
    rw [← Finset.sum_range_add_sum_Ico _ hin]
    have h1 : ∑ j ∈ Finset.range i, ENNReal.ofReal |∫ ω, X i ω * X j ω ∂μ| ≤ 2 * ∑' k, T k := by
      rw [← ENNReal.tsum_mul_left]
      refine le_trans ?_ (tsum_comp_le_tsum_of_injective (f := fun k => k + 1) (add_left_injective 1)
        (fun k => 2 * T k))
      refine le_trans ?_ (sum_le_tsum (Finset.range i))
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have h2 := hcov (i - 1 - j) (j + 1)
      rw [show i - 1 - j + (j + 1) = i by omega] at h2
      simp_rw [mul_comm (X i _)]
      exact h2
    have h2 : ∑ j ∈ Finset.Ico i n, ENNReal.ofReal |∫ ω, X i ω * X j ω ∂μ| ≤ 2 * ∑' k, T k := by
      rw [← ENNReal.tsum_mul_left, Finset.sum_Ico_eq_sum_range]
      exact (Finset.sum_le_sum fun k _ => hcov i k).trans (sum_le_tsum _)
    calc _ ≤ 2 * ∑' k, T k + 2 * ∑' k, T k := add_le_add h1 h2
      _ = 4 * ∑' k, T k := by ring
      _ ≤ _ := mul_le_mul' le_rfl hsum
  refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

omit [IsProbabilityMeasure μ] in
theorem levelMixingLE_of_sequenceFutureSigmaAlgebra (hX : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (j i : ℕ) : LevelMixingLE μ (𝒢 j) (X (j + i)) (a i) :=
  (hX j i).levelMixingLE (measurable_sequenceFutureSigmaAlgebra X le_rfl)

theorem tailMixingLE_of_sequenceFutureSigmaAlgebra (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i))
    (hX : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (j i : ℕ) : TailMixingLE μ (X j) (X (j + i)) (a i) :=
  (levelMixingLE_of_sequenceFutureSigmaAlgebra hX j i).tailMixingLE (hXm j).measurable

/-- The term with the covariances in `lintegral_iSup_rpow_le_of_covariance`, in terms of the mixing rates and the
tails. -/
theorem ofReal_mul_sum_sum_abs_covariance_rpow_le (hq : IsQuantileBound q)
    (hXm : ∀ i, Measurable (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, TailMixingLE μ (X j) (X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ENNReal.ofReal (4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1) *
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ|) ^ (p / 2)) ≤
      ENNReal.ofReal (2 ^ p * 4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1)) *
        (n * ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2) ^ (p / 2) := by
  have h1 := sum_sum_ofReal_abs_covariance_le hq hXm hX2 hX0 hmix hXq n
  have h2 : ENNReal.ofReal (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |∫ ω, X i ω * X j ω ∂μ|) ≤
      4 * (n * ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
    exact ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _
  have hp2 : 0 ≤ p / 2 := by linarith
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hp2]
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h2 hp2)).trans (le_of_eq ?_)
  have h3 : (4 : ℝ≥0∞) ^ (p / 2) = ENNReal.ofReal (2 ^ p) := by
    rw [← ENNReal.ofReal_ofNat 4, ENNReal.ofReal_rpow_of_pos (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp2, h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- **Rosenthal-type inequality under strong mixing**, in terms of the mixing rates and the tails only. -/
theorem lintegral_iSup_rpow_le_of_mixing (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {p : ℝ} (hp : 1 < p) (n : ℕ) :
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤
      ENNReal.ofReal (2 ^ p * 4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1)) *
        (n * ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2) ^ (p / 2) +
        ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
          (n * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p) := by
  exact (lintegral_iSup_rpow_le_of_covariance hq ha hXm hX2 hX0 hmix hXq hp n).trans (add_le_add
    (ofReal_mul_sum_sum_abs_covariance_rpow_le hq (fun i => ((hXm i).mono (𝒢.le i)).measurable) hX2 hX0
      (tailMixingLE_of_sequenceFutureSigmaAlgebra hXm hmix) hXq hp n) le_rfl)

theorem mixingLength_mul_sq_le {p : ℝ} (hp : 2 ≤ p) (u : ℝ) :
    mixingLength a u * q u ^ 2 ≤ 1 + mixingLength a u ^ (p - 1) * q u ^ p := by
  set y := mixingLength a u * q u ^ 2 with hy
  rcases le_total y 1 with h | h
  · exact h.trans le_self_add
  · have h1 : y ≤ y ^ (p / 2) := by
      conv_lhs => rw [← ENNReal.rpow_one y]
      exact ENNReal.rpow_le_rpow_of_exponent_le h (by linarith)
    have h2 : y ^ (p / 2) ≤ mixingLength a u ^ (p - 1) * q u ^ p := by
      rw [hy, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      refine mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (one_le_mixingLength a u) (by linarith)) (le_of_eq ?_)
      congr 1; push_cast; ring
    exact (h1.trans h2).trans le_add_self

/-- **Moments of partial sums have the order of the independent case**: if `∫ mixingLength ^ (p - 1) q ^ p` is
finite, `p ≥ 2`, then `E max_{k ≤ n} |S_k|^p ≤ C n ^ (p / 2)`. -/
theorem exists_forall_lintegral_iSup_rpow_le (hq : IsQuantileBound q) (ha : Antitone a)
    (hXm : ∀ i, StronglyMeasurable[𝒢 i] (X i)) (hX2 : ∀ i, MemLp (X i) 2 μ) (hX0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    (hmix : ∀ j i, StrongMixing.AlphaMixingLE μ (𝒢 j) (sequenceFutureSigmaAlgebra X (j + i)) (a i))
    (hXq : ∀ k u, 0 < u → normQuantile μ (X k) u ≤ q u) {p : ℝ} (hp : 2 ≤ p)
    (hI : ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
      ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤ C * (n : ℝ≥0∞) ^ (p / 2) := by
  have hp2 : 0 ≤ p / 2 := by linarith
  set I₂ := ∫⁻ u in Ioo 0 1, mixingLength a u * q u ^ 2 with hI₂
  have h2 : I₂ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hI⟩)
      ((lintegral_mono fun u => mixingLength_mul_sq_le (a := a) (q := q) hp u).trans (le_of_eq ?_))
    rw [lintegral_add_left measurable_const]; simp
  refine ⟨ENNReal.ofReal (2 ^ p * 4 ^ (p + 1) * (p + 1) ^ (p / 2 + 1)) * I₂ ^ (p / 2) +
    ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
      ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p,
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hp2 h2),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI⟩, fun n => ?_⟩
  refine (lintegral_iSup_rpow_le_of_mixing hq ha hXm hX2 hX0 hmix hXq (by linarith) n).trans ?_
  have hn : (n : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ (p / 2) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · conv_lhs => rw [← ENNReal.rpow_one (n : ℝ≥0∞)]
      exact ENNReal.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  rw [add_mul, ENNReal.mul_rpow_of_nonneg _ _ hp2]
  refine add_le_add (le_of_eq (by ring)) ?_
  calc _ ≤ ENNReal.ofReal (p / (p - 1) * 4 ^ (p + 1) * (p + 1) ^ (p - 1)) *
        ((n : ℝ≥0∞) ^ (p / 2) * ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p) := by gcongr
    _ = _ := by ring

/-! ### Sufficient conditions -/

/-- The powers of `mixingLength` are integrable if the mixing rates have a weighted sum. For bounded variables
this is all that the moment inequality needs. -/
theorem lintegral_mixingLength_rpow_ne_top {s : ℝ} (hs : 1 ≤ s)
    (h : ∑' k : ℕ, ENNReal.ofReal (((k : ℝ) + 1) ^ (s - 1)) * ENNReal.ofReal (2 * a k) ≠ ∞) :
    ∫⁻ u in Ioo 0 1, mixingLength a u ^ s ≠ ∞ := by
  have hs0 : 0 ≤ s := by linarith
  set c : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (s * ((k : ℝ) + 1) ^ (s - 1)) with hc
  have h1 : ∀ u, mixingLength a u ^ s ≤ 2 ^ (s - 1) * (1 + ∑' k, c k * (Iio (2 * a k)).indicator 1 u) := fun u => by
    have h2 : (∑' k, (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u) ^ s ≤ ∑' k, c k * (Iio (2 * a k)).indicator 1 u := by
      have h3 := (ENNReal.continuous_rpow_const (y := s)).tendsto (∑' k, (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u)
      refine le_of_tendsto' (h3.comp (ENNReal.tendsto_nat_tsum _)) fun n => ?_
      exact (sum_indicator_rpow_le (fun k => Iio (2 * a k)) hs u n).trans (sum_le_tsum _)
    refine (ENNReal.rpow_add_le_mul_rpow_add_rpow 1 _ hs).trans ?_
    rw [ENNReal.one_rpow]
    exact mul_le_mul' le_rfl (add_le_add le_rfl h2)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h1)
  have hm : ∀ k, Measurable fun u => c k * (Iio (2 * a k)).indicator (1 : ℝ → ℝ≥0∞) u := fun k =>
    (measurable_one.indicator measurableSet_Iio).const_mul _
  have h2 : (2 : ℝ≥0∞) ^ (s - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  rw [lintegral_const_mul' _ _ h2, lintegral_add_left measurable_const, lintegral_tsum fun k => (hm k).aemeasurable]
  refine ENNReal.mul_ne_top h2 (ENNReal.add_ne_top.2 ⟨by simp, ?_⟩)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := s)) h) ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one measurableSet_Iio,
    Measure.restrict_apply measurableSet_Iio, ← mul_assoc, ENNReal.ofReal_mul hs0]
  have h3 : Iio (2 * a k) ∩ Ioo 0 1 ⊆ Ioo 0 (2 * a k) := fun u hu => ⟨hu.2.1, hu.1⟩
  refine mul_le_mul' le_rfl ((measure_mono h3).trans ?_)
  rw [Real.volume_Ioo, sub_zero]

/-- Variables with moments of an order `r > p`: the condition of the moment inequality of order `p` follows
from the integrability of a power of `mixingLength`. -/
theorem lintegral_mixingLength_mul_ne_top (hq : IsQuantileBound q) {p r : ℝ} (hp : 1 ≤ p) (hpr : p < r)
    (hL : ∫⁻ u in Ioo 0 1, mixingLength a u ^ ((p - 1) * r / (r - p)) ≠ ∞) (hqr : ∫⁻ u in Ioo 0 1, q u ^ r ≠ ∞) :
    ∫⁻ u in Ioo 0 1, mixingLength a u ^ (p - 1) * q u ^ p ≠ ∞ := by
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hrp : 0 < r - p := by linarith
  have hconj : (r / (r - p)).HolderConjugate (r / p) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hrp).2 (by linarith), ?_⟩
    rw [inv_div, inv_div]; field_simp; ring
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) 1)) hconj
    (f := fun u => mixingLength a u ^ (p - 1)) (g := fun u => q u ^ p)
    ((antitone_mixingLength a).measurable.pow_const _).aemeasurable (hq.antitone.measurable.pow_const _).aemeasurable
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_)) h1
  · simp_rw [← ENNReal.rpow_mul]
    rwa [mul_div_assoc] at hL
  · simp_rw [← ENNReal.rpow_mul]
    rwa [mul_div_cancel₀ _ hp0.ne']

end StrongMixing
