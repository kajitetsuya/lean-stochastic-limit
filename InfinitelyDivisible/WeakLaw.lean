/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.SelfDecomposable
import InfinitelyDivisible.SpecialLimits
import InfinitelyDivisible.StableCLT
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Weak laws of large numbers, relative stability, and Poisson limits

* `weak_law_iff`: for independent and identically distributed random vectors, without any moment
  assumption, the averages can be centered so that they converge to zero in probability iff
  `n P(‖X‖ > n) → 0` (Kolmogorov, Feller);
* `attractedTo_dirac_clippedMean`: the truncated means are then a possible centering;
* `relative_stability_iff`: sums of nonnegative variables converge to a constant;
* `raikov`: if the truncated means are negligible, then row sums are asymptotically normal iff the
  sums of squares obey the law of large numbers;
* `poisson_limit_iff`: Poisson limits of arrays of counts;
* `poisson_limit_real_iff`: Poisson limits of arbitrary null arrays on the line.

`tendstoInDistribution_sum_iff_prod` translates these criteria to sums of independent random
variables.

See Gnedenko and Kolmogorov (1968), §§26 to 28.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Averages of independent and identically distributed vectors -/

section Averages

variable {P : Measure E} [IsProbabilityMeasure P]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `y P(‖X‖ > y) → 0`, then the truncated second moment is `o(y)`. -/
theorem tendsto_clippedMoment_div (h : Tendsto (fun y : ℝ => y * normTailMass P y) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ => clippedMoment P 2 y / y) atTop (𝓝 0) := by
  have key : ∀ ε > 0, ∃ A, ∀ᶠ y : ℝ in atTop, clippedMoment P 2 y ≤ 2 * ε * y + A := by
    intro ε hε
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (h.eventually_le_const (half_pos hε))
    set Y₀ := max Y 1
    have hY₀ : 0 < Y₀ := by positivity
    have h1 : ∀ k : ℕ, ∀ y, Y₀ ≤ y → y ≤ 2 ^ k * Y₀ →
        clippedMoment P 2 y ≤ 2 * ε * y + (2 * Y₀) ^ 2 := by
      intro k
      induction k with
      | zero =>
        intro y hy hy'
        rw [pow_zero, one_mul] at hy'
        have : y ^ 2 ≤ (2 * Y₀) ^ 2 := pow_le_pow_left₀ (hY₀.le.trans hy) (by linarith) 2
        have h2 := clippedMoment_le (P := P) 2 (hY₀.le.trans hy)
        have : 0 ≤ 2 * ε * y := by have := hY₀.trans_le hy; positivity
        linarith
      | succ k ih =>
        intro y hy hy'
        have hy0 := hY₀.trans_le hy
        rcases le_or_gt y (2 * Y₀) with h2 | h2
        · have : y ^ 2 ≤ (2 * Y₀) ^ 2 := pow_le_pow_left₀ hy0.le h2 2
          have h3 := clippedMoment_le (P := P) 2 hy0.le
          have : 0 ≤ 2 * ε * y := by positivity
          linarith
        · have h3 := ih (y / 2) (by linarith) (by rw [pow_succ] at hy'; linarith)
          have h4 := hY (y / 2) ((le_max_left _ _).trans (by linarith : Y₀ ≤ y / 2))
          have h5 := clippedMoment_le_half (P := P) 2 hy0
          have h6 : y ^ 2 * normTailMass P (y / 2) ≤ ε * y := by
            calc y ^ 2 * normTailMass P (y / 2) = 2 * y * (y / 2 * normTailMass P (y / 2)) := by ring
              _ ≤ 2 * y * (ε / 2) := by gcongr
              _ = ε * y := by ring
          linarith
    refine ⟨(2 * Y₀) ^ 2, (eventually_ge_atTop Y₀).mono fun y hy => ?_⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (y / Y₀) (one_lt_two (α := ℝ))
    exact h1 k y hy ((div_lt_iff₀ hY₀).1 hk).le
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := key (ε / 4) (by positivity)
  have h2 : Tendsto (fun y : ℝ => A / y) atTop (𝓝 0) := tendsto_id.const_div_atTop A
  filter_upwards [hA, h2.eventually_lt_const (show 0 < ε / 2 by positivity),
    eventually_gt_atTop 0] with y h3 h4 hy
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (clippedMoment_nonneg P 2 hy.le) hy.le)]
  calc clippedMoment P 2 y / y ≤ (2 * (ε / 4) * y + A) / y := by gcongr
    _ = ε / 2 + A / y := by field_simp; ring
    _ < ε := by linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The tail condition along the integers gives the tail condition along the reals. -/
theorem tendsto_mul_normTailMass_of_nat (h : Tendsto (fun n : ℕ => (n : ℝ) * normTailMass P n) atTop (𝓝 0)) :
    Tendsto (fun y : ℝ => y * normTailMass P y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => 2 * ((⌊y⌋₊ : ℝ) * normTailMass P ⌊y⌋₊)) atTop (𝓝 0) := by
    simpa using (h.comp tendsto_nat_floor_atTop).const_mul 2
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun y hy => mul_nonneg hy measureReal_nonneg)
    ?_ h1
  filter_upwards [eventually_ge_atTop 1] with y hy
  have h2 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
  have h3 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have h4 : (1 : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff _).2 hy
  have h5 : normTailMass P y ≤ normTailMass P ⌊y⌋₊ := measureReal_mono fun x (hx : y < ‖x‖) => h2.trans_lt hx
  have h6 : 0 ≤ normTailMass P y := measureReal_nonneg
  calc y * normTailMass P y ≤ (2 * ⌊y⌋₊) * normTailMass P ⌊y⌋₊ := by gcongr; linarith
    _ = _ := by ring

/-- The scales `1 / n`. -/
noncomputable def invScale (n : ℕ) : ℝ := if n = 0 then 1 else (n : ℝ)⁻¹

theorem invScale_pos (n : ℕ) : 0 < invScale n := by
  unfold invScale; split_ifs with h
  · exact one_pos
  · have := Nat.pos_of_ne_zero h; positivity

theorem tendsto_invScale : Tendsto invScale atTop (𝓝 0) :=
  tendsto_inv_atTop_nhds_zero_nat.congr' ((eventually_ne_atTop 0).mono fun n hn => by
    simp [invScale, hn])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsProbabilityMeasure P] in
theorem normTailMass_map_smul' [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) (ε : ℝ) :
    normTailMass (P.map (r • ·)) ε = normTailMass P (ε / r) := by
  rw [normTailMass, map_measureReal_apply (measurable_const_smul r) (measurableSet_norm_gt ε), normTailMass]
  congr 1
  ext x
  change ε < ‖r • x‖ ↔ ε / r < ‖x‖
  rw [norm_smul, Real.norm_of_nonneg hr.le, div_lt_iff₀ hr, mul_comm]

/-- **The Kolmogorov–Feller weak law of large numbers**, in terms of characteristic functions. -/
theorem attractedTo_dirac_iff :
    (∃ c, AttractedTo P (Measure.dirac 0) invScale c) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * normTailMass P n) atTop (𝓝 0) := by
  have hnull : IsNullArray (iidArray P invScale) Finset.range atTop :=
    isNullArray_iidArray invScale_pos tendsto_invScale
  have hsum : ∀ (f : Measure E → ℝ) (n : ℕ), ∑ j ∈ Finset.range n, f (iidArray P invScale n j) =
      n * f (P.map (invScale n • ·)) := fun f n => by simp [iidArray]
  constructor
  · rintro ⟨c, hc⟩
    have h1 := ((tendsto_prod_charFun_dirac_iff hnull).1 (attractedTo_iff_prod.1 hc)).1 1 one_pos
    refine h1.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
    rw [hsum fun κ => normTailMass κ 1, normTailMass_map_smul' (invScale_pos n)]
    simp [invScale, hn]
  · intro h
    have hy := tendsto_mul_normTailMass_of_nat h
    refine ⟨fun n => -∑ j ∈ Finset.range n, clippedMean (iidArray P invScale n j),
      attractedTo_iff_prod.2 ((tendsto_prod_charFun_dirac_iff hnull).2 ⟨fun ε hε => ?_, ?_, ?_⟩)⟩
    · have h1 : Tendsto (fun n : ℕ => ε * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop hε
      have h2 := (hy.comp h1).const_mul ε⁻¹
      rw [mul_zero] at h2
      refine h2.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
      beta_reduce
      rw [hsum fun κ => normTailMass κ ε, normTailMass_map_smul' (invScale_pos n)]
      simp only [Function.comp_apply, invScale, hn, ite_false, div_inv_eq_mul]
      field_simp
    · have h2 := (tendsto_clippedMoment_div hy).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg fun j _ =>
        clippedVariance_nonneg _) ((eventually_ne_atTop 0).mono fun n hn => ?_) h2
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
      rw [hsum clippedVariance]
      have h3 : clippedVariance (P.map (invScale n • ·)) ≤ (n : ℝ)⁻¹ ^ 2 * clippedMoment P 2 n := by
        have h4 := clippedVariance_le (P.map (invScale n • ·)) 0
        simp only [sub_zero, norm_radialClip_sq] at h4
        refine h4.trans_eq ?_
        rw [integral_map (measurable_const_smul _).aemeasurable
          continuous_levyWeight.aestronglyMeasurable, clippedMoment, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [invScale, hn, ite_false, levyWeight, norm_smul, norm_inv, Real.norm_natCast]
        rcases le_total ‖x‖ n with hx | hx
        · rw [min_eq_left hx, mul_pow, min_eq_right]
          rw [← mul_pow]
          exact pow_le_one₀ (by positivity) (by rwa [inv_mul_le_iff₀ hn0, mul_one])
        · rw [min_eq_right hx, min_eq_left, ← mul_pow, inv_mul_cancel₀ hn0.ne', one_pow]
          exact one_le_pow₀ (by rwa [le_inv_mul_iff₀ hn0, mul_one])
      calc (n : ℝ) * clippedVariance (P.map (invScale n • ·)) ≤ n * ((n : ℝ)⁻¹ ^ 2 * clippedMoment P 2 n) := by
            gcongr
        _ = clippedMoment P 2 n / n := by field_simp
    · simp

/-- In the weak law of large numbers the truncated means are a possible centering. -/
theorem attractedTo_dirac_clippedMean
    (h : Tendsto (fun n : ℕ => (n : ℝ) * normTailMass P n) atTop (𝓝 0)) :
    AttractedTo P (Measure.dirac 0) invScale
      fun n => -∑ j ∈ Finset.range n, clippedMean (iidArray P invScale n j) := by
  have hnull : IsNullArray (iidArray P invScale) Finset.range atTop :=
    isNullArray_iidArray invScale_pos tendsto_invScale
  obtain ⟨c, hc⟩ := attractedTo_dirac_iff.2 h
  have h1 := (tendsto_prod_charFun_dirac_iff hnull).1 (attractedTo_iff_prod.1 hc)
  exact attractedTo_iff_prod.2 ((tendsto_prod_charFun_dirac_iff hnull).2 ⟨h1.1, h1.2.1, by simp⟩)

/-- Convergence to zero in probability through characteristic functions. -/
theorem tendstoInMeasure_zero_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {Y : ℕ → Ω → E} (hY : ∀ n, AEMeasurable (Y n) ρ) :
    TendstoInMeasure ρ Y atTop (fun _ => 0) ↔
      ∀ t, Tendsto (fun n => charFun (ρ.map (Y n)) t) atTop (𝓝 (charFun (Measure.dirac (0 : E)) t)) := by
  constructor
  · intro h
    have h1 := h.tendstoInDistribution_of_aemeasurable hY aemeasurable_const
    rw [tendstoInDistribution_iff_charFun hY aemeasurable_const] at h1
    simpa using h1
  · intro h
    have hprob := fun n => (Measure.isProbabilityMeasure_map_iff (hY n)).2 (inferInstance :
      IsProbabilityMeasure ρ)
    have hnull : IsNullArray (fun n (_ : Unit) => ρ.map (Y n)) (fun _ => {()}) atTop :=
      isNullArray_of_charFun fun t ε hε => by
        have h1 := h t
        rw [charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at h1
        filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with n hn j _
        rw [← dist_eq_norm]; exact hn.le
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    simp only [sub_zero]
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hnull (min ε (δ / 2)) (by positivity)] with n hn
    have h1 := hn () (Finset.mem_singleton_self _)
    rw [map_measureReal_apply_of_aemeasurable (hY n)
      (isClosed_le continuous_const continuous_norm).measurableSet] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have h2 : ρ.real {ω | ε ≤ ‖Y n ω‖} ≤ ρ.real (Y n ⁻¹' {x | min ε (δ / 2) ≤ ‖x‖}) := by
      refine measureReal_mono ?_
      intro ω hω
      have hω : ε ≤ ‖Y n ω‖ := hω
      exact (min_le_left _ _).trans hω
    linarith [min_le_right ε (δ / 2)]

/-- **The Kolmogorov–Feller weak law of large numbers** for random vectors: the averages converge to
zero in probability after a suitable centering iff `n P(‖X‖ > n) → 0`. -/
theorem weak_law_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {X : ℕ → Ω → E} (hX : ∀ i, AEMeasurable (X i) ρ) (hind : iIndepFun X ρ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) ρ ρ) :
    (∃ c : ℕ → E, TendstoInMeasure ρ (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - c n)
      atTop fun _ => 0) ↔
      Tendsto (fun n : ℕ => (n : ℝ) * ρ.real {ω | (n : ℝ) < ‖X 0 ω‖}) atTop (𝓝 0) := by
  have hprob := (Measure.isProbabilityMeasure_map_iff (hX 0)).2 (inferInstance :
    IsProbabilityMeasure ρ)
  have htail : ∀ n : ℕ, ρ.real {ω | (n : ℝ) < ‖X 0 ω‖} = normTailMass (ρ.map (X 0)) n := fun n => by
    rw [normTailMass, map_measureReal_apply_of_aemeasurable (hX 0) (measurableSet_norm_gt _)]; rfl
  simp only [htail]
  rw [← attractedTo_dirac_iff]
  have hscale : ∀ (n : ℕ) ω, (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω =
      invScale n • ∑ i ∈ Finset.range n, X i ω := fun n ω => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [invScale, hn]
  have key : ∀ c : ℕ → E, TendstoInMeasure ρ
      (fun (n : ℕ) ω => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - c n) atTop (fun _ => 0) ↔
        AttractedTo (ρ.map (X 0)) (Measure.dirac 0) invScale fun n => -c n := fun c => by
    have hm : ∀ n : ℕ, AEMeasurable (fun ω => invScale n • ∑ i ∈ Finset.range n, X i ω + -c n) ρ :=
      fun n => ((Finset.aemeasurable_fun_sum _ fun i _ => hX i).const_smul _).add_const _
    have h0 : AEMeasurable (fun _ : Ω => (0 : E)) ρ := aemeasurable_const
    have h1 := tendstoInDistribution_iff_attractedTo hX hind hid (r := invScale)
      (c := fun n => -c n) h0
    rw [tendstoInDistribution_iff_charFun hm h0] at h1
    simp only [hscale, sub_eq_add_neg]
    rw [tendstoInMeasure_zero_iff hm]
    simpa using h1
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨_, (key c).1 hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun n => -c n, (key _).2 (by simpa using hc)⟩

end Averages

/-! ### Relative stability -/

section Stability

variable {ι J : Type*} {l : Filter ι} {μ : ι → J → Measure ℝ} [∀ n j, IsProbabilityMeasure (μ n j)]
  {s : ι → Finset J}

theorem radialClip_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ radialClip x :=
  mul_nonneg (inv_nonneg.2 (max_norm_pos x).le) hx

/-- For a nonnegative variable the truncated variance is controlled by the truncated mean. -/
theorem clippedVariance_le_of_nonneg {κ : Measure ℝ} [IsProbabilityMeasure κ] (h0 : κ (Iio 0) = 0) {ε : ℝ}
    (hε : 0 < ε) : clippedVariance κ ≤ ε * clippedMean κ + normTailMass κ ε := by
  have hpos : ∀ᵐ x ∂κ, 0 ≤ x := by
    rw [ae_iff]
    convert! h0 using 2
    ext x; simp
  have hi : Integrable (indicator {x : ℝ | ε < ‖x‖} fun _ => (1 : ℝ)) κ :=
    (integrable_const _).indicator (measurableSet_norm_gt ε)
  have h1 : ∫ x, indicator {x : ℝ | ε < ‖x‖} (fun _ => (1 : ℝ)) x ∂κ = normTailMass κ ε := by
    rw [integral_indicator (measurableSet_norm_gt ε), setIntegral_const, smul_eq_mul, mul_one]; rfl
  have h2 := clippedVariance_le κ 0
  simp only [sub_zero] at h2
  refine h2.trans ?_
  rw [clippedMean, ← integral_const_mul, ← h1, ← integral_add ((integrable_radialClip' κ).const_mul ε) hi]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
    (((integrable_radialClip' κ).const_mul ε).add hi) ?_
  filter_upwards [hpos] with x hx
  have h3 := radialClip_nonneg hx
  have h4 : ‖radialClip x‖ = radialClip x := Real.norm_of_nonneg h3
  have h5 : radialClip x ≤ 1 := h4 ▸ norm_radialClip_le_one x
  simp only [h4]
  by_cases hx' : ε < ‖x‖
  · rw [indicator_of_mem (by exact hx')]
    nlinarith [mul_nonneg hε.le h3]
  · have h6 : radialClip x ≤ ε := h4 ▸ (norm_radialClip_le x).trans (not_lt.1 hx')
    rw [indicator_of_notMem (by exact hx')]
    nlinarith

/-- **Relative stability**: the law of large numbers for null arrays of nonnegative variables. -/
theorem relative_stability_iff [l.IsCountablyGenerated] (hnull : IsNullArray μ s l)
    (hpos : ∀ n j, μ n j (Iio 0) = 0) (v : ℝ) :
    (∀ t, Tendsto (fun n => ∏ j ∈ s n, charFun (μ n j) t) l (𝓝 (charFun (Measure.dirac v) t))) ↔
      (∀ ε > 0, Tendsto (fun n => ∑ j ∈ s n, normTailMass (μ n j) ε) l (𝓝 0)) ∧
        Tendsto (fun n => ∑ j ∈ s n, clippedMean (μ n j)) l (𝓝 v) := by
  have h1 := tendsto_prod_charFun_dirac_iff (a := fun _ => (0 : ℝ)) (b := v) hnull
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, mul_one,
    sub_zero] at h1
  rw [h1]
  refine and_congr_right fun htail => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min 1 (ε / (2 * (|v| + 1)))
  have hδ : 0 < δ := by positivity
  have h2 : δ * (|v| + 1) ≤ ε / 2 := by
    calc δ * (|v| + 1) ≤ ε / (2 * (|v| + 1)) * (|v| + 1) := by gcongr; exact min_le_right _ _
      _ = ε / 2 := by field_simp
  filter_upwards [h.eventually_le_const (show v < |v| + 1 by linarith [le_abs_self v]),
    (htail δ hδ).eventually_lt_const (half_pos hε)] with n h3 h4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => clippedVariance_nonneg _)]
  calc ∑ j ∈ s n, clippedVariance (μ n j)
      ≤ ∑ j ∈ s n, (δ * clippedMean (μ n j) + normTailMass (μ n j) δ) :=
        Finset.sum_le_sum fun j _ => clippedVariance_le_of_nonneg (hpos n j) hδ
    _ = δ * ∑ j ∈ s n, clippedMean (μ n j) + ∑ j ∈ s n, normTailMass (μ n j) δ := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ δ * (|v| + 1) + ∑ j ∈ s n, normTailMass (μ n j) δ := by gcongr
    _ < ε := by linarith

theorem normTailMass_map_sq (κ : Measure ℝ) {ε : ℝ} (hε : 0 < ε) :
    normTailMass (κ.map (· ^ 2)) ε = normTailMass κ √ε := by
  rw [normTailMass, map_measureReal_apply (by fun_prop) (measurableSet_norm_gt ε), normTailMass]
  congr 1
  ext x
  change ε < |x ^ 2| ↔ √ε < |x|
  rw [abs_of_nonneg (sq_nonneg x), ← sq_abs, ← Real.sqrt_lt_sqrt_iff hε.le,
    Real.sqrt_sq (abs_nonneg x)]

/-- **Raikov's theorem.** If the squares of the truncated means have negligible sums, then the
centered row sums are asymptotically normal iff the sums of the squares converge to the variance in
probability. -/
theorem raikov [l.IsCountablyGenerated] (hnull : IsNullArray μ s l)
    (h0 : Tendsto (fun n => ∑ j ∈ s n, clippedMean (μ n j) ^ 2) l (𝓝 0)) (v : ℝ≥0) :
    (∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (μ n j) t) *
      exp (-(⟪∑ j ∈ s n, clippedMean (μ n j), t⟫ * I))) l (𝓝 (charFun (gaussianReal 0 v) t))) ↔
    ∀ t, Tendsto (fun n => ∏ j ∈ s n, charFun ((μ n j).map (· ^ 2)) t) l
      (𝓝 (charFun (Measure.dirac (v : ℝ)) t)) := by
  have hprob : ∀ n j, IsProbabilityMeasure ((μ n j).map (· ^ 2)) := fun n j =>
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hnull' : IsNullArray (fun n j => (μ n j).map (· ^ 2)) s l := fun ε hε => by
    filter_upwards [hnull (min ε √ε) (by positivity)] with n hn j hj
    rw [map_measureReal_apply (by fun_prop) (isClosed_le continuous_const continuous_norm).measurableSet]
    refine (measureReal_mono ?_).trans ((hn j hj).trans (min_le_left _ _))
    intro x hx
    have hx : ε ≤ |x ^ 2| := hx
    change min ε √ε ≤ |x|
    rw [abs_of_nonneg (sq_nonneg x)] at hx
    exact (min_le_right _ _).trans (Real.sqrt_le_iff.2 ⟨abs_nonneg x, by rwa [sq_abs]⟩)
  have hpos : ∀ n j, (μ n j).map (· ^ 2) (Iio 0) = 0 := fun n j => by
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    convert! measure_empty (μ := μ n j)
    ext x
    simp [sq_nonneg]
  have hmean : ∀ n j, clippedMean ((μ n j).map (· ^ 2)) = clippedVariance (μ n j) + clippedMean (μ n j) ^ 2 := by
    intro n j
    have h1 : ∀ x : ℝ, radialClip (x ^ 2) = ‖radialClip x‖ ^ 2 := fun x => by
      rw [norm_radialClip_sq, radialClip, levyWeight, Real.norm_of_nonneg (sq_nonneg x), smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
      rcases le_total (x ^ 2) 1 with h | h
      · rw [max_eq_left h, min_eq_right h]; simp
      · rw [max_eq_right h, min_eq_left h, inv_mul_cancel₀ (by positivity)]
    rw [clippedMean, integral_map (by fun_prop) (by fun_prop), clippedVariance]
    simp only [h1, Real.norm_eq_abs, sq_abs]
    ring
  rw [tendsto_prod_charFun_gaussian_iff hnull (hasLevyTriplet_gaussianReal 0 v),
    relative_stability_iff hnull' hpos]
  refine and_congr ⟨fun h ε hε => ?_, fun h ε hε => ?_⟩ ?_
  · simp only [normTailMass_map_sq _ hε]
    exact h _ (Real.sqrt_pos.2 hε)
  · have := h (ε ^ 2) (by positivity)
    simp only [normTailMass_map_sq _ (show 0 < ε ^ 2 by positivity), Real.sqrt_sq hε.le] at this
    exact this
  · simp only [hmean, Finset.sum_add_distrib, sub_self, clippedVarianceAlong_real, ← Finset.mul_sum]
    constructor
    · intro h
      simpa using (h.1 1).add h0
    · intro h
      refine ⟨fun t => ?_, tendsto_const_nhds⟩
      have h1 : Tendsto (fun n => ∑ j ∈ s n, clippedVariance (μ n j)) l (𝓝 v) := by simpa using h.sub h0
      convert! h1.const_mul (t ^ 2) using 2
      simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]; ring

end Stability

/-! ### Poisson limits -/

section Poisson

variable {ι J : Type*} {l : Filter ι} {μ : ι → J → Measure ℕ} [∀ n j, IsProbabilityMeasure (μ n j)]
  {s : ι → Finset J}

theorem hasLevyTriplet_poisson (r : ℝ≥0) :
    HasLevyTriplet ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) (r : ℝ) 0 (r • Measure.dirac 1) where
  nonneg t := le_rfl
  symm s t := rfl
  levyIntegrable := (levyIntegrable_of_isFiniteMeasure _).smul r
  singleton_zero := by simp
  isProbabilityMeasure := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  charFun_eq t := by
    rw [charFun_map_cast_poissonMeasure, levyExponent, integral_smul_nnreal_measure, integral_dirac]
    have h1 : ⟪(1 : ℝ), t⟫ = t := by simp
    have h2 : ⟪(r : ℝ), t⟫ = r * t := by simp [mul_comm]
    have h3 : radialClip (1 : ℝ) = 1 := radialClip_of_norm_le (by simp)
    rw [levyKernel, h3, h1, h2, NNReal.smul_def, Complex.real_smul]
    simp only [zero_apply]
    congr 1; push_cast; ring

/-- Integrals of functions that vanish at zero against an array of counts. -/
theorem tendsto_sum_integral_counts {r : ℝ}
    (h1 : Tendsto (fun n => ∑ j ∈ s n, (μ n j).real {1}) l (𝓝 r))
    (h2 : Tendsto (fun n => ∑ j ∈ s n, (μ n j).real {k | 2 ≤ k}) l (𝓝 0)) {f : ℝ → ℝ} (h0 : f 0 = 0)
    {c : ℝ} (hc : ∀ x, |f x| ≤ c) :
    Tendsto (fun n => ∑ j ∈ s n, ∫ k, f (k : ℝ) ∂(μ n j)) l (𝓝 (r * f 1)) := by
  have key : ∀ (κ : Measure ℕ) [IsProbabilityMeasure κ],
      ‖∫ k, f (k : ℝ) ∂κ - κ.real {1} * f 1‖ ≤ c * κ.real {k | 2 ≤ k} := fun κ _ => by
    have i1 : Integrable (fun k : ℕ => f k) κ :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable c (ae_of_all _ fun k => hc _)
    have i2 : Integrable (indicator ({1} : Set ℕ) fun _ => f 1) κ :=
      (integrable_const _).indicator (measurableSet_singleton _)
    have i3 : Integrable (indicator {k : ℕ | 2 ≤ k} fun _ => c) κ :=
      (integrable_const _).indicator .of_discrete
    have e1 : ∫ k, indicator ({1} : Set ℕ) (fun _ => f 1) k ∂κ = κ.real {1} * f 1 := by
      rw [integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul]
    have e2 : ∫ k, indicator {k : ℕ | 2 ≤ k} (fun _ => c) k ∂κ = c * κ.real {k | 2 ≤ k} := by
      rw [integral_indicator .of_discrete, setIntegral_const, smul_eq_mul, mul_comm]
    rw [← e1, ← e2, ← integral_sub i1 i2]
    refine norm_integral_le_of_norm_le i3 (ae_of_all _ fun k => ?_)
    rcases k with _ | _ | k
    · simp [h0]
    · simp
    · rw [indicator_of_notMem (by simp), indicator_of_mem (by simp), sub_zero]
      exact hc _
  have h3 : Tendsto (fun n => ∑ j ∈ s n, (∫ k, f (k : ℝ) ∂(μ n j) - (μ n j).real {1} * f 1)) l
      (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (norm_sum_le_of_le _ fun j _ => key (μ n j)).trans_eq
      (Finset.mul_sum _ _ _).symm) ?_
    simpa using h2.const_mul c
  have h4 := h3.add (h1.mul_const (f 1))
  simpa [Finset.sum_sub_distrib, Finset.sum_mul] using h4

/-- **Poisson limits of arrays of counts**: the row sums converge to a Poisson law iff the expected
number of ones converges to its mean and larger counts become unlikely. -/
theorem poisson_limit_iff [l.IsCountablyGenerated]
    (hnull : ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, (μ n j).real {0}ᶜ ≤ ε) (r : ℝ≥0) :
    (∀ t, Tendsto (fun n => ∏ j ∈ s n, charFun ((μ n j).map (Nat.cast : ℕ → ℝ)) t) l
      (𝓝 (charFun ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) t))) ↔
    Tendsto (fun n => ∑ j ∈ s n, (μ n j).real {1}) l (𝓝 r) ∧
      Tendsto (fun n => ∑ j ∈ s n, (μ n j).real {k | 2 ≤ k}) l (𝓝 0) := by
  have hm : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hprob : ∀ n j, IsProbabilityMeasure ((μ n j).map (Nat.cast : ℕ → ℝ)) := fun n j =>
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hnull' : IsNullArray (fun n j => (μ n j).map (Nat.cast : ℕ → ℝ)) s l := fun ε hε => by
    filter_upwards [hnull ε hε] with n hn j hj
    rw [map_measureReal_apply hm (isClosed_le continuous_const continuous_norm).measurableSet]
    refine (measureReal_mono ?_).trans (hn j hj)
    rintro k hk rfl
    have hk : ε ≤ ‖((0 : ℕ) : ℝ)‖ := hk
    simp at hk; linarith
  have hint : ∀ n (f : ℝ → ℝ), Continuous f → (∃ c, ∀ x, |f x| ≤ c) →
      ∫ x, f x ∂(∑ j ∈ s n, (μ n j).map (Nat.cast : ℕ → ℝ)) = ∑ j ∈ s n, ∫ k, f (k : ℝ) ∂(μ n j) :=
    fun n f hf ⟨c, hc⟩ => by
      rw [integral_rowSum (fun j => (μ n j).map (Nat.cast : ℕ → ℝ)) (s n) hf hc]
      exact Finset.sum_congr rfl fun j _ =>
        integral_map hm.aemeasurable hf.aestronglyMeasurable
  have hdir : ∀ f : ℝ → ℝ, ∫ x, f x ∂(r • Measure.dirac (1 : ℝ)) = r * f 1 := fun f => by
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul]
  have h3 := tendsto_prod_charFun_iff (a := fun _ => (0 : ℝ)) hnull' (hasLevyTriplet_poisson r)
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one] at h3
  rw [h3]
  constructor
  · intro h
    constructor
    · have h4 := h.away (fun x => max 0 (1 - 2 * |x - 1|)) (by fun_prop) ⟨1, fun x => by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [abs_nonneg (x - 1)])⟩ ⟨1 / 2, by norm_num, fun x hx => by
          refine max_eq_left ?_
          rw [Real.norm_eq_abs] at hx
          linarith [neg_abs_le (x - 1), le_abs_self x]⟩
      rw [hdir] at h4
      simp only [sub_self, abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one] at h4
      refine h4.congr fun n => ?_
      rw [hint n _ (by fun_prop) ⟨1, fun x => by
        rw [abs_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (by linarith [abs_nonneg (x - 1)])⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_indicator_one (measurableSet_singleton _)]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [indicator_of_notMem (by simp)]
        refine max_eq_left ?_
        push_cast
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [abs_of_nonneg (by linarith)]; linarith
    · have hb : ∀ x : ℝ, |min 1 (max 0 (x - 1))| ≤ 1 := fun x => by
        rw [abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]; exact min_le_left _ _
      have h4 := h.away (fun x => min 1 (max 0 (x - 1))) (by fun_prop) ⟨1, hb⟩
        ⟨1, one_pos, fun x hx => by
          rw [max_eq_left (by linarith [le_abs_self x, Real.norm_eq_abs x])]; simp⟩
      rw [hdir] at h4
      simp only [sub_self, max_self, min_eq_right zero_le_one, mul_zero] at h4
      refine h4.congr fun n => ?_
      rw [hint n _ (by fun_prop) ⟨1, hb⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_indicator_one .of_discrete]
      refine integral_congr_ae (ae_of_all _ fun k => ?_)
      rcases k with _ | _ | k
      · simp
      · simp
      · rw [indicator_of_mem (by simp)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast
        rw [max_eq_right (by linarith), min_eq_left (by linarith)]; rfl
  · rintro ⟨h1, h2⟩
    have htr : radialClip (1 : ℝ) = 1 := radialClip_of_norm_le (by simp)
    have htm : ∀ n j, clippedMean ((μ n j).map (Nat.cast : ℕ → ℝ)) = ∫ k, radialClip (k : ℝ) ∂(μ n j) :=
      fun n j => integral_map hm.aemeasurable (by fun_prop)
    have hmean : Tendsto (fun n => ∑ j ∈ s n, clippedMean ((μ n j).map (Nat.cast : ℕ → ℝ))) l (𝓝 r) := by
      simpa [htm, htr] using tendsto_sum_integral_counts h1 h2 radialClip_zero
        fun x : ℝ => (norm_radialClip_le_one x)
    refine ⟨by simpa using hmean, fun t => ?_, fun f hf ⟨c, hc⟩ ⟨ε, hε, h0⟩ => ?_⟩
    · have hw : Tendsto (fun n => ∑ j ∈ s n, ∫ x, ‖radialClip x‖ ^ 2 ∂((μ n j).map (Nat.cast : ℕ → ℝ))) l
          (𝓝 r) := by
        have h4 := tendsto_sum_integral_counts h1 h2 (f := fun x => ‖radialClip x‖ ^ 2) (by simp) (c := 1)
          fun x => by
            rw [abs_of_nonneg (by positivity)]
            exact pow_le_one₀ (norm_nonneg _) (norm_radialClip_le_one x)
        simp only [htr, norm_one, one_pow, mul_one] at h4
        refine h4.congr fun n => Finset.sum_congr rfl fun j _ => ?_
        exact (integral_map hm.aemeasurable
          (continuous_radialClip.norm.pow 2).aestronglyMeasurable).symm
      have hsq : Tendsto (fun n => ∑ j ∈ s n, ‖clippedMean ((μ n j).map (Nat.cast : ℕ → ℝ))‖ ^ 2) l
          (𝓝 0) := by
        have hnn : ∀ n j, 0 ≤ clippedMean ((μ n j).map (Nat.cast : ℕ → ℝ)) := fun n j => by
          rw [htm]; exact integral_nonneg fun k => radialClip_nonneg (Nat.cast_nonneg k)
        rw [Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [hmean.eventually_le_const (show (r : ℝ) < r + 1 by linarith),
          hnull'.norm_clippedMean_le (ε / (2 * (r + 1))) (by positivity)] with n h5 h6
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
        calc _ ≤ ∑ j ∈ s n, ε / (2 * (r + 1)) * clippedMean ((μ n j).map (Nat.cast : ℕ → ℝ)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have h7 := h6 j hj
              rw [Real.norm_of_nonneg (hnn n j)] at h7 ⊢
              rw [pow_two]
              exact mul_le_mul_of_nonneg_right h7 (hnn n j)
          _ ≤ ε / (2 * (r + 1)) * (r + 1) := by rw [← Finset.mul_sum]; gcongr
          _ = ε / 2 := by field_simp
          _ < ε := by linarith
      have h5 : modifiedCovariance (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (r • Measure.dirac 1) t t = t ^ 2 * (r - 0) := by
        rw [modifiedCovariance, hdir, htr]; simp; ring
      rw [h5]
      refine ((hw.sub hsq).const_mul (t ^ 2)).congr fun n => ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (clippedVarianceAlong_real _ t).symm
    · rw [hdir]
      simp only [hint _ f hf ⟨c, hc⟩]
      exact tendsto_sum_integral_counts h1 h2 (h0 0 (by simpa using hε)) hc

/-- **Poisson limits of null arrays on the line.** -/
theorem poisson_limit_real_iff [l.IsCountablyGenerated] {κ : ι → J → Measure ℝ}
    [∀ n j, IsProbabilityMeasure (κ n j)] (hnull : IsNullArray κ s l) {a : ι → ℝ} (r : ℝ≥0) :
    (∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun (κ n j) t) * exp (-(⟪a n, t⟫ * I))) l
      (𝓝 (charFun ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) t))) ↔
    ArrayLimitConditions κ s a l (r : ℝ) 0 (r • Measure.dirac 1) :=
  tendsto_prod_charFun_iff hnull (hasLevyTriplet_poisson r)

end Poisson

end InfinitelyDivisible
