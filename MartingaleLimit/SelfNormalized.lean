/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.ClockPath
import MartingaleLimit.FunctionalBrownian
import MartingaleLimit.StableSlutsky

/-!
# Self-normalized functional limit theorems with random clocks

Let `X n j` be martingale differences, and let `A n i` be a random clock, such as the sum of squares
`∑_{j < i} X n j ^ 2` or the conditional variance `∑_{j < i} E[X n j ^ 2 | ℱ n j]`. The path that
interpolates the points `(A n i / A n K, ∑_{j < i} X n j / √(A n K))` converges to a Brownian motion on
`[0, 1]`, stably, as soon as the clock is uniformly close to the sums of squares and its total
`A n K` converges in probability to a positive random variable `Q`. No assumption is made on how the
variance accumulates within a row, and `Q` does not appear in the limit.

The proof runs the martingale until the clock reaches the levels `t / (1 - t)`, `t ∈ [0, 1]`, which
gives a stable limit `W (min (t / (1 - t)) Q)`, and then applies the joint convergence theorem
`StableTendsto.map_prod` to the path and to `A n K`.

## Main statements

* `brownianPathLaw`: the law of a Brownian motion on `C([0, 1], ℝ)`; `brownianPathLaw_eq` shows that
  it does not depend on the Brownian motion.
* `stableTendsto_selfNormalizedPath`: the theorem for a general clock.
* `stableTendsto_selfNormalizedPath_sum_sq`: the clock of the sums of squares.
* `stableTendsto_selfNormalizedPath_compensator`: the clock of the conditional variances.
* `stableTendsto_selfNormalizedPath_sum_sq_of_nested`,
  `stableTendsto_selfNormalizedPath_compensator_of_nested`: nested filtrations and the full σ-field.

## References

* Hall and Heyde (1980), *Martingale Limit Theory and Its Application*, Theorem 4.1. See
  `MartingaleLimit.SelfNormalizedMartingale` for their setting of one martingale, and for Theorem 4.2.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

/-! ### The law of a Brownian path -/

/-- A finite measure `ν'` on `C([0, 1], ℝ)` is determined by its finite-dimensional marginals. -/
theorem measure_continuousMap_ext {ν ν' : Measure C(unitInterval, ℝ)} [IsFiniteMeasure ν']
    (h : ∀ N : Finset unitInterval, ν.map (fun (x : C(unitInterval, ℝ)) (i : N) => x i) =
      ν'.map fun (x : C(unitInterval, ℝ)) (i : N) => x i) : ν = ν' := by
  classical
  let D := TopologicalSpace.denseSeq unitInterval
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  let e : C(unitInterval, ℝ) → ℕ → ℝ := fun x i => x (D i)
  have hec : Continuous e := continuous_pi fun i => continuous_eval_const (D i)
  have hei : Function.Injective e := fun x y h =>
    ContinuousMap.coe_injective (hD.equalizer x.continuous y.continuous (funext fun i =>
      congrFun h i))
  have he : MeasurableEmbedding e := hec.measurableEmbedding hei
  have key : ν.map e = ν'.map e := by
    refine IsProjectiveLimit.unique (P := fun I => (ν'.map e).map I.restrict) (fun I => ?_)
      fun I => rfl
    let N : Finset unitInterval := I.image D
    let g : (N → ℝ) → I → ℝ := fun y i => y ⟨D i, Finset.mem_image_of_mem D i.2⟩
    have hg : Measurable g := by fun_prop
    have hN : Measurable fun (x : C(unitInterval, ℝ)) (i : N) => x i :=
      (continuous_pi fun i : N => continuous_eval_const (i : unitInterval)).measurable
    have h1 : ∀ ρ : Measure C(unitInterval, ℝ), (ρ.map e).map I.restrict =
        (ρ.map fun (x : C(unitInterval, ℝ)) (i : N) => x i).map g := fun ρ => by
      rw [Measure.map_map (Finset.measurable_restrict I) hec.measurable, Measure.map_map hg hN]
      rfl
    exact (h1 ν).trans ((congrArg (Measure.map g) (h N)).trans (h1 ν').symm)
  rw [← he.comap_map ν, key, he.comap_map]

section BrownianPath

variable {Ω' Ω'' : Type*} [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ}

omit mΩ' in
/-- The restriction of a process with continuous paths to `[0, 1]`. -/
def unitIntervalPath (hWc : ∀ ω', Continuous fun t => W t ω') (ω' : Ω') : C(unitInterval, ℝ) :=
  ⟨fun t => W (unitInterval.toNNReal t) ω', (hWc ω').comp (by fun_prop)⟩

theorem measurable_unitIntervalPath (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    Measurable (unitIntervalPath hWc) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => hWm _

/-- The law on `C([0, 1], ℝ)` of a process with continuous paths. For a Brownian motion it is the
Wiener measure on `[0, 1]`. -/
noncomputable def brownianPathLaw (P : Measure Ω') (hWc : ∀ ω', Continuous fun t => W t ω') :
    Measure C(unitInterval, ℝ) := P.map (unitIntervalPath hWc)

/-- The law of the path is the same for all Brownian motions. -/
theorem brownianPathLaw_eq [MeasurableSpace Ω''] {P' : Measure Ω''} {W' : ℝ≥0 → Ω'' → ℝ}
    [IsFiniteMeasure P']
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') (hW' : IsPreBrownianReal W' P')
    (hWm' : ∀ t, Measurable (W' t)) (hWc' : ∀ ω', Continuous fun t => W' t ω') :
    brownianPathLaw P hWc = brownianPathLaw P' hWc' := by
  classical
  unfold brownianPathLaw
  refine measure_continuousMap_ext fun N => ?_
  let I : Finset ℝ≥0 := N.image unitInterval.toNNReal
  let g : (I → ℝ) → N → ℝ := fun y i =>
    y ⟨unitInterval.toNNReal i, Finset.mem_image_of_mem _ i.2⟩
  have hg : Measurable g := by fun_prop
  have hN : Measurable fun (x : C(unitInterval, ℝ)) (i : N) => x i :=
    (continuous_pi fun i : N => continuous_eval_const (i : unitInterval)).measurable
  rw [Measure.map_map hN (measurable_unitIntervalPath hWm hWc),
    Measure.map_map hN (measurable_unitIntervalPath hWm' hWc')]
  have h1 : (fun (x : C(unitInterval, ℝ)) (i : N) => x i) ∘ unitIntervalPath hWc =
      g ∘ fun ω => I.restrict (W · ω) := rfl
  have h2 : (fun (x : C(unitInterval, ℝ)) (i : N) => x i) ∘ unitIntervalPath hWc' =
      g ∘ fun ω => I.restrict (W' · ω) := rfl
  rw [h1, h2, ← Measure.map_map hg (by fun_prop), ← Measure.map_map hg (by fun_prop),
    (hW.hasLaw I).map_eq, (hW'.hasLaw I).map_eq]

instance [IsProbabilityMeasure P] (hWc : ∀ ω', Continuous fun t => W t ω') :
    IsProbabilityMeasure (brownianPathLaw P hWc) :=
  inferInstanceAs (IsProbabilityMeasure (P.map (unitIntervalPath hWc)))

end BrownianPath

/-! ### The theorem for a general clock -/

section Rescale

/-- The time change `t ↦ r / (1 + r)`, `r = t q⁺`, that undoes the levels `t / (1 - t)`. -/
private noncomputable def levelTime (t : unitInterval) (q : ℝ) : unitInterval :=
  projIcc 0 1 zero_le_one (t * max q 0 / (1 + t * max q 0))

private theorem continuous_levelTime :
    Continuous fun p : unitInterval × ℝ => levelTime p.1 p.2 := by
  have h1 : Continuous fun p : unitInterval × ℝ => (p.1 : ℝ) * max p.2 0 := by fun_prop
  refine continuous_projIcc.comp (h1.div (continuous_const.add h1) fun p => ne_of_gt ?_)
  have := mul_nonneg p.1.2.1 (le_max_right p.2 0)
  linarith

private theorem clockLevel_levelTime (t : unitInterval) {q : ℝ} (hq : 0 < q) :
    clockLevel q (levelTime t q) = t * q := by
  have h0 : 0 ≤ (t : ℝ) * q := mul_nonneg t.2.1 hq.le
  have h1 : (levelTime t q : ℝ) = t * q / (1 + t * q) := by
    unfold levelTime
    rw [max_eq_left hq.le, projIcc_of_mem]
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; linarith⟩
  rw [h1]
  exact clockLevel_div_one_add hq h0 (mul_le_of_le_one_left hq.le t.2.2)

attribute [local irreducible] levelTime

private theorem continuous_rescale_apply (x : C(unitInterval, ℝ)) (q c : ℝ) :
    Continuous fun t : unitInterval => c * x (levelTime t q) := by
  have h1 : Continuous fun t : unitInterval => (t, q) := by fun_prop
  have h2 : Continuous fun t : unitInterval => levelTime t q := continuous_levelTime.comp h1
  have h3 : Continuous fun t : unitInterval => x (levelTime t q) := x.continuous.comp h2
  exact h3.const_mul c

/-- Rescaling of a path in the levels `t / (1 - t)` to a path in the fraction of the total clock. -/
private noncomputable def rescalePath (p : C(unitInterval, ℝ) × (ℝ × ℝ)) : C(unitInterval, ℝ) :=
  ⟨fun t => p.2.2 * p.1 (levelTime t p.2.1), continuous_rescale_apply p.1 p.2.1 p.2.2⟩

private theorem continuous_rescalePath : Continuous rescalePath := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : (C(unitInterval, ℝ) × (ℝ × ℝ)) × unitInterval =>
    q.1.2.2 * q.1.1 (levelTime q.2 q.1.2.1)
  have h1 : Continuous fun p : C(unitInterval, ℝ) × unitInterval => p.1 p.2 := continuous_eval
  have h2 : Continuous fun q : (C(unitInterval, ℝ) × (ℝ × ℝ)) × unitInterval => (q.2, q.1.2.1) := by
    fun_prop
  have h3 : Continuous fun q : (C(unitInterval, ℝ) × (ℝ × ℝ)) × unitInterval => q.1.2.2 := by
    fun_prop
  have h4 : Continuous fun q : (C(unitInterval, ℝ) × (ℝ × ℝ)) × unitInterval =>
      (q.1.1, levelTime q.2 q.1.2.1) :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_levelTime.comp h2)
  exact h3.mul (h1.comp h4)

end Rescale

variable {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X A : ι → ℕ → Ω → ℝ}
  [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω' → ℝ}

omit [IsProbabilityMeasure μ] in
theorem measurable_selfNormalizedPath {a x : ℕ → Ω → ℝ} (ha : ∀ j, Measurable (a j))
    (hx : ∀ j, Measurable (x j)) (k : ℕ) :
    Measurable fun ω => selfNormalizedPath (fun j => a j ω) (fun j => x j ω) k := by
  refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
  simp only [selfNormalizedPath_apply, clockedSum, smul_eq_mul]
  fun_prop

/-- **Self-normalized functional central limit theorem for a general clock.** Let `X n j` be
integrable real martingale differences that satisfy the conditional `L¹` Lindeberg condition. Let
`A n i` be an adapted clock with `0 = A n 0 ≤ A n 1 ≤ ⋯` that stands still only where `X n j = 0`, and
suppose that it is uniformly close to the sums of squares:
`max_{i ≤ K n} |∑_{j < i} X n j ^ 2 - A n i| → 0` in probability. If `A n (K n) → Q` in probability,
where `Q` is measurable for the limit σ-field and almost surely positive, then the interpolation of
the points `(A n i / A n (K n), ∑_{j < i} X n j / √(A n (K n)))` converges stably in `C([0, 1], ℝ)` to a
Brownian motion that is independent of the limit σ-field. -/
theorem stableTendsto_selfNormalizedPath [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    (hAm : ∀ n j, StronglyMeasurable[ℱ n j] (A n j)) (hA0 : ∀ n ω, A n 0 ω = 0)
    (hAmono : ∀ n ω, Monotone fun j => A n j ω)
    (hAX : ∀ n, ∀ᵐ ω ∂μ, ∀ j < K n, A n j ω = A n (j + 1) ω → X n j ω = 0)
    (hA : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ i ≤ K n,
      ε ≤ |∑ j ∈ Finset.range i, X n j ω ^ 2 - A n i ω|}) l (𝓝 0))
    {Q : Ω → ℝ} (hQm : Measurable[limitSigmaAlgebra ℱ l] Q) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n => A n (K n)) l Q) (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n)) l
      (@Kernel.const Ω C(unitInterval, ℝ) (limitSigmaAlgebra ℱ l) _ (brownianPathLaw P hWc)) := by
  have hXms : ∀ n j, Measurable (X n j) := fun n j => ((hXm n j).mono ((ℱ n).le _)).measurable
  have hAms : ∀ n j, Measurable (A n j) := fun n j => ((hAm n j).mono ((ℱ n).le _)).measurable
  have hpos : ∀ n j ω, 0 ≤ A n j ω := fun n j ω => (hA0 n ω).ge.trans (hAmono n ω (Nat.zero_le j))
  have hmax : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0) :=
    fun ε hε => (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).1
      (hL.tendsto_max hX hε)
  -- the martingale run until the clock reaches the levels `t / (1 - t)`
  let T : ι → unitInterval → Ω → ℕ := fun n t ω => levelIndex (fun j => A n j ω) (K n) t
  let S : ι → Ω → C(unitInterval, ℝ) := fun n ω =>
    ⟨fun t => clockedSum (fun j => A n j ω) (fun j => X n j ω) (K n) (clockLevel (A n (K n) ω) t),
      (continuous_clockedSum _ _ _).comp (continuous_clockLevel (hpos n (K n) ω))⟩
  have hSm : ∀ n, Measurable (S n) := fun n => by
    refine ContinuousMap.measurable_iff_eval.2 fun t => ?_
    change Measurable fun ω => clockedSum (fun j => A n j ω) (fun j => X n j ω) (K n)
      (clockLevel (A n (K n) ω) t)
    simp only [clockedSum, clockLevel, smul_eq_mul]
    fun_prop
  let C : unitInterval → Ω → ℝ≥0 := fun t ω => (clockLevel (max (Q ω) 0) t).toNNReal
  have hCm : ∀ t, Measurable[limitSigmaAlgebra ℱ l] (C t) := fun t => by
    have : Measurable fun q : ℝ => (clockLevel (max q 0) t).toNNReal := by
      simp only [clockLevel]; fun_prop
    exact this.comp hQm
  have hCc : ∀ ω, Continuous fun t => C t ω := fun ω =>
    continuous_real_toNNReal.comp (continuous_clockLevel (le_max_right _ _))
  have hCa : ∀ t ω, (C t ω : ℝ) = clockLevel (max (Q ω) 0) t := fun t ω =>
    Real.coe_toNNReal _ (clockLevel_nonneg (le_max_right _ _) t.2.1)
  have hS : StableTendsto μ S l (timeChangeKernel P hWm hWc hCm hCc) := by
    refine stableTendsto_timeChange_of_stopping (T := T) hXm hX hmd hL (fun n t j => ?_)
      (fun n ω s t hst => levelIndex_mono (fun j => hpos n j ω) hst)
      (fun n ω => levelIndex_le _ _ _) hW hWm hWc hCm hCc (fun t => ?_)
      (fun n => (hSm n).aemeasurable) fun ε hε => ?_
    · have e : {ω | T n t ω ≤ j} = ({ω | j < K n} ∩ {ω | (1 - (t : ℝ)) * A n j ω < t})ᶜ := by
        ext ω
        rw [mem_compl_iff, mem_ofPred_eq, ← not_lt]
        exact not_congr (lt_levelIndex_iff (hAmono n ω) t.2.2)
      rw [e]
      exact ((@MeasurableSet.const Ω (ℱ n j) _).inter
        (((hAm n j).measurable.const_mul _) measurableSet_Iio)).compl
    · -- the sums of squares
      have h1 : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (T n t ω), X n j ω ^ 2 -
          clockLevel (A n (K n) ω) t) l 0 := by
        rw [tendstoInMeasure_iff_norm]
        intro ε hε
        have hδ : 0 < ε / 8 := by positivity
        have h2 := (hA (ε / 8) hδ).add (hmax (√(ε / 8)) (Real.sqrt_pos.2 hδ))
        rw [add_zero] at h2
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
          (fun _ => zero_le) fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le, not_lt] at hcon
        obtain ⟨h3, h4⟩ := hcon
        have h5 := h3 _ (levelIndex_le (fun j => A n j ω) (K n) t)
        have h6 := abs_levelIndex_sub_le (K := K n) (hAmono n ω) (hA0 n ω) t.2.1 t.2.2
          (δ := 3 * (ε / 8)) (by positivity) fun j hj => by
            have h7 := abs_lt.1 (h3 j hj.le)
            have h8 := abs_lt.1 (h3 (j + 1) hj)
            rw [Finset.sum_range_succ] at h8
            have h9 : X n j ω ^ 2 ≤ ε / 8 := by
              rw [← sq_abs, ← Real.sq_sqrt hδ.le]
              exact pow_le_pow_left₀ (abs_nonneg _) (h4 j hj) 2
            linarith [h7.1, h7.2, h8.1, h8.2]
        have h7 : ε ≤ |∑ j ∈ Finset.range (T n t ω), X n j ω ^ 2 - clockLevel (A n (K n) ω) t| := by
          simpa using hω
        have h8 := abs_sub_le (∑ j ∈ Finset.range (T n t ω), X n j ω ^ 2) (A n (T n t ω) ω)
          (clockLevel (A n (K n) ω) t)
        change |A n (T n t ω) ω - _| ≤ _ at h6
        change |_ - A n (T n t ω) ω| < _ at h5
        linarith
      have h2 : TendstoInMeasure μ (fun n ω => clockLevel (A n (K n) ω) t) l
          fun ω => clockLevel (max (Q ω) 0) t := by
        refine tendstoInMeasure_of_norm_sub_le hQ.norm_sub (Eventually.of_forall fun n => ?_)
        filter_upwards [hQ0] with ω hω
        rw [max_eq_left hω.le]
        exact abs_clockLevel_sub_le (hpos _ _ _) hω.le t.2.1 t.2.2
      have h3 := h1.add h2
      simp only [sub_add_cancel, Pi.zero_apply, zero_add] at h3
      simpa only [hCa] using h3
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hmax (ε / 2) (by positivity)) (fun _ => zero_le) fun n => measure_mono_ae ?_
      filter_upwards [hAX n] with ω hω
      rintro ⟨t, ht⟩
      by_contra hcon
      have hcon' : ∀ j < K n, ‖X n j ω‖ ≤ ε / 2 := fun j hj =>
        not_lt.1 fun h => hcon ⟨j, hj, h⟩
      have h1 := norm_clockedSum_sub_le (K := K n) (x := fun j => X n j ω) (hAmono n ω) (hA0 n ω)
        t.2.1 t.2.2 hω (by positivity) hcon'
      rw [dist_eq_norm] at ht
      exact absurd (ht.trans h1) (by linarith)
  -- the total clock and its inverse square root
  have hΦ : Measurable fun x : ℝ => (√x)⁻¹ := by fun_prop
  have hV : TendstoInMeasure μ (fun n ω => (A n (K n) ω, (√(A n (K n) ω))⁻¹)) l
      fun ω => (Q ω, (√(Q ω))⁻¹) := by
    have h1 := tendstoInMeasure_comp_of_continuousAt (fun n => (hAms n (K n)).aemeasurable) hQ hΦ
      (hQ0.mono fun ω hω => (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.2 hω).ne')
    intro ε hε
    have h2 := (hQ ε hε).add (h1 ε hε)
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    have hω' : ε ≤ max (edist (A n (K n) ω) (Q ω)) (edist (√(A n (K n) ω))⁻¹ (√(Q ω))⁻¹) := hω
    exact le_max_iff.1 hω'
  have key := hS.map_prod (κ' := @Kernel.const Ω C(unitInterval, ℝ) (limitSigmaAlgebra ℱ l) _
      (brownianPathLaw P hWc)) (V := fun ω => (Q ω, (√(Q ω))⁻¹)) limitSigmaAlgebra_le (fun n => (hSm n).aemeasurable)
    (hQm.prodMk (hΦ.comp hQm))
    (fun n => ((hAms n (K n)).prodMk (hΦ.comp (hAms n (K n)))).aemeasurable) hV
    continuous_rescalePath ?_
  · have e : (fun n ω => selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n)) =
        fun n ω => rescalePath (S n ω, (A n (K n) ω, (√(A n (K n) ω))⁻¹)) := by
      funext n ω
      ext t
      symm
      change (√(A n (K n) ω))⁻¹ * clockedSum (fun j => A n j ω) (fun j => X n j ω) (K n)
        (clockLevel (A n (K n) ω) (levelTime t (A n (K n) ω))) =
          (√(A n (K n) ω))⁻¹ * clockedSum (fun j => A n j ω) (fun j => X n j ω) (K n)
            (t * A n (K n) ω)
      rcases (hpos n (K n) ω).eq_or_lt with h | h
      · rw [← h]; simp
      · rw [clockLevel_levelTime t h]
    rw [e]
    exact key
  · -- the limit, by Brownian scaling
    filter_upwards [hQ0] with ω hω
    have hq : (Q ω).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hω).ne'
    have hW' := hW.smul hq
    have hWc' : ∀ ω', Continuous fun t =>
        (√((Q ω).toNNReal : ℝ))⁻¹ * W ((Q ω).toNNReal * t) ω' := fun ω' =>
      continuous_const.mul ((hWc ω').comp (by fun_prop))
    rw [Kernel.const_apply, brownianPathLaw_eq hW hWm hWc hW' (fun t => (hWm _).const_mul _) hWc',
      timeChangeKernel_apply, Measure.map_map (by
        exact (continuous_rescalePath.comp (by fun_prop)).measurable)
        (measurable_timeChangePath_mk hWm hWc hCc ω)]
    unfold brownianPathLaw
    congr 1
    funext ω'
    ext t
    change (√((Q ω).toNNReal : ℝ))⁻¹ * W ((Q ω).toNNReal * unitInterval.toNNReal t) ω' =
      (√(Q ω))⁻¹ * W (C (levelTime t (Q ω)) ω) ω'
    have h1 : C (levelTime t (Q ω)) ω = (Q ω).toNNReal * unitInterval.toNNReal t := by
      ext
      rw [hCa, max_eq_left hω.le, clockLevel_levelTime t hω, NNReal.coe_mul,
        Real.coe_toNNReal _ hω.le, mul_comm]
      rfl
    rw [h1, Real.coe_toNNReal _ hω.le]

/-! ### The clocks of the sums of squares and of the conditional variances -/

/-- **Self-normalization by the sums of squares.** Let `X n j` be integrable real martingale
differences that satisfy the conditional `L¹` Lindeberg condition, and let
`∑_{j < K n} X n j ^ 2 → Q` in probability, where `Q` is measurable for the limit σ-field and almost
surely positive. With `U n i = ∑_{j < i} X n j ^ 2`, the interpolation of the points
`(U n i / U n (K n), ∑_{j < i} X n j / √(U n (K n)))` converges stably in `C([0, 1], ℝ)` to a Brownian
motion that is independent of the limit σ-field. Compare Theorem 4.1 of Hall and Heyde (1980). -/
theorem stableTendsto_selfNormalizedPath_sum_sq [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {Q : Ω → ℝ} (hQm : Measurable[limitSigmaAlgebra ℱ l] Q) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) l Q)
    (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => selfNormalizedPath
        (fun i => ∑ j ∈ Finset.range i, X n j ω ^ 2) (fun j => X n j ω) (K n)) l
      (@Kernel.const Ω C(unitInterval, ℝ) (limitSigmaAlgebra ℱ l) _ (brownianPathLaw P hWc)) := by
  refine stableTendsto_selfNormalizedPath (A := fun n i ω => ∑ j ∈ Finset.range i, X n j ω ^ 2)
    hXm hX hmd hL (fun n j => stronglyMeasurable_partialSum (X := fun j ω => X n j ω ^ 2)
      (fun j => (hXm n j).pow 2) j) (fun n ω => by simp)
    (fun n ω => sum_range_mono_of_nonneg fun j => sq_nonneg _)
    (fun n => ae_of_all _ fun ω j _ h => ?_) (fun ε hε => ?_) hQm hQ0 hQ hW hWm hWc
  · rw [Finset.sum_range_succ] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · refine tendsto_const_nhds.congr fun n => ?_
    simp [not_le.2 hε]

private theorem stronglyMeasurable_max_zero {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : StronglyMeasurable f) : StronglyMeasurable fun ω => max 0 (f ω) :=
  stronglyMeasurable_const.sup hf

omit [IsProbabilityMeasure μ] in
/-- The nonnegative version of the conditional variances, whose partial sums increase for every
`ω`. -/
theorem ae_sum_max_condExp_eq {ℱ : Filtration ℕ mΩ} (X : ℕ → Ω → ℝ) :
    ∀ᵐ ω ∂μ, ∀ i, ∑ j ∈ Finset.range i, max 0 ((μ[fun ω => X j ω ^ 2 | ℱ j]) ω) =
      compensator (fun j ω => X j ω ^ 2) ℱ μ i ω := by
  filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => X j ω ^ 2)
    fun _ _ => sq_nonneg _] with ω h i
  exact Finset.sum_congr rfl fun j _ => max_eq_right (h j)

/-- The hypotheses of the general theorem for the clock of the conditional variances. -/
theorem tendsto_condVar_clock
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hL : CondLindeberg X ℱ K μ l) {Q : Ω → ℝ} (hQm : AEMeasurable Q μ)
    (hQ : TendstoInMeasure μ (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) l Q) :
    (∀ n, ∀ᵐ ω ∂μ, ∀ j < K n, ∑ i ∈ Finset.range j, max 0 ((μ[fun ω => X n i ω ^ 2 | ℱ n i]) ω) =
      ∑ i ∈ Finset.range (j + 1), max 0 ((μ[fun ω => X n i ω ^ 2 | ℱ n i]) ω) → X n j ω = 0) ∧
    ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ i ≤ K n, ε ≤ |∑ j ∈ Finset.range i, X n j ω ^ 2 -
      ∑ j ∈ Finset.range i, max 0 ((μ[fun ω => X n j ω ^ 2 | ℱ n j]) ω)|}) l (𝓝 0) := by
  constructor
  · intro n
    filter_upwards [ae_all_iff.2 fun j => ae_eq_zero_of_condExp_sq_eq_zero ((ℱ n).le j) (hX n j),
      ae_condExp_nonneg (μ := μ) (ℱ := ℱ n) (Z := fun j ω => X n j ω ^ 2)
        fun _ _ => sq_nonneg _] with ω h1 h2 j _ h3
    rw [Finset.sum_range_succ, max_eq_right (h2 j)] at h3
    exact h1 j (by linarith)
  · intro ε hε
    have h1 := tendsto_measure_exists_sum_sub_compensator (μ := μ) (l := l) (ℱ := ℱ) (K := K)
      (Z := fun n j ω => X n j ω ^ 2) (fun n j => (hXm n j).pow 2)
      (fun n j => (hX n j).integrable_sq) (fun _ _ _ => sq_nonneg _) (fun δ hδ => by
        have h := hL (√δ) (Real.sqrt_pos.2 hδ)
        have e : ∀ n j, {ω | √δ < |X n j ω|} = {ω | δ < X n j ω ^ 2} := fun n j => by
          ext ω
          rw [mem_ofPred_eq, mem_ofPred_eq, ← sq_abs (X n j ω), ← Real.sqrt_lt_sqrt_iff hδ.le,
            Real.sqrt_sq (abs_nonneg _)]
        simpa only [e] using h) (hQ.boundedAbove hQm) hε
    refine h1.congr fun n => measure_congr ?_
    filter_upwards [ae_sum_max_condExp_eq (μ := μ) (ℱ := ℱ n) (X n)] with ω hω
    refine exists_congr fun i => and_congr_right fun _ => ?_
    rw [hω i]

/-- **Self-normalization by the conditional variances.** Let `X n j` be square-integrable real
martingale differences that satisfy the conditional Lindeberg condition, and let
`V n i = ∑_{j < i} E[X n j ^ 2 | ℱ n j]` with `V n (K n) → Q` in probability, where `Q` is measurable for
the limit σ-field and almost surely positive. Then the interpolation of the points
`(V n i / V n (K n), ∑_{j < i} X n j / √(V n (K n)))` converges stably in `C([0, 1], ℝ)` to a Brownian
motion that is independent of the limit σ-field. -/
theorem stableTendsto_selfNormalizedPath_compensator [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ l)
    {Q : Ω → ℝ} (hQm : Measurable[limitSigmaAlgebra ℱ l] Q) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) l Q)
    (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => selfNormalizedPath
        (fun i => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ i ω) (fun j => X n j ω) (K n)) l
      (@Kernel.const Ω C(unitInterval, ℝ) (limitSigmaAlgebra ℱ l) _ (brownianPathLaw P hWc)) := by
  have hc := tendsto_condVar_clock hXm hX hL (hQm.mono limitSigmaAlgebra_le le_rfl).aemeasurable hQ
  have hae := fun n => ae_sum_max_condExp_eq (μ := μ) (ℱ := ℱ n) (X n)
  have key := stableTendsto_selfNormalizedPath
    (A := fun n i ω => ∑ j ∈ Finset.range i, max 0 ((μ[fun ω => X n j ω ^ 2 | ℱ n j]) ω))
    hXm (fun n j => (hX n j).integrable one_le_two) hmd (hL.condLindebergL1 hX)
    (fun n j => Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      ((stronglyMeasurable_max_zero stronglyMeasurable_condExp).mono
        ((ℱ n).mono (Finset.mem_range.1 hi).le))) (fun n ω => by simp)
    (fun n ω => sum_range_mono_of_nonneg fun j => le_max_left _ _) hc.1 hc.2 hQm hQ0
    (hQ.congr' (Eventually.of_forall fun n => (hae n).mono fun ω hω => (hω (K n)).symm)
      (ae_of_all _ fun _ => rfl)) hW hWm hWc
  refine key.congr_ae (Eventually.of_forall fun n => ?_)
  filter_upwards [hae n] with ω hω
  simp only [hω]

/-! ### Nested filtrations -/

/-- **Self-normalized functional central limit theorem for nested filtrations and a general
clock.** If `ℱ n k ≤ ℱ (n + 1) k`, the convergence is stable relative to the full σ-field, so the
Brownian motion is independent of everything on `Ω`, and the limit `Q` of `A n (K n)` needs no
measurability assumption. -/
theorem stableTendsto_selfNormalizedPath_of_nested {ℱ : ℕ → Filtration ℕ mΩ} {K : ℕ → ℕ}
    {X A : ℕ → ℕ → Ω → ℝ} (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k)
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ atTop)
    (hAm : ∀ n j, StronglyMeasurable[ℱ n j] (A n j)) (hA0 : ∀ n ω, A n 0 ω = 0)
    (hAmono : ∀ n ω, Monotone fun j => A n j ω)
    (hAX : ∀ n, ∀ᵐ ω ∂μ, ∀ j < K n, A n j ω = A n (j + 1) ω → X n j ω = 0)
    (hA : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ i ≤ K n,
      ε ≤ |∑ j ∈ Finset.range i, X n j ω ^ 2 - A n i ω|}) atTop (𝓝 0))
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n => A n (K n)) atTop Q) (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => selfNormalizedPath (fun j => A n j ω) (fun j => X n j ω) (K n)) atTop
      (Kernel.const Ω (brownianPathLaw P hWc)) := by
  have hle : ∀ n k, ℱ n k ≤ limitSigmaAlgebra ℱ atTop :=
    le_limitSigmaAlgebra_of_nested fun k => monotone_nat_of_le_succ fun n => hnest n k
  obtain ⟨Q', hQm, hQQ⟩ := exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure
    (Eventually.of_forall fun n => (hAm n (K n)).mono (hle n _)) hQ
  have h := stableTendsto_selfNormalizedPath hXm hX hmd hL hAm hA0 hAmono hAX hA hQm.measurable
    (by filter_upwards [hQ0, hQQ] with ω h1 h2; rwa [← h2]) (hQ.congr_right hQQ) hW hWm hWc
  exact (h.lift limitSigmaAlgebra_le (Eventually.of_forall fun n => measurable_selfNormalizedPath
    (mΩ := limitSigmaAlgebra ℱ atTop) (fun j => ((hAm n j).mono (hle n _)).measurable)
    (fun j => ((hXm n j).mono (hle n _)).measurable) _)).congr_kernel (ae_of_all _ fun _ => rfl)

/-- **Self-normalization by the sums of squares, nested filtrations.** If `ℱ n k ≤ ℱ (n + 1) k`, the
conditional `L¹` Lindeberg condition holds, and `∑_{j < K n} X n j ^ 2 → Q > 0` in probability, then the
self-normalized path converges to a Brownian motion stably relative to the full σ-field. -/
theorem stableTendsto_selfNormalizedPath_sum_sq_of_nested {ℱ : ℕ → Filtration ℕ mΩ} {K : ℕ → ℕ}
    {X : ℕ → ℕ → Ω → ℝ} (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k)
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ atTop)
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω ^ 2) atTop Q)
    (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => selfNormalizedPath
        (fun i => ∑ j ∈ Finset.range i, X n j ω ^ 2) (fun j => X n j ω) (K n)) atTop
      (Kernel.const Ω (brownianPathLaw P hWc)) := by
  refine stableTendsto_selfNormalizedPath_of_nested
    (A := fun n i ω => ∑ j ∈ Finset.range i, X n j ω ^ 2) hnest
    hXm hX hmd hL (fun n j => stronglyMeasurable_partialSum (X := fun j ω => X n j ω ^ 2)
      (fun j => (hXm n j).pow 2) j) (fun n ω => by simp)
    (fun n ω => sum_range_mono_of_nonneg fun j => sq_nonneg _)
    (fun n => ae_of_all _ fun ω j _ h => ?_) (fun ε hε => ?_) hQ0 hQ hW hWm hWc
  · rw [Finset.sum_range_succ] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  · refine tendsto_const_nhds.congr fun n => ?_
    simp [not_le.2 hε]

/-- **Self-normalization by the conditional variances, nested filtrations.** If
`ℱ n k ≤ ℱ (n + 1) k`, the conditional Lindeberg condition holds, and
`∑_{j < K n} E[X n j ^ 2 | ℱ n j] → Q > 0` in probability, then the self-normalized path converges to a
Brownian motion stably relative to the full σ-field. -/
theorem stableTendsto_selfNormalizedPath_compensator_of_nested {ℱ : ℕ → Filtration ℕ mΩ}
    {K : ℕ → ℕ} {X : ℕ → ℕ → Ω → ℝ} (hnest : ∀ n k, ℱ n k ≤ ℱ (n + 1) k)
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindeberg X ℱ K μ atTop)
    {Q : Ω → ℝ} (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hQ : TendstoInMeasure μ
      (fun n => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ (K n)) atTop Q)
    (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') :
    StableTendsto μ (fun n ω => selfNormalizedPath
        (fun i => compensator (fun j ω => X n j ω ^ 2) (ℱ n) μ i ω) (fun j => X n j ω) (K n)) atTop
      (Kernel.const Ω (brownianPathLaw P hWc)) := by
  have hc := tendsto_condVar_clock hXm hX hL
    (hQ.aemeasurable fun _ => (measurable_compensator _).aemeasurable) hQ
  have hae := fun n => ae_sum_max_condExp_eq (μ := μ) (ℱ := ℱ n) (X n)
  have key := stableTendsto_selfNormalizedPath_of_nested
    (A := fun n i ω => ∑ j ∈ Finset.range i, max 0 ((μ[fun ω => X n j ω ^ 2 | ℱ n j]) ω)) hnest
    hXm (fun n j => (hX n j).integrable one_le_two) hmd (hL.condLindebergL1 hX)
    (fun n j => Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      ((stronglyMeasurable_max_zero stronglyMeasurable_condExp).mono
        ((ℱ n).mono (Finset.mem_range.1 hi).le))) (fun n ω => by simp)
    (fun n ω => sum_range_mono_of_nonneg fun j => le_max_left _ _) hc.1 hc.2 hQ0
    (hQ.congr' (Eventually.of_forall fun n => (hae n).mono fun ω hω => (hω (K n)).symm)
      (ae_of_all _ fun _ => rfl)) hW hWm hWc
  refine key.congr_ae (Eventually.of_forall fun n => ?_)
  filter_upwards [hae n] with ω hω
  simp only [hω]

end MartingaleLimit
