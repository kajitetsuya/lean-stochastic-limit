/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.Nested
import LongRunVariance.Stationary
import MartingaleLimit.StationaryCLT

/-!
# Functional central limit theorem for stationary sequences

Let `X t = f ∘ T^[t]` be a stationary sequence that is short-range dependent, for example one that
satisfies Hannan's condition. Without ergodicity, the interpolated partial sums converge stably to
`t ↦ W (t V)`, where `V` is the long-run variance given the invariant σ-algebra. The same `V` is the
limit of the kernel estimators of `LongRunVariance`, so that studentizing removes it.

The functions `f` need not be measurable for the past of the filtration, in contrast to the theorem under
the condition of Maxwell and Woodroofe in `MartingaleLimit`.

## Main results

* `hasLongRunLimit_stationary`: the long-run variances up to `n t` converge to `t V`.
* `exists_stableTendsto_stationary`: the functional central limit theorem, stable form.
* `exists_stableTendsto_of_hannan`: under Hannan's condition.
* `tendstoInDistribution_stationary_brownian`: ergodic sequences of random vectors.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Rows of different lengths of a stationary sequence differ by a factor. -/
theorem lagForm_normalizedRow_eq (X : ℤ → Ω → E) (B : E →L[ℝ] E →L[ℝ] G) (n m : ℕ) (h : ℤ) (ω : Ω) :
    lagForm (Finset.Ico 0 (m : ℤ)) h B (fun t => normalizedRow X n t ω) =
      ((m : ℝ) / n) • lagForm (Finset.Ico 0 (m : ℤ)) h B (fun t => normalizedRow X m t ω) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [lagForm]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : ∀ k : ℕ, (√(k : ℝ))⁻¹ * (√(k : ℝ))⁻¹ = (k : ℝ)⁻¹ := fun k => by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg k)]
  simp only [lagForm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · simp only [normalizedRow, map_smul, _root_.smul_apply, smul_smul, hs]
    congr 1
    field_simp
  · simp

theorem tendsto_floor_linearClock_div (t : unitInterval) :
    Tendsto (fun n : ℕ => (⌊linearClock n t⌋₊ : ℝ) / n) atTop (𝓝 t) := by
  have h1 := (tendsto_nat_floor_mul_div_atTop t.2.1).comp tendsto_natCast_atTop_atTop (α := ℕ)
  refine h1.congr fun n => ?_
  have : linearClock n t = t * n := mul_comm _ _
  rw [this]; rfl

/-- The long-run variance is unique up to null sets. -/
theorem _root_.LongRunVariance.IsLongRunVariance.ae_eq {B : E →L[ℝ] E →L[ℝ] G} {f : Ω → E} {V V' : Ω → G}
    (hV : IsLongRunVariance T μ B f V) (hV' : IsLongRunVariance T μ B f V') : V =ᵐ[μ] V' := by
  have h1 : ∀ {V}, IsLongRunVariance T μ B f V → TendstoInMeasure μ
      (bartlettSum fun h => μ[lagProduct T B f h | MeasurableSpace.invariants T]) atTop V := fun hV => by
    have h2 := TendstoInProb.of_tendsto_integral_norm (μ := fun _ : ℕ => μ) (fun M =>
      (integrable_bartlettSum (fun h => integrable_condExp) M).sub hV.integrable) hV.tendsto
    rw [tendstoInMeasure_iff_norm]
    exact h2
  exact tendstoInMeasure_ae_unique (h1 hV) (h1 hV')

/-- **The long-run variances up to `n t`** of a stationary sequence converge to `t V`, without
ergodicity. -/
theorem hasLongRunLimit_stationary (hT : MeasurePreserving T μ μ) {X : ℤ → Ω → E} {f : Ω → E}
    (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ) {B : E →L[ℝ] E →L[ℝ] G} {V : Ω → G}
    (hV : IsLongRunVariance T μ B f V) (t : unitInterval) :
    HasLongRunLimit atTop (fun _ : ℕ => μ) (fun n => Finset.Ico 0 (⌊linearClock n t⌋₊ : ℤ))
      (normalizedRow X) B fun _ ω => (t : ℝ) • V ω := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  set Γ : ℤ → Ω → G := fun h => μ[lagProduct T B f h | MeasurableSpace.invariants T]
  have hΓi : ∀ h, Integrable (Γ h) μ := fun h => integrable_condExp
  have hXm : ∀ (n m : ℕ), ∀ s ∈ Finset.Ico 0 (m : ℤ), MemLp (normalizedRow X n s) 2 μ := by
    intro n m s hs
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 hs).1
    refine MemLp.const_smul ?_ (√(n : ℝ))⁻¹
    have := memLp_comp_iterate hT hf u
    rwa [← funext (hX u)] at this
  refine hasLongRunLimit_of_lag (Γ := fun _ h ω => (t : ℝ) • Γ h ω) (fun h => ?_) fun ε hε δ hδ => ?_
  · refine .of_tendsto_integral_norm (fun n => (integrable_lagForm h B (hXm n _)).sub
      ((hΓi h).smul _)) ?_
    have hlim := tendsto_floor_linearClock_div t
    set m : ℕ → ℕ := fun n => ⌊linearClock n t⌋₊
    set A : ℕ → ℝ := fun k => ∫ ω, ‖lagForm (Finset.Ico 0 (k : ℤ)) h B (fun t => normalizedRow X k t ω) -
      Γ h ω‖ ∂μ
    have hA : Tendsto A atTop (𝓝 0) := tendsto_integral_norm_lagForm_stationary hT hX hf h B
    have h1 : Tendsto (fun n => ((m n : ℝ) / n) * A (m n)) atTop (𝓝 0) := by
      rcases t.2.1.eq_or_lt with h0 | h0
      · have : ∀ n, m n = 0 := fun n => by
          have : linearClock n t = n * t := rfl
          simp only [m, this, ← h0, mul_zero, Nat.floor_zero]
        simp [this]
      · have h2 : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const h0)
        simpa using hlim.mul (hA.comp h2)
    have h3 := h1.add ((tendsto_iff_norm_sub_tendsto_zero.1 hlim).mul_const (∫ ω, ‖Γ h ω‖ ∂μ))
    rw [zero_mul, add_zero] at h3
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) h3
    have i1 := ((integrable_lagForm h B (hXm (m n) (m n))).sub (hΓi h)).norm.const_mul ((m n : ℝ) / n)
    have i2 := (hΓi h).norm.const_mul ‖(m n : ℝ) / n - t‖
    refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (i1.add i2)
      (.of_forall fun ω => ?_)).trans (le_of_eq ?_)
    swap
    · refine (integral_add i1 i2).trans ?_
      rw [integral_const_mul, integral_const_mul]; rfl
    beta_reduce
    rw [lagForm_normalizedRow_eq]
    have e : ((m n : ℝ) / n) • lagForm (Finset.Ico 0 (m n : ℤ)) h B (fun t => normalizedRow X (m n) t ω) -
        (t : ℝ) • Γ h ω = ((m n : ℝ) / n) • (lagForm (Finset.Ico 0 (m n : ℤ)) h B
          (fun t => normalizedRow X (m n) t ω) - Γ h ω) + ((m n : ℝ) / n - t) • Γ h ω := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (norm_smul _ _).le)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
  · obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
      obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
      exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
    filter_upwards [hV.tendsto.eventually (gt_mem_nhds (show 0 < r * ε by positivity))] with M hM
    refine .of_forall fun n => ?_
    refine (measure_mono fun ω hω => ?_).trans ((meas_ge_le_ofReal_integral_div
      ((integrable_bartlettSum hΓi M).sub hV.integrable) hε).trans ((ENNReal.ofReal_le_ofReal
        ((div_le_iff₀ hε).2 hM.le)).trans hr))
    have e : ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • (t : ℝ) • Γ h ω - (t : ℝ) • V ω =
        (t : ℝ) • (bartlettSum Γ M ω - V ω) := by
      simp only [bartlettSum, smul_sub, Finset.smul_sum, smul_comm (t : ℝ)]
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [e, norm_smul, Real.norm_of_nonneg t.2.1] at hω
    exact hω.trans (mul_le_of_le_one_left (norm_nonneg _) t.2.2)

theorem uniformlyNegligible_stationary (A : ℝ) :
    UniformlyNegligible atTop (fun n : ℕ => Finset.Ico 0 (n : ℤ)) fun n _ => A * (√(n : ℝ))⁻¹ := by
  intro ε hε
  have h : Tendsto (fun n : ℕ => A * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)) : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0)).const_mul A
  exact (h.eventually (ge_mem_nhds hε)).mono fun n hn _ _ => hn

theorem monotone_linearClock (n : ℕ) : Monotone (linearClock n) := fun _ _ hst =>
  mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Functional central limit theorem for stationary short-range dependent sequences**, without
ergodicity. The interpolated partial sums `t ↦ n ^ (-1/2) ∑_{s < n t} f ∘ T^[s]` converge to
`t ↦ W (t V)`, stably relative to the full σ-field, where `V` is the long-run variance of the sequence
given the invariant σ-algebra and `W` is a Brownian motion independent of the data. -/
theorem exists_stableTendsto_stationary (hT : MeasurePreserving T μ μ) {X : ℤ → Ω → ℝ} {f : Ω → ℝ}
    (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ) {ℱ : Filtration ℤ mΩ} {A : ℝ}
    (hSR : ShortRangeWith atTop (fun _ : ℕ => μ) (fun _ => ℱ) (fun n => Finset.Ico 0 (n : ℤ))
      (fun n _ => A * (√(n : ℝ))⁻¹) (normalizedRow X))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ∃ (V : Ω → ℝ≥0) (hVm : Measurable V),
      IsLongRunVariance T μ (ContinuousLinearMap.mul ℝ ℝ) f (fun ω => (V ω : ℝ)) ∧
      StableTendsto μ (birkhoffPath T f) atTop
        (timeChangeKernel P hWm hWc (measurable_scaleClock hVm) (continuous_scaleClock V)) := by
  obtain ⟨V, hV⟩ := exists_isLongRunVariance hT hX hf hSR.shortRange (ContinuousLinearMap.mul ℝ ℝ)
  obtain ⟨C', hCm', hCc', hCC, h⟩ := hSR.exists_stableTendsto_timeChange (K := fun n => n)
    (uniformlyNegligible_stationary A) (fun _ _ => le_rfl) (u := linearClock) monotone_linearClock
    (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2)
    (C := fun t ω => (t : ℝ) • V ω) (ae_of_all _ fun ω => by fun_prop)
    (fun t => hasLongRunLimit_stationary hT hX hf hV t) hW hWm hWc
  have hle := MeasurableSpace.invariants_le T
  have hVs := hV.stronglyMeasurable
  have hVV : (fun ω => ((V ω).toNNReal : ℝ)) =ᵐ[μ] V := by
    filter_upwards [hCC] with ω hω
    refine Real.coe_toNNReal _ ?_
    have := hω 1
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl, one_smul] at this
    rw [this]; exact NNReal.coe_nonneg _
  have hVm : Measurable fun ω => (V ω).toNNReal :=
    measurable_real_toNNReal.comp (hVs.measurable.mono hle le_rfl)
  refine ⟨fun ω => (V ω).toNNReal, hVm, ⟨?_, hV.integrable.congr hVV.symm, ?_⟩, ?_⟩
  · exact (hVs.measurable.real_toNNReal.coe_nnreal_real).stronglyMeasurable
  · refine hV.tendsto.congr fun M => integral_congr_ae ?_
    filter_upwards [hVV] with ω hω
    rw [hω]
  · have e : (fun n ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n (linearClock n)) =
        birkhoffPath T f := by
      funext n ω
      simp only [birkhoffPath, normalizedRow, hX, smul_eq_mul]
    rw [e] at h
    refine h.congr_kernel ?_
    filter_upwards [hCC, hVV] with ω h1 h2
    have h3 : ∀ t, C' t ω = scaleClock (fun ω => (V ω).toNNReal) t ω := fun t =>
      NNReal.coe_injective (by
        rw [← h1 t]
        change (t : ℝ) * V ω = (t : ℝ) * ((V ω).toNNReal : ℝ)
        rw [h2])
    rw [timeChangeKernel_apply, timeChangeKernel_apply]
    congr 1
    ext ω' t
    simp only [timeChangePath, ContinuousMap.coe_mk, h3]

/-- **Functional central limit theorem under Hannan's condition**, without ergodicity and without
adaptedness. The filtration moves along with `T`, the variable `f` is a limit in `L²` of its projections,
with nothing left in the remote past, and the `L²` norms of the increments of its projections are
summable. -/
theorem exists_stableTendsto_of_hannan (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {ℱ : Filtration ℤ mΩ} (hℱ : ∀ t, ℱ (t + 1) = (ℱ t).comap T)
    (hfut : Tendsto (fun m : ℕ => ∫ ω, ‖f ω - (μ[f | ℱ m]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hpast : Tendsto (fun m : ℕ => ∫ ω, ‖(μ[f | ℱ (-m)]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    {δ : ℤ → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hδ : Summable δ)
    (hproj : ∀ j, ∫ ω, ‖(μ[f | ℱ j]) ω - (μ[f | ℱ (j - 1)]) ω‖ ^ 2 ∂μ ≤ δ j ^ 2)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ∃ (V : Ω → ℝ≥0) (hVm : Measurable V),
      IsLongRunVariance T μ (ContinuousLinearMap.mul ℝ ℝ) f (fun ω => (V ω : ℝ)) ∧
      StableTendsto μ (birkhoffPath T f) atTop
        (timeChangeKernel P hWm hWc (measurable_scaleClock hVm) (continuous_scaleClock V)) := by
  let X : ℤ → Ω → ℝ := fun t ω => f (T^[t.toNat] ω)
  have hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω) := fun t ω => by simp [X]
  obtain ⟨A, -, hSR⟩ := exists_shortRange_of_stationary hT hX hf hℱ hfut hpast hδ0 hδ hproj
  exact exists_stableTendsto_stationary hT hX hf hSR hW hWm hWc

/-- **Functional central limit theorem for ergodic sequences of random vectors.** The variances of
`⟪v, n ^ (-1/2) ∑_{s < n} f ∘ T^[s]⟫` converge to `∑ᵢ ⟪a i, v⟫ ^ 2`, and the limit is a Brownian motion
with covariance matrix `∑ᵢ a i ⊗ a i`. -/
theorem tendstoInDistribution_stationary_brownian [MeasurableSpace E] [BorelSpace E] (hT : Ergodic T μ)
    {X : ℤ → Ω → E} {f : Ω → E} (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ) {A : ℝ}
    (hSR : ShortRange atTop (fun _ : ℕ => μ) (fun n => Finset.Ico 0 (n : ℤ))
      (fun n _ => A * (√(n : ℝ))⁻¹) (normalizedRow X)) {d : Type*} [Fintype d] {a : d → E}
    (ha : ∀ v, Tendsto (fun n : ℕ => ∫ ω, ⟪v, ∑ s ∈ Finset.Ico 0 (n : ℤ), normalizedRow X n s ω⟫_ℝ ^ 2 ∂μ)
      atTop (𝓝 (∑ i, ⟪a i, v⟫_ℝ ^ 2)))
    {W : d → ℝ≥0 → Ω' → ℝ} (hW : ∀ i, IsPreBrownianReal (W i) P)
    (hWi : iIndepFun (fun i ω' t => W i t ω') P) (hWm : ∀ i t, Measurable (W i t))
    (hWc : ∀ i ω', Continuous fun t => W i t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess (fun j : ℕ => normalizedRow X n j ω) n
      (linearClock n)) atTop (fun ω' => timeChangedBrownianPath hWc
        (fun _ _ => (by fun_prop : Continuous fun t : unitInterval => (⟨t, t.2.1⟩ : ℝ≥0)))
        (fun i _ => a i) ((), ω')) (fun _ => μ) P := by
  have hm := hSR.memLp
  refine hSR.tendstoInDistribution_brownian (uniformlyNegligible_stationary A)
    (fun n t ht => (Finset.mem_Ico.1 ht).1) (T := fun n t => ⌊linearClock n t⌋₊)
    (fun n s t hst => Nat.floor_mono (monotone_linearClock n hst)) _ (fun s t hst => hst) (fun t v => ?_)
    hW hWi hWm hWc
    (fun n => aemeasurable_interpolatedProcess (X := fun j : ℕ => normalizedRow X n j) (fun j hj =>
      (hm n j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).aestronglyMeasurable) _)
    fun ε hε => hSR.tendsto_measure_interpolatedProcess (K := fun n => n) (uniformlyNegligible_stationary A)
      monotone_linearClock (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2) hε
  obtain ⟨V, hV⟩ := exists_isLongRunVariance hT.toMeasurePreserving hX hf hSR (directionForm v)
  -- the constant value of `V`
  have hγ : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hγn : Tendsto (fun n : ℕ => √(n : ℝ) / n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hγ).congr fun n => ?_
    rw [Function.comp, Real.sqrt_div_self', one_div]
  have h1 := (hV.tendsto_integral_norm_sub hT.toMeasurePreserving hX hf hSR isRegularLagWindow_bartlett.isLagWindow
    hγ hγn).2
  have h2 : ∫ ω, V ω ∂μ = ∑ i, ⟪a i, v⟫_ℝ ^ 2 := by
    refine tendsto_nhds_unique h1 ((ha v).congr fun n => ?_)
    rw [rowSumCovariance_eq_integral _ (hm n)]
    simp only [directionForm_apply, sq]
  have h3 := hasLongRunLimit_stationary hT.toMeasurePreserving hX hf hV t
  intro ε hε δ hδ
  refine (h3 ε hε δ hδ).mono fun M hM => hM.mono fun n hn => ?_
  beta_reduce
  rw [filter_Ico_lt (floor_clock_le (K := n) (monotone_linearClock n) (linearClock_mem n 1).2 t)]
  refine le_trans (le_of_eq (measure_congr ?_)) hn
  filter_upwards [hV.ae_eq_const hT] with ω hω
  rw [hω, h2, smul_eq_mul]
  rfl

end FunctionalLimit
