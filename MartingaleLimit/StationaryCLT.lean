/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Ergodic.Birkhoff
import MartingaleLimit.FunctionalBrownian
import MartingaleLimit.StableSlutsky
import MartingaleLimit.StationaryApprox

/-!
# The functional central limit theorem for stationary sequences

Let `T` preserve the probability measure `μ`, let `F₀ ≤ T⁻¹ F₀`, and let
`S k = ∑_{j < k} f ∘ T^j`. If `f` has a martingale approximation `D`, then the interpolated partial
sums `t ↦ S (n t) / √n` converge stably, relative to the full σ-field, to `t ↦ W (t Q)`, where
`Q = E[D² | invariants]` and the Brownian motion `W` is independent of the full σ-field. Ergodicity is
not needed; with it, `Q` is the constant `lim E[S n ^ 2] / n`. The approximation exists under the
condition of Maxwell and Woodroofe (2000). Compare Chapter 5 of Hall and
Heyde (1980) and Peligrad and Utev (2005).

The intended model is the two-sided shift with the σ-field `F₀` of the past; `MartingaleLimit.StationaryProcess`
states the theorem for a stationary process indexed by `ℤ`. The map `T` need not be invertible, but
`F₀ ≤ T⁻¹ F₀` implies `F₀ ≤ T^{-k} mΩ` for all `k`, so that `F₀` is contained in the tail σ-field of a
one-sided shift. The sum `S n` starts at `f ∘ T^0`; starting it at `f ∘ T` changes its conditional
means by at most `2 ‖f‖₂`, which does not matter for the conditions.

## Main definitions

* `scaleClock Q`: the clock `(t, ω) ↦ t Q ω`.

## Main results

* `stableTendsto_stationary_martingale`: the theorem for stationary martingale differences.
* `stableTendsto_of_maxNormBirkhoffSum`: the theorem for sequences whose partial sums are uniformly
  approximated in probability by those of martingale differences.
* `IsMartingaleApprox.stableTendsto`: the theorem for martingale approximations in `L²`.
* `stableTendsto_of_maxwellWoodroofe_of_ergodic`: the theorem under the Maxwell–Woodroofe condition,
  in the ergodic case. The general case is in `MartingaleLimit.StationaryVariance`.
* `stableTendsto_birkhoffSum_div_sqrt`: the central limit theorem at a fixed time.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

section Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interpolated partial sums are bounded by the maximum of the partial sums. -/
theorem norm_interpolatedSum_le {x : ℕ → E} {K : ℕ} {u ρ : ℝ} (h0 : 0 ≤ u) (hK : u ≤ K)
    (hx : ∀ k ≤ K, ‖∑ j ∈ Finset.range k, x j‖ ≤ ρ) : ‖interpolatedSum x K u‖ ≤ ρ := by
  have h1 : ⌊u⌋₊ ≤ K := Nat.floor_le_of_le hK
  rw [interpolatedSum_eq x h0 hK]
  split_ifs with h
  · have h2 := Nat.floor_le h0
    have h3 := Nat.lt_floor_add_one u
    have e : ∑ j ∈ Finset.range ⌊u⌋₊, x j + (u - ⌊u⌋₊) • x ⌊u⌋₊ =
        (1 - (u - ⌊u⌋₊)) • ∑ j ∈ Finset.range ⌊u⌋₊, x j +
          (u - ⌊u⌋₊) • ∑ j ∈ Finset.range (⌊u⌋₊ + 1), x j := by
      rw [Finset.sum_range_succ]; module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]
    nlinarith [hx _ h1, hx _ (Nat.succ_le_of_lt h)]
  · rw [add_zero]; exact hx _ h1

theorem interpolatedSum_sub (x y : ℕ → E) (K : ℕ) (u : ℝ) :
    interpolatedSum (fun j => x j - y j) K u = interpolatedSum x K u - interpolatedSum y K u := by
  simp [interpolatedSum, smul_sub, Finset.sum_sub_distrib]

end Polygon

/-- The clock `(t, ω) ↦ t Q ω` with a random speed `Q`. -/
def scaleClock {Ω : Type*} (Q : Ω → ℝ≥0) (t : unitInterval) (ω : Ω) : ℝ≥0 :=
  ⟨t, t.2.1⟩ * Q ω

theorem measurable_scaleClock {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Ω → ℝ≥0} (hQ : Measurable Q)
    (t : unitInterval) : Measurable (scaleClock Q t) := hQ.const_mul _

theorem continuous_scaleClock {Ω : Type*} (Q : Ω → ℝ≥0) (ω : Ω) :
    Continuous fun t => scaleClock Q t ω :=
  NNReal.isEmbedding_coe.continuous_iff.2
    (show Continuous fun t : unitInterval => (t : ℝ) * Q ω by fun_prop)

/-- The clock `t ↦ n t` on `[0, 1]`. -/
def linearClock (n : ℕ) : C(unitInterval, ℝ) := ⟨fun t => n * t, by fun_prop⟩

variable {Ω Ω' : Type*} {F₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {T : Ω → Ω} [mΩ' : MeasurableSpace Ω'] {P : Measure Ω'}
  [IsProbabilityMeasure P] {W : ℝ≥0 → Ω' → ℝ}

/-- The process `t ↦ S (n t) / √n` of the interpolated partial sums `S k = ∑_{j < k} f ∘ T^j`. -/
noncomputable def birkhoffPath (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) : C(unitInterval, ℝ) :=
  interpolatedProcess (fun j => (√n)⁻¹ * f (T^[j] ω)) n (linearClock n)

theorem linearClock_mem (n : ℕ) (t : unitInterval) :
    0 ≤ linearClock n t ∧ linearClock n t ≤ n :=
  ⟨mul_nonneg (Nat.cast_nonneg n) t.2.1, mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2⟩

omit [IsProbabilityMeasure μ] in
theorem aemeasurable_birkhoffPath (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) : AEMeasurable (birkhoffPath T f n) μ := by
  have h1 : Measurable (birkhoffPath T (hf.mk f) n) :=
    measurable_interpolatedProcess (X := fun j ω => (√n)⁻¹ * hf.mk f (T^[j] ω)) (fun j =>
      (hf.stronglyMeasurable_mk.measurable.comp (hT.iterate j).measurable).const_mul _) n _
  refine h1.aemeasurable.congr ?_
  filter_upwards [ae_all_iff.2 fun j =>
    (hT.iterate j).quasiMeasurePreserving.ae_eq_comp hf.ae_eq_mk] with ω hω
  have h2 : ∀ j, f (T^[j] ω) = hf.mk f (T^[j] ω) := hω
  simp only [birkhoffPath, h2]

omit [IsProbabilityMeasure μ] mΩ in
/-- The distance of two such processes is bounded by the maximum of the partial sums of the
difference. -/
theorem dist_birkhoffPath_le (T : Ω → Ω) (f g : Ω → ℝ) (n : ℕ) {ρ : ℝ} {ω : Ω}
    (h : maxNormBirkhoffSum T (f - g) n ω ≤ ENNReal.ofReal (√n * ρ)) (hρ : 0 ≤ ρ) :
    dist (birkhoffPath T f n ω) (birkhoffPath T g n ω) ≤ ρ := by
  refine (ContinuousMap.dist_le hρ).2 fun t => ?_
  obtain ⟨h0, h1⟩ := linearClock_mem n t
  rw [dist_eq_norm]
  change ‖interpolatedSum _ n (linearClock n t) - interpolatedSum _ n (linearClock n t)‖ ≤ ρ
  rw [← interpolatedSum_sub]
  refine norm_interpolatedSum_le h0 h1 fun k hk => ?_
  have h2 := (le_maxNormBirkhoffSum hk ω).trans h
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have e : ∑ j ∈ Finset.range k, ((√n)⁻¹ * f (T^[j] ω) - (√n)⁻¹ * g (T^[j] ω)) =
      (√n)⁻¹ * birkhoffSum T (f - g) k ω := by
    simp [birkhoffSum, Finset.mul_sum, mul_sub]
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hρ
  · have : 0 < √(n : ℝ) := by positivity
    calc _ ≤ (√n)⁻¹ * (√n * ρ) := by gcongr
      _ = ρ := by field_simp

/-- The conditional Lindeberg condition holds for stationary square-integrable sequences. -/
theorem condLindeberg_stationary (hT : MeasurePreserving T μ μ) (ℱ : Filtration ℕ mΩ) {D : Ω → ℝ}
    (hD : MemLp D 2 μ) :
    CondLindeberg (fun (n : ℕ) j ω => (√n)⁻¹ * D (T^[j] ω)) (fun _ => ℱ) (fun n => n) μ atTop := by
  intro δ hδ
  have hXi : ∀ n j : ℕ, MemLp (fun ω => (√n)⁻¹ * D (T^[j] ω)) 2 μ := fun n j =>
    (hD.comp_measurePreserving (hT.iterate j)).const_mul _
  set Z : ℕ → ℕ → Ω → ℝ := fun n j => {ω | δ < |(√n)⁻¹ * D (T^[j] ω)|}.indicator
    fun ω => ((√n)⁻¹ * D (T^[j] ω)) ^ 2 with hZ
  have hZi : ∀ n j, Integrable (Z n j) μ := fun n j => integrable_indicator_sq (hXi n j) δ
  have hZ0 : ∀ n j ω, 0 ≤ Z n j ω := fun n j ω => indicator_nonneg (fun _ _ => sq_nonneg _) ω
  have hAs : ∀ n : ℕ, NullMeasurableSet {ω | δ < |(√n)⁻¹ * D ω|} μ := fun n =>
    nullMeasurableSet_lt aemeasurable_const
      (hD.aestronglyMeasurable.aemeasurable.const_mul _).norm
  set A : ℕ → Ω → ℝ := fun n => {ω | δ < |(√n)⁻¹ * D ω|}.indicator fun ω => D ω ^ 2 with hA
  -- the expectation of the compensator
  have hint : ∀ n : ℕ, 1 ≤ n → ∫ ω, compensator (Z n) ℱ μ n ω ∂μ = ∫ ω, A n ω ∂μ := fun n hn => by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ∀ j, ∫ ω, Z n j ω ∂μ = (n : ℝ)⁻¹ * ∫ ω, A n ω ∂μ := fun j => by
      have e : ∀ ω, Z n j ω = (n : ℝ)⁻¹ * A n (T^[j] ω) := fun ω => by
        simp only [hZ, hA, indicator_apply, mem_ofPred_eq, mul_ite, mul_zero, mul_pow, inv_pow,
          Real.sq_sqrt hn0.le]
      simp_rw [e]
      rw [integral_const_mul]
      congr 1
      have hAm : AEStronglyMeasurable (A n) μ :=
        (hD.integrable_sq.aestronglyMeasurable).indicator₀ (hAs n)
      have := (hT.iterate j).map_eq
      conv_rhs => rw [← this]
      rw [integral_map (hT.iterate j).aemeasurable (by rwa [this])]
    simp only [compensator]
    rw [integral_finsetSum _ fun j _ => integrable_condExp]
    simp_rw [integral_condExp (ℱ.le _), h1]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hlim : Tendsto (fun n => ∫ ω, A n ω ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop) (F := A)
      (f := fun _ => 0) (fun ω => D ω ^ 2) (Eventually.of_forall fun n =>
        (hD.integrable_sq.aestronglyMeasurable).indicator₀ (hAs n))
      (Eventually.of_forall fun n => ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => sq_nonneg _) ω)]
        exact indicator_le_self' (fun _ _ => sq_nonneg _) ω) hD.integrable_sq
      (ae_of_all _ fun ω => ?_)
    · simpa using h
    · have h1 : Tendsto (fun n : ℕ => |(√n)⁻¹ * D ω|) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ => (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using (h2.mul_const (D ω)).abs
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1.eventually (gt_mem_nhds hδ)] with n hn
      exact (indicator_of_notMem (by simpa using hn.le) _).symm
  have h0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ compensator (Z n) ℱ μ n ω := fun n => by
    filter_upwards [ae_all_iff.2 fun j => condExp_nonneg (μ := μ) (m := ℱ j) (ae_of_all _ (hZ0 n j))]
      with ω hω
    exact Finset.sum_nonneg fun j _ => hω j
  refine (tendstoInMeasure_zero_iff_of_nonneg h0).2 fun ε hε η hη => ?_
  filter_upwards [hlim.eventually (ge_mem_nhds (mul_pos hε hη)), eventually_ge_atTop 1] with n hn hn1
  have h1 := mul_meas_ge_le_integral_of_nonneg (h0 n)
    (integrable_finsetSum _ fun j _ => integrable_condExp) ε
  have h2 : ε * μ.real {ω | ε ≤ compensator (Z n) ℱ μ n ω} ≤ ε * η := by
    refine h1.trans (le_trans (le_of_eq ?_) hn)
    exact hint n hn1
  exact le_of_mul_le_mul_left h2 hε

/-- The sums of squares up to the time `n t`, divided by `n`, converge to `t E[D² | invariants]`. -/
theorem tendsto_sum_sq_stationary (hT : MeasurePreserving T μ μ) {D : Ω → ℝ} (hD : MemLp D 2 μ)
    (t : unitInterval) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => ∑ j ∈ Finset.range ⌊linearClock n t⌋₊, ((√n)⁻¹ * D (T^[j] ω)) ^ 2)
      atTop (𝓝 (t * μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T] ω)) := by
  filter_upwards [ae_tendsto_birkhoffAverage_condExp hT hD.integrable_sq] with ω hω
  set q := μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T] ω
  have e : ∀ n : ℕ, ∑ j ∈ Finset.range ⌊linearClock n t⌋₊, ((√n)⁻¹ * D (T^[j] ω)) ^ 2 =
      ((⌊(t : ℝ) * n⌋₊ : ℝ) / n) * birkhoffAverage ℝ T (fun ω => D ω ^ 2) ⌊(t : ℝ) * n⌋₊ ω := fun n => by
    have h1 : linearClock n t = t * n := mul_comm _ _
    simp only [h1, birkhoffAverage, birkhoffSum, mul_pow, ← Finset.mul_sum, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n), smul_eq_mul]
    rcases Nat.eq_zero_or_pos ⌊(t : ℝ) * n⌋₊ with h | h
    · simp [h]
    · have : (⌊(t : ℝ) * n⌋₊ : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [div_mul_eq_mul_div, ← mul_assoc, mul_inv_cancel₀ this, one_mul, div_eq_inv_mul]
  simp_rw [e]
  have h1 : Tendsto (fun n : ℕ => (⌊(t : ℝ) * n⌋₊ : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop t.2.1).comp tendsto_natCast_atTop_atTop
  rcases t.2.1.eq_or_lt with h | h
  · simp [← h]
  · refine h1.mul (hω.comp (tendsto_nat_floor_atTop.comp ?_))
    exact tendsto_natCast_atTop_atTop.const_mul_atTop h

/-- **Functional central limit theorem for stationary martingale differences**, without ergodicity:
the interpolated partial sums converge stably, relative to the full σ-field, to `t ↦ W (t Q)`, where
`Q` is a version of `E[D² | invariants]`. -/
theorem stableTendsto_stationary_martingale (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {D : Ω → ℝ} (hDm : StronglyMeasurable[F₀.comap T] D) (hD : MemLp D 2 μ)
    (hD0 : μ[D | F₀] =ᵐ[μ] 0) (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') {Q : Ω → ℝ≥0} (hQm : Measurable Q)
    (hQ : (fun ω => (Q ω : ℝ)) =ᵐ[μ] μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T]) :
    StableTendsto μ (birkhoffPath T D) atTop
      (timeChangeKernel P hWm hWc (measurable_scaleClock hQm) (continuous_scaleClock Q)) := by
  set ℱ := comapIterateFiltration hm hT.measurable hF with hℱ
  set X : ℕ → ℕ → Ω → ℝ := fun n j ω => (√n)⁻¹ * D (T^[j] ω) with hXdef
  have hX : ∀ n j, MemLp (X n j) 2 μ := fun n j =>
    (hD.comp_measurePreserving (hT.iterate j)).const_mul _
  have hXm : ∀ n j, StronglyMeasurable[ℱ (j + 1)] (X n j) := fun n j => by
    have h : ℱ (j + 1) = (F₀.comap T).comap T^[j] := by
      rw [MeasurableSpace.comap_comp, ← Function.iterate_succ']; rfl
    rw [h]
    exact (hDm.comp_measurable (comap_measurable T^[j])).const_mul _
  have hmd : ∀ n j, μ[X n j | ℱ j] =ᵐ[μ] 0 := fun n j => by
    refine (condExp_smul (√(n : ℝ))⁻¹ (D ∘ T^[j]) (ℱ j)).trans ?_
    filter_upwards [(condExp_comp_comap (hT.iterate j) hm (hD.integrable one_le_two)).trans
      ((hT.iterate j).quasiMeasurePreserving.ae_eq_comp hD0)] with ω hω
    have h1 : μ[D ∘ T^[j] | ℱ j] ω = 0 := hω
    simp [h1]
  have hC : ∀ t : unitInterval, TendstoInMeasure μ (fun (n : ℕ) ω =>
      ∑ j ∈ Finset.range ⌊linearClock n t⌋₊, X n j ω ^ 2) atTop (fun ω => (t : ℝ) * Q ω) := fun t => by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hX n j).integrable_sq.aestronglyMeasurable
    · filter_upwards [tendsto_sum_sq_stationary hT hD t, hQ] with ω h1 h2
      rw [h2]; exact h1
  obtain ⟨C', hCm', hCc', hCC, h⟩ := exists_stableTendsto_timeChange_of_nested (ℱ := fun _ => ℱ)
    (K := fun n => n) hXm (fun n j => (hX n j).integrable one_le_two) hmd
    ((condLindeberg_stationary hT ℱ hD).condLindebergL1 hX) (fun _ _ => le_rfl)
    (u := linearClock) (fun n s t hst => mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
    (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2) hW hWm hWc
    (C := fun t ω => (t : ℝ) * Q ω) (ae_of_all _ fun ω => by fun_prop) hC
  refine h.congr_kernel ?_
  filter_upwards [hCC] with ω hω
  have h1 : ∀ t, C' t ω = scaleClock Q t ω := fun t => NNReal.coe_injective (hω t).symm
  rw [timeChangeKernel_apply, timeChangeKernel_apply]
  congr 1
  ext ω' t
  simp only [timeChangePath, ContinuousMap.coe_mk, h1]

/-- **Transfer principle.** If the maxima of the partial sums of `f - D` are `o(√n)` in probability
for stationary martingale differences `D ∘ T^j`, then the interpolated partial sums of `f ∘ T^j`
have the same stable limit as those of `D ∘ T^j`. No measurability of `f` for `F₀` is assumed. -/
theorem stableTendsto_of_maxNormBirkhoffSum (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f D : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hDm : StronglyMeasurable[F₀.comap T] D) (hD : MemLp D 2 μ)
    (hD0 : μ[D | F₀] =ᵐ[μ] 0)
    (hfD : ∀ ε > 0, Tendsto (fun n : ℕ => μ {ω | ENNReal.ofReal (√n * ε) < maxNormBirkhoffSum T (f - D) n ω})
      atTop (𝓝 0))
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') {Q : Ω → ℝ≥0} (hQm : Measurable Q)
    (hQ : (fun ω => (Q ω : ℝ)) =ᵐ[μ] μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T]) :
    StableTendsto μ (birkhoffPath T f) atTop
      (timeChangeKernel P hWm hWc (measurable_scaleClock hQm) (continuous_scaleClock Q)) := by
  have h1 := stableTendsto_stationary_martingale hT hm hF hDm hD hD0 hW hWm hWc hQm hQ
  have hfm := fun n => aemeasurable_birkhoffPath hT hf n
  have hDm' := fun n => aemeasurable_birkhoffPath hT hD.aestronglyMeasurable n
  have h2 : TendstoInMeasure μ (fun n ω => birkhoffPath T f n ω - birkhoffPath T D n ω) atTop
      fun _ => 0 := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hfD (ε / 2) (half_pos hε))
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    by_contra hcon
    have h3 := dist_birkhoffPath_le T f D n (not_lt.1 hcon) (half_pos hε).le
    rw [dist_eq_norm] at h3
    have h4 : ε ≤ ‖birkhoffPath T f n ω - birkhoffPath T D n ω - 0‖ := hω
    rw [sub_zero] at h4
    linarith
  exact h1.congr_of_sub le_rfl hDm' hfm h2

/-- **Functional central limit theorem for sequences with a martingale approximation.** -/
theorem IsMartingaleApprox.stableTendsto (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f D : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : IsMartingaleApprox F₀ μ T f D) (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') {Q : Ω → ℝ≥0} (hQm : Measurable Q)
    (hQ : (fun ω => (Q ω : ℝ)) =ᵐ[μ] μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T]) :
    StableTendsto μ (birkhoffPath T f) atTop
      (timeChangeKernel P hWm hWc (measurable_scaleClock hQm) (continuous_scaleClock Q)) := by
  refine stableTendsto_of_maxNormBirkhoffSum hT hm hF hf h.stronglyMeasurable h.memLp h.condExp_eq_zero
    (fun ε hε => ?_) hW hWm hWc hQm hQ
  have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
  have h1 : Tendsto (fun n : ℕ => (ENNReal.ofReal ε)⁻¹ ^ (2 : ℝ) * ((n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
      eLpNorm (maxNormBirkhoffSum T (f - D) n) 2 μ) ^ (2 : ℝ)) atTop (𝓝 0) := by
    have h2 := (ENNReal.continuous_rpow_const (y := 2)).tendsto (0 : ℝ≥0∞) |>.comp h.tendsto
    rw [ENNReal.zero_rpow_of_pos two_pos] at h2
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr
      (ENNReal.rpow_ne_top_of_nonneg two_pos.le (ENNReal.inv_ne_top.2 hε')))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hc : ENNReal.ofReal (√n * ε) = (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg n) (by positivity), ENNReal.ofReal_natCast]
  have h3 := meas_ge_le_mul_pow_eLpNorm_eNorm μ two_ne_zero ENNReal.ofNat_ne_top
    (f := maxNormBirkhoffSum T (f - D) n) (ε := ENNReal.ofReal (√n * ε))
    (by rw [← pos_iff_ne_zero, ENNReal.ofReal_pos]; positivity)
    fun h => absurd h ENNReal.ofReal_ne_top
  have h4 : {ω | ENNReal.ofReal (√n * ε) < maxNormBirkhoffSum T (f - D) n ω} ⊆
      {ω | ENNReal.ofReal (√n * ε) ≤ ‖maxNormBirkhoffSum T (f - D) n ω‖ₑ} := fun ω hω =>
    show _ ≤ maxNormBirkhoffSum T (f - D) n ω from le_of_lt (show _ < _ from hω)
  refine (measure_mono h4).trans (h3.trans_eq ?_)
  · rw [ENNReal.toReal_ofNat, hc, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
      (Or.inr hε'), ENNReal.mul_rpow_of_nonneg _ _ two_pos.le, ENNReal.mul_rpow_of_nonneg _ _ two_pos.le,
      ← ENNReal.rpow_neg]
    ring

/-- The value at time one of the path is `S n / √n`. -/
theorem birkhoffPath_one (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) :
    birkhoffPath T f n ω 1 = (√n)⁻¹ * birkhoffSum T f n ω := by
  obtain ⟨h0, h1⟩ := linearClock_mem n 1
  change interpolatedSum _ n (linearClock n 1) = _
  have e : linearClock n 1 = n := mul_one _
  rw [interpolatedSum_eq _ h0 h1, e, Nat.floor_natCast, ite_eq_right (lt_irrefl _), add_zero,
    ← Finset.mul_sum]
  rfl

omit [IsProbabilityMeasure μ] in
/-- **The central limit theorem at time one** follows from the functional one: `S n / √n` converges
stably to the mixture `N(0, Q)`. -/
theorem stableTendsto_birkhoffSum_div_sqrt {f : Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω', Continuous fun t => W t ω') {Q : Ω → ℝ≥0}
    (hQm : Measurable Q) (h : StableTendsto μ (birkhoffPath T f) atTop
      (timeChangeKernel P hWm hWc (measurable_scaleClock hQm) (continuous_scaleClock Q))) :
    StableTendsto μ (fun (n : ℕ) ω => (√n)⁻¹ * birkhoffSum T f n ω) atTop
      (gaussianKernel (@measurable_const _ _ _ mΩ (0 : ℝ)) hQm.coe_nnreal_real) := by
  have hev : Continuous fun x : C(unitInterval, ℝ) => x 1 := continuous_eval_const 1
  have h1 := h.continuous_comp hev
  simp only [birkhoffPath_one] at h1
  refine h1.congr_kernel (ae_of_all _ fun ω => ?_)
  rw [Kernel.map_apply _ hev.measurable, timeChangeKernel_apply,
    Measure.map_map hev.measurable (measurable_timeChangePath_mk hWm hWc _ ω), gaussianKernel_apply,
    Real.toNNReal_coe]
  have e : (fun x : C(unitInterval, ℝ) => x 1) ∘
      (fun ω' => timeChangePath hWc (continuous_scaleClock Q) (ω, ω')) = W (Q ω) := by
    ext ω'
    have : scaleClock Q 1 ω = Q ω := one_mul _
    simp only [Function.comp_apply, timeChangePath, ContinuousMap.coe_mk, this]
  rw [e]
  exact (hW.hasLaw_eval (Q ω)).map_eq

/-- **Functional central limit theorem under the Maxwell–Woodroofe condition, ergodic case.** The
limit `σ²` of `E[S n ^ 2] / n` exists, and `t ↦ S (n t) / √n` converges stably, relative to the full
σ-field, to `t ↦ W (σ² t)`. -/
theorem stableTendsto_of_maxwellWoodroofe_of_ergodic (hT : Ergodic T μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hfm : StronglyMeasurable[F₀] f) (hf : MemLp f 2 μ)
    (hΛ : maxwellWoodroofeNorm F₀ μ T f ≠ ∞) (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ∃ σsq : ℝ≥0, Tendsto (fun n : ℕ => (∫ ω, birkhoffSum T f n ω ^ 2 ∂μ) / n) atTop (𝓝 (σsq : ℝ)) ∧
      StableTendsto μ (birkhoffPath T f) atTop (timeChangeKernel P hWm hWc
        (measurable_scaleClock (mΩ := mΩ) (measurable_const (a := σsq)))
        (continuous_scaleClock fun _ => σsq)) := by
  have hTm := hT.toMeasurePreserving
  obtain ⟨D, hD⟩ := exists_isMartingaleApprox hTm hm hF hfm hf hΛ
  refine ⟨⟨∫ ω, D ω ^ 2 ∂μ, integral_nonneg fun _ => sq_nonneg _⟩,
    hD.tendsto_integral_sq hTm hm hF hf, ?_⟩
  exact hD.stableTendsto hTm hm hF hf.aestronglyMeasurable hW hWm hWc measurable_const
    (condExp_invariants_ae_eq_integral_of_ergodic hT _).symm

end MartingaleLimit
