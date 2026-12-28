/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit
import Mathlib.Probability.ConditionalExpectation

/-!
# Convergence of the variances does not suffice in the Maxwell–Woodroofe theorem

Let `X t = ξ ε t`, where the `ε t` are independent with mean zero and variance one, and `ξ` is independent of them,
with `E ξ² = 1` and `P (ξ = 0) ≥ 1/2`. These are martingale differences, so the conditional means of the block sums
vanish (`isMaxwellWoodroofe_mix`), and the variances of the partial sums are those of a Brownian motion
(`tendsto_integral_sq_sum_mix`). But the partial sums do not converge to a Brownian motion (`not_tendsto_mix`): the
limit is `ξ W`. This is why `IsMaxwellWoodroofe.stableTendsto` has a condition on sample autocovariances,
`HasLongRunLimit`, and not only on variances.

In the statements, `Y none` is `ξ`, and `Y (some t)` is `ε t`.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped ENNReal NNReal

namespace FunctionalLimitExamples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Option ℤ → Ω → ℝ}

/-- The information in `ξ` and the signs up to `t`. -/
def mixFiltration (hm : ∀ i, Measurable (Y i)) : Filtration ℤ mΩ where
  seq t := ⨆ i ∈ {i : Option ℤ | ∀ s, i = some s → s ≤ t}, MeasurableSpace.comap (Y i) inferInstance
  mono' _ _ h := biSup_mono fun _ hi s hs => (hi s hs).trans h
  le' _ := iSup₂_le fun i _ => (hm i).comap_le

theorem measurable_mix (hm : ∀ i, Measurable (Y i)) {i : Option ℤ} {t : ℤ}
    (h : ∀ s, i = some s → s ≤ t) : Measurable[mixFiltration hm t] (Y i) :=
  (comap_measurable (Y i)).mono (le_iSup₂_of_le i h le_rfl) le_rfl

theorem condExp_mix (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P) (hb : ∀ i ω, |Y i ω| ≤ 2)
    (hz : ∀ s : ℤ, ∫ ω, Y (some s) ω ∂P = 0) {t s : ℤ} (hs : t < s) :
    P[fun ω => Y none ω * Y (some s) ω | mixFiltration hm t] =ᵐ[P] 0 := by
  have hint : ∀ i, Integrable (Y i) P := fun i =>
    .of_bound (hm i).aestronglyMeasurable 2 (.of_forall fun ω => hb i ω)
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := mixFiltration hm t)
    (measurable_mix hm (i := none) (by simp)).stronglyMeasurable
    (show Integrable (Y none * Y (some s)) P from (hint (some s)).bdd_mul
      (hm none).aestronglyMeasurable (.of_forall fun ω => hb none ω)) (hint (some s))
  have hind : Indep (MeasurableSpace.comap (Y (some s)) inferInstance) (mixFiltration hm t) P := by
    have := indep_iSup_of_disjoint (fun i => (hm i).comap_le) hi (S := {some s})
      (T := {i : Option ℤ | ∀ s, i = some s → s ≤ t}) (Set.disjoint_singleton_left.2 fun h => by
        have := h s rfl; omega)
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at this
    exact this
  have h2 := condExp_indep_eq (hm (some s)).comap_le ((mixFiltration hm).le t)
    (comap_measurable (Y (some s))).stronglyMeasurable hind
  refine h1.trans ?_
  filter_upwards [h2] with ω h
  simp [h, hz]

/-- The conditions of the Maxwell-Woodroofe theorem hold, with block means equal to zero. -/
theorem isMaxwellWoodroofe_mix (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hb : ∀ i ω, |Y i ω| ≤ 2) (hz : ∀ s : ℤ, ∫ ω, Y (some s) ω ∂P = 0) :
    IsMaxwellWoodroofe atTop (fun _ : ℕ => P) (fun _ => mixFiltration hm) (fun n => n)
      (fun n => 4 * (√(n : ℝ))⁻¹) 16 (fun _ => 0) (normalizedRow fun t ω => Y none ω * Y (some t) ω) := by
  have hs0 : Tendsto (fun n : ℕ => 4 * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (4 : ℝ)
  have hXb : ∀ (n : ℕ) t ω, ‖normalizedRow (fun t ω => Y none ω * Y (some t) ω) n t ω‖ ≤ 4 * (√(n : ℝ))⁻¹ :=
    fun n t ω => by
      rw [normalizedRow, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm, norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ ≤ (2 : ℝ) * 2 := mul_le_mul (hb _ _) (hb _ _) (abs_nonneg _) (by norm_num)
        _ = 4 := by norm_num
  have hXm : ∀ (n : ℕ) t, Measurable (normalizedRow (fun t ω => Y none ω * Y (some t) ω) n t) := fun n t =>
    ((hm none).mul (hm (some t))).const_smul (√(n : ℝ))⁻¹
  have h2 : ∀ (n : ℕ) t, MemLp (normalizedRow (fun t ω => Y none ω * Y (some t) ω) n t) 2 P := fun n t =>
    .of_bound (hXm n t).aestronglyMeasurable _ (.of_forall (hXb n t))
  refine ⟨fun n => by positivity, hs0, fun n => ?_, fun _ => le_rfl, by simp [summable_zero],
    fun n t _ => h2 n t, fun n t _ => ?_, fun n t _ => ?_, fun n i t _ _ => ?_, fun ε hε η hη => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_pow, inv_pow, Real.sq_sqrt this.le]; field_simp; norm_num
  · have h3 : Measurable[mixFiltration hm t] fun ω => (√(n : ℝ))⁻¹ • (Y none ω * Y (some t) ω) :=
      ((measurable_mix hm (i := none) (fun s h => by cases h)).mul
        (measurable_mix hm (i := some t) (fun s h => (Option.some.inj h).ge))).const_smul (√(n : ℝ))⁻¹
    exact h3.stronglyMeasurable
  · refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [l2Norm_sq (h2 n t)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
      (.of_forall fun ω => pow_le_pow_left₀ (norm_nonneg _) (hXb n t ω) 2)).trans (by simp)
  · have h3 : P[fun ω => ∑ s ∈ Finset.Ico t (t + 2 ^ i), normalizedRow (fun t ω => Y none ω * Y (some t) ω) n s ω |
        mixFiltration hm (t - 1)] =ᵐ[P] 0 := by
      have e : (fun ω => ∑ s ∈ Finset.Ico t (t + 2 ^ i), normalizedRow (fun t ω => Y none ω * Y (some t) ω) n s ω) =
          ∑ s ∈ Finset.Ico t (t + 2 ^ i), (√(n : ℝ))⁻¹ • fun ω => Y none ω * Y (some s) ω := by
        ext ω; simp [normalizedRow]
      rw [e]
      refine (condExp_finsetSum (fun s _ => (h2 n s).integrable one_le_two) _).trans ?_
      have h4 : ∀ s ∈ Finset.Ico t (t + 2 ^ i), P[(√(n : ℝ))⁻¹ • fun ω => Y none ω * Y (some s) ω |
          mixFiltration hm (t - 1)] =ᵐ[P] 0 := fun s hs => by
        refine (condExp_smul _ _ _).trans ?_
        filter_upwards [condExp_mix hm hi hb hz (show t - 1 < s by have := (Finset.mem_Ico.1 hs).1; omega)]
          with ω h
        simp [h]
      filter_upwards [(Finset.eventually_all _).2 h4] with ω h
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun s hs => h s hs
    rw [l2Norm_congr_ae h3]; simp [l2Norm]
  · filter_upwards [hs0.eventually_lt_const hε] with n hn
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun t _ => ?_)) hη.le
    have : {ω | ε < ‖normalizedRow (fun t ω => Y none ω * Y (some t) ω) n t ω‖} = ∅ := by
      ext ω; simpa using (hXb n t ω).trans hn.le
    rw [tailSecondMoment, this]; simp

/-- The variances of the partial sums converge to those of a Brownian motion. -/
theorem tendsto_integral_sq_sum_mix (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (hb : ∀ i ω, |Y i ω| ≤ 2) (hz : ∀ s : ℤ, ∫ ω, Y (some s) ω ∂P = 0)
    (hv : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = 1) (t : unitInterval) :
    Tendsto (fun n : ℕ => ∫ ω, (∑ s ∈ Finset.Ico 0 (⌊linearClock n t⌋₊ : ℤ),
      normalizedRow (fun t ω => Y none ω * Y (some t) ω) n s ω) ^ 2 ∂P) atTop (𝓝 (t : ℝ)) := by
  have hm2 : ∀ i, MemLp (Y i) 2 P := fun i =>
    .of_bound (hm i).aestronglyMeasurable 2 (.of_forall fun ω => hb i ω)
  refine (tendsto_floor_linearClock_div t).congr fun n => ?_
  set k := ⌊linearClock n t⌋₊
  have e : ∀ ω, (∑ s ∈ Finset.Ico 0 (k : ℤ), normalizedRow (fun t ω => Y none ω * Y (some t) ω) n s ω) ^ 2 =
      (n : ℝ)⁻¹ * (Y none ω ^ 2 * (∑ s ∈ Finset.Ico 0 (k : ℤ), Y (some s) ω) ^ 2) := fun ω => by
    simp only [normalizedRow, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  simp_rw [e]
  have hind : IndepFun (Y none) (fun ω => ∑ s ∈ Finset.Ico 0 (k : ℤ), Y (some s) ω) P := by
    have := (hi.indepFun_finsetSum_of_notMem hm (s := (Finset.Ico 0 (k : ℤ)).map Function.Embedding.some)
      (i := none) (by simp)).symm
    simpa [Finset.sum_map, Finset.sum_fn] using this
  have h1 : ∫ ω, Y none ω ^ 2 * (∑ s ∈ Finset.Ico 0 (k : ℤ), Y (some s) ω) ^ 2 ∂P =
      (∫ ω, Y none ω ^ 2 ∂P) * ∫ ω, (∑ s ∈ Finset.Ico 0 (k : ℤ), Y (some s) ω) ^ 2 ∂P :=
    (hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_fun_mul_eq_mul_integral
      ((hm none).pow_const 2).aestronglyMeasurable
      ((Finset.measurable_fun_sum _ fun s _ => hm (some s)).pow_const 2).aestronglyMeasurable
  have h2 : ∫ ω, (∑ s ∈ Finset.Ico 0 (k : ℤ), Y (some s) ω) ^ 2 ∂P = k := by
    have h2 := IndepFun.variance_sum (s := Finset.Ico 0 (k : ℤ)) (X := fun s => Y (some s)) (μ := P)
      (fun s _ => hm2 _) fun s _ t _ hst => hi.indepFun (by simpa using hst)
    have h4 : ∫ ω, (∑ s ∈ Finset.Ico 0 (k : ℤ), Y (some s)) ω ∂P = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun s _ => (hm2 _).integrable one_le_two]
      exact Finset.sum_eq_zero fun s _ => hz s
    have h3 : ∀ s : ℤ, Var[Y (some s); P] = 1 := fun s => by
      rw [variance_of_integral_eq_zero (hm _).aemeasurable (hz s), hv]
    rw [variance_of_integral_eq_zero (Finset.aemeasurable_sum _ fun s _ => (hm _).aemeasurable) h4] at h2
    simpa [h3] using h2
  rw [integral_const_mul, h1, hv, one_mul, h2, div_eq_inv_mul]

/-- **The partial sums do not converge to a Brownian motion**, so with the two theorems above, the convergence of
the variances does not suffice in the Maxwell–Woodroofe theorem. -/
theorem not_tendsto_mix (hξ : 2⁻¹ ≤ P {ω | Y none ω = 0}) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W Q)
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ¬ TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess
        (fun j : ℕ => normalizedRow (fun t ω => Y none ω * Y (some t) ω) n j ω) n (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W ⟨t, t.2.1⟩ ω', (hWc ω').comp (by fun_prop)⟩ :
        C(unitInterval, ℝ))) (fun _ => P) Q := by
  intro h
  set F : Set C(unitInterval, ℝ) := {f | f 1 = 0} with hF
  have hFc : IsClosed F := isClosed_eq (by fun_prop) continuous_const
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hFc
  have h2 : Q.map (fun ω' => (⟨fun t : unitInterval => W ⟨t, t.2.1⟩ ω', (hWc ω').comp (by fun_prop)⟩ :
        C(unitInterval, ℝ))) F = 0 := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hFc.measurableSet]
    have h3 := (hW.hasLaw_eval 1).map_eq
    have h4 : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have h5 : Q.map (W 1) {0} = 0 := by rw [h3]; exact measure_singleton _
    rw [Measure.map_apply_of_aemeasurable (hW.aemeasurable 1) (measurableSet_singleton 0)] at h5
    exact h5
  have h6 : ∀ n : ℕ, 2⁻¹ ≤ P.map (fun ω => interpolatedProcess
      (fun j : ℕ => normalizedRow (fun t ω => Y none ω * Y (some t) ω) n j ω) n (linearClock n)) F := fun n => by
    rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hFc.measurableSet]
    refine hξ.trans (measure_mono fun ω hω => ?_)
    have hω : Y none ω = 0 := hω
    simp [hF, interpolatedProcess, interpolatedSum, normalizedRow, hω]
  have h7 : (2⁻¹ : ℝ≥0∞) ≤ 0 := by
    rw [← h2]
    refine le_trans ?_ h1
    exact le_limsup_of_frequently_le (Frequently.of_forall h6) (by isBoundedDefault)
  simp at h7

end FunctionalLimitExamples
