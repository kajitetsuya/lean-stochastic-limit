/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimitExamples.Variance
import Mathlib.Probability.IdentDistribIndep

/-!
# A moving average with second moments only

`tendstoInDistribution_ma`: the functional central limit theorem for `X t = ε t + θ ε (t - 1)`, where the
innovations are independent and identically distributed with a finite second moment, from the theorem for
ρ-mixing sequences.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped ENNReal NNReal

namespace FunctionalLimitExamples

section MA
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- The conditions of the ρ-mixing theorem for a moving average: the coefficients are `1` at distance one and
zero from distance two on. -/
theorem rhoMixing_ma (θ : ℝ) (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (h2 : MemLp (ε 0) 2 P) (hz : ∫ ω, ε 0 ω ∂P = 0) :
    ∃ 𝒜 : ℤ → MeasurableSpace Ω, (∀ s, 𝒜 s ≤ mΩ) ∧
      (∀ (j : ℕ) t, RhoMixingLE P (pastSigmaAlgebra 𝒜 t) (futureSigmaAlgebra 𝒜 (t + 2 ^ j)) (if j = 0 then 1 else 0)) ∧
      (∀ t, StronglyMeasurable[𝒜 t] fun ω => ε t ω + θ * ε (t - 1) ω) ∧
      (∀ t, IdentDistrib (fun ω => ε t ω + θ * ε (t - 1) ω) (fun ω => ε 0 ω + θ * ε (0 - 1) ω) P P) ∧
      MemLp (fun ω => ε 0 ω + θ * ε (0 - 1) ω) 2 P ∧ ∫ ω, ε 0 ω + θ * ε (0 - 1) ω ∂P = 0 := by
  have hm2 : ∀ t, MemLp (ε t) 2 P := fun t => (hid t).memLp_iff.2 h2
  have hz' : ∀ t, ∫ ω, ε t ω ∂P = 0 := fun t => by rw [(hid t).integral_eq, hz]
  set base : ℤ → MeasurableSpace Ω := fun s => MeasurableSpace.comap (ε s) inferInstance with hbase
  have hle : ∀ s, base s ≤ mΩ := fun s => (hm s).comap_le
  set 𝒜 : ℤ → MeasurableSpace Ω := fun t => base t ⊔ base (t - 1)
  refine ⟨𝒜, fun s => sup_le (hle _) (hle _), fun j t => ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · split_ifs with h
    · exact .one _ _
    · have h1 : (2 : ℤ) ≤ 2 ^ j := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 h)
      have hI : Indep (⨆ s ∈ Set.Iic t, base s) (⨆ s ∈ Set.Ici (t + 1), base s) P :=
        indep_iSup_of_disjoint hle hi (Set.disjoint_left.2 fun s h1 h2 => by
          simp only [Set.mem_Iic, Set.mem_Ici] at h1 h2; omega)
      refine (RhoMixingLE.of_indep (iSup₂_le fun s _ => hle s) (iSup₂_le fun s _ => hle s) hI).mono
        (iSup₂_le fun s hs => ?_) (iSup₂_le fun s hs => ?_)
      · simp only [Set.mem_Iic] at hs
        exact sup_le (le_iSup₂_of_le s hs le_rfl) (le_iSup₂_of_le (s - 1) (by simp only [Set.mem_Iic]; omega) le_rfl)
      · simp only [Set.mem_Ici] at hs
        exact sup_le (le_iSup₂_of_le s (by simp only [Set.mem_Ici]; omega) le_rfl)
          (le_iSup₂_of_le (s - 1) (by simp only [Set.mem_Ici]; omega) le_rfl)
  · refine Measurable.stronglyMeasurable (Measurable.add ?_ (Measurable.const_mul ?_ _))
    · exact (comap_measurable (ε t)).mono le_sup_left le_rfl
    · exact (comap_measurable (ε (t - 1))).mono le_sup_right le_rfl
  · have h1 : IdentDistrib (fun ω => (ε t ω, ε (t - 1) ω)) (fun ω => (ε 0 ω, ε (0 - 1) ω)) P P :=
      (hid t).prodMk ((hid (t - 1)).trans (hid (0 - 1)).symm) (hi.indepFun (by omega)) (hi.indepFun (by omega))
    exact h1.comp (measurable_fst.add (measurable_snd.const_mul θ))
  · exact (hm2 0).add ((hm2 _).const_mul θ)
  · rw [integral_add ((hm2 0).integrable one_le_two) (((hm2 _).integrable one_le_two).const_mul θ),
      integral_const_mul, hz', hz']; simp

theorem summable_ma : Summable fun j : ℕ => if j = 0 then (1 : ℝ) else 0 :=
  summable_of_ne_finset_zero (s := {0}) (by simp)

/-- The interpolated path of the moving average is uniformly close to the partial sums. -/
theorem tendsto_measure_interpolatedProcess_ma (θ : ℝ) (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (h2 : MemLp (ε 0) 2 P) (hz : ∫ ω, ε 0 ω ∂P = 0) {δ : ℝ}
    (hδ : 0 < δ) : Tendsto (fun n : ℕ => P {ω | ∃ t, δ ≤ dist
      (interpolatedProcess (fun j : ℕ => normalizedRow (fun t ω => ε t ω + θ * ε (t - 1) ω) n j ω) n
        (linearClock n) t)
      (prefixSum (Finset.Ico 0 (n : ℤ)) (fun s => normalizedRow (fun t ω => ε t ω + θ * ε (t - 1) ω) n s ω)
        ⌊linearClock n t⌋₊)}) atTop (𝓝 0) := by
  obtain ⟨𝒜, h1, h2, h3, h4, h5, h6⟩ := rhoMixing_ma θ hm hi hid h2 hz
  exact (isRhoMixingArray_normalizedRow h1 h2 summable_ma h3 h4 h5
    h6).isMaxwellWoodroofe.tendsto_measure_interpolatedProcess monotone_linearClock
      (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2) hδ

/-- `X t = ε t + θ ε (t - 1)` with independent and identically distributed innovations in `L²`: the
partial sums converge to a Brownian motion with variance `(1 + θ)² σ²`. -/
theorem tendstoInDistribution_ma (θ : ℝ) (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hid : ∀ t, IdentDistrib (ε t) (ε 0) P P) (h2 : MemLp (ε 0) 2 P) (hz : ∫ ω, ε 0 ω ∂P = 0)
    {v : ℝ≥0} (hv : ∫ ω, ε 0 ω ^ 2 ∂P = v)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W Q) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun (n : ℕ) ω => interpolatedProcess
        (fun j : ℕ => normalizedRow (fun t ω => ε t ω + θ * ε (t - 1) ω) n j ω) n (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W (((1 + θ) ^ 2 * v).toNNReal * ⟨t, t.2.1⟩) ω',
        (hWc ω').comp (by fun_prop)⟩ : C(unitInterval, ℝ))) (fun _ => P) Q := by
  have hm2 : ∀ t, MemLp (ε t) 2 P := fun t => (hid t).memLp_iff.2 h2
  have hz' : ∀ t, ∫ ω, ε t ω ∂P = 0 := fun t => by rw [(hid t).integral_eq, hz]
  have hv' : ∀ t, ∫ ω, ε t ω ^ 2 ∂P = v := fun t => by
    rw [← hv]; exact ((hid t).comp (measurable_id.pow_const 2)).integral_eq
  obtain ⟨𝒜, a1, a2, a3, a4, a5, a6⟩ := rhoMixing_ma θ hm hi hid h2 hz
  refine tendstoInDistribution_of_rhoMixing a1 a2 summable_ma a3 a4 a5 a6 ?_ hW hWm hWc
  · have hA := tendsto_integral_add_sq_div (P := P) (A := fun n ω => (1 + θ) * ∑ t ∈ Finset.Ico 0 (n : ℤ), ε t ω)
      (B := fun n ω => θ * (ε (-1) ω - ε (n - 1) ω)) (v := (1 + θ) ^ 2 * v) (C := θ ^ 2 * (4 * v))
      (fun n => (memLp_finsetSum _ fun t _ => hm2 t).const_mul _)
      (fun n => ((hm2 _).sub (hm2 _)).const_mul _) (fun n => ?_) (fun n => ?_)
    · rw [Real.coe_toNNReal _ (by positivity)]
      refine hA.congr fun n => ?_
      congr 2; ext ω
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Ico_sub_one (fun t => ε t ω)]
      ring
    · simp only [mul_pow]
      rw [integral_const_mul, integral_sq_sum_of_iIndepFun hm2 hi hz' hv']; ring
    · simp only [mul_pow]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc _ ≤ ∫ ω, (2 * ε (-1) ω ^ 2 + 2 * ε (n - 1) ω ^ 2) ∂P :=
            integral_mono ((hm2 _).sub (hm2 _)).integrable_sq
              (((hm2 _).integrable_sq.const_mul 2).add ((hm2 _).integrable_sq.const_mul 2))
              fun ω => by
                have := sq_nonneg (ε (-1) ω + ε (n - 1) ω)
                simp only [Pi.sub_apply]; nlinarith
        _ = _ := by
            rw [integral_add ((hm2 _).integrable_sq.const_mul 2) ((hm2 _).integrable_sq.const_mul 2),
              integral_const_mul, integral_const_mul, hv', hv']; ring
end MA

end FunctionalLimitExamples
