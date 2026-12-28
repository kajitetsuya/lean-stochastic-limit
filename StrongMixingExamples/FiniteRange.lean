/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing

/-!
# Functions of finitely many consecutive independent variables

Let `X i` be a function of `ε i, …, ε (i + m)`, where the `ε i` are independent, for example a moving average.
The mixing coefficients vanish at lags larger than `m`, so the theorems of `StrongMixing` hold with the same
moment conditions as for independent variables. With `m = 0` these are the classical theorems.

* `tendsto_sum_div_rpow`: the strong law of Marcinkiewicz and Zygmund under a moment of order `r`, `1 < r < 2`.
* `exists_ae_eventually_abs_sum_le`: the order `√(n log log n)` under second moments.
* `exists_forall_lintegral_iSup_rpow_le`: the order `n ^ (p / 2)` of the moments of order `p ≥ 2`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set StrongMixing
open scoped ENNReal

namespace StrongMixingExamples

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ε : ℕ → Ω → S} {X : ℕ → Ω → ℝ} {m : ℕ}

/-- The σ-algebra of the variables `ε k` with `k ∈ s`. -/
@[instance_reducible]
def blockSigma (ε : ℕ → Ω → S) (s : Set ℕ) : MeasurableSpace Ω := ⨆ k ∈ s, MeasurableSpace.comap (ε k) mS

omit [IsProbabilityMeasure μ] mΩ in
theorem blockSigma_mono (ε : ℕ → Ω → S) {s t : Set ℕ} (h : s ⊆ t) : blockSigma ε s ≤ blockSigma ε t :=
  biSup_mono h

/-- The filtration of the variables up to `j + m`. -/
def pastFiltration (hε : ∀ i, Measurable (ε i)) (m : ℕ) : Filtration ℕ mΩ where
  seq j := blockSigma ε (Iic (j + m))
  mono' _ _ h := blockSigma_mono ε (Iic_subset_Iic.2 (Nat.add_le_add_right h m))
  le' _ := iSup₂_le fun i _ => (hε i).comap_le

/-- The mixing rates: no restriction up to lag `m` and independence afterwards. -/
noncomputable def finiteRangeRate (m k : ℕ) : ℝ := if k ≤ m then 1 else 0

theorem antitone_finiteRangeRate (m : ℕ) : Antitone (finiteRangeRate m) := fun i j h => by
  unfold finiteRangeRate
  split_ifs <;> first | omega | norm_num

/-- On the unit interval, `mixingLength` is at most `m + 2`. -/
theorem mixingLength_le (m : ℕ) {u : ℝ} (hu : 0 < u) : mixingLength (finiteRangeRate m) u ≤ (m + 2 : ℕ) := by
  rw [mixingLength, tsum_eq_sum (s := Finset.range (m + 1)) fun k hk => indicator_of_notMem ?_ _]
  · have h1 : ∑ k ∈ Finset.range (m + 1), (Iio (2 * finiteRangeRate m k)).indicator (1 : ℝ → ℝ≥0∞) u ≤
        ∑ _k ∈ Finset.range (m + 1), 1 := Finset.sum_le_sum fun k _ => indicator_le_self _ (1 : ℝ → ℝ≥0∞) u
    refine (add_le_add le_rfl h1).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    push_cast; ring
  · have : ¬ k ≤ m := by simpa [Nat.lt_succ_iff] using hk
    simpa [finiteRangeRate, this] using hu.le

section

variable (hε : ∀ i, Measurable (ε i)) (hi : iIndepFun ε μ) (hX : ∀ i, Measurable[blockSigma ε (Icc i (i + m))] (X i))

include hε hi hX

omit hi [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_past (i : ℕ) : StronglyMeasurable[pastFiltration hε m i] (X i) :=
  ((hX i).mono (blockSigma_mono ε fun _ hk => hk.2) le_rfl).stronglyMeasurable

theorem alphaMixingLE_finiteRange (j i : ℕ) : StrongMixing.AlphaMixingLE μ (pastFiltration hε m j)
    (sequenceFutureSigmaAlgebra X (j + i)) (finiteRangeRate m i) := by
  have hle : sequenceFutureSigmaAlgebra X (j + i) ≤ blockSigma ε (Ici (j + i)) := iSup₂_le fun k hk => by
    exact ((hX k).mono (blockSigma_mono ε fun l hl => hk.trans hl.1) le_rfl).comap_le
  intro A B hA hB
  by_cases h : i ≤ m
  · rw [finiteRangeRate, ite_eq_left h]
    have h1 : μ.real (A ∩ B) ≤ 1 := measureReal_le_one
    have h2 : μ.real A ≤ 1 := measureReal_le_one
    have h3 : μ.real B ≤ 1 := measureReal_le_one
    have h4 : 0 ≤ μ.real (A ∩ B) := measureReal_nonneg
    have h5 : 0 ≤ μ.real A := measureReal_nonneg
    have h6 : 0 ≤ μ.real B := measureReal_nonneg
    rw [abs_le]; constructor <;> nlinarith
  · have hind : Indep (blockSigma ε (Iic (j + m))) (blockSigma ε (Ici (j + i))) μ :=
      indep_iSup_of_disjoint (fun k => (hε k).comap_le) hi (Set.disjoint_left.2 fun k h1 h2 => by
        simp only [mem_Iic, mem_Ici] at h1 h2; omega)
    have h1 := (Indep_iff _ _ μ).1 hind A B hA (hle B hB)
    rw [finiteRangeRate, ite_eq_right h, measureReal_def, h1, ENNReal.toReal_mul]
    simp [measureReal_def]

variable (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)

include hid

theorem tendsto_sum_div_rpow {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) (hXr : MemLp (X 0) (ENNReal.ofReal r) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (X i ω - ∫ ω, X i ω ∂μ)) / (n : ℝ) ^ r⁻¹)
      atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  refine tendsto_sum_div_rpow_of_mixing (ν := μ) (Z := X 0) hr1 hr2 (antitone_finiteRangeRate m)
    (stronglyMeasurable_past hε hX) (levelMixingLE_of_sequenceFutureSigmaAlgebra (alphaMixingLE_finiteRange hε hi hX))
    (fun k t => ?_) hXr ?_
  · have hB : MeasurableSet {x : ℝ | t < ‖x‖ₑ} := measurableSet_lt measurable_const measurable_eNorm
    exact ((hid k).measure_mem_eq hB).le
  · have h1 : ∀ k ∉ Finset.range (m + 1), ENNReal.ofReal (((k : ℝ) + 1) ^ (r - 2)) *
        ∫⁻ u in Ioo 0 (2 * finiteRangeRate m k), normQuantile μ (X 0) u ^ r = 0 := fun k hk => by
      have : ¬ k ≤ m := by simpa [Nat.lt_succ_iff] using hk
      simp [finiteRangeRate, this]
    rw [tsum_eq_sum h1]
    refine (ENNReal.sum_lt_top.2 fun k _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
    refine (lintegral_normQuantile_rpow_le hXr.aestronglyMeasurable hr0 _).trans_lt ?_
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hr0) ENNReal.ofReal_ne_top
      hXr.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hr0.le] at this

omit hε hi hX hid in
theorem lintegral_mixingLength_mul_ne_top {p s : ℝ} (hs : 0 ≤ s) (hp : 0 < p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ) :
    ∫⁻ u in Ioo 0 1, mixingLength (finiteRangeRate m) u ^ s * normQuantile μ (X 0) u ^ p ≠ ∞ := by
  have h1 : ∫⁻ u in Ioo 0 1, normQuantile μ (X 0) u ^ p ≠ ∞ := by
    refine ((lintegral_normQuantile_rpow_le hXp.aestronglyMeasurable hp _).trans_lt ?_).ne
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by simpa using hp) ENNReal.ofReal_ne_top
      hXp.eLpNorm_lt_top
    rwa [ENNReal.toReal_ofReal hp.le] at this
  have h2 : ((m + 2 : ℕ) : ℝ≥0∞) ^ s ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hs (ENNReal.natCast_ne_top _)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h2 h1) ?_
  rw [← lintegral_const_mul' _ _ h2]
  exact setLIntegral_mono' measurableSet_Ioo fun u hu =>
    mul_le_mul' (ENNReal.rpow_le_rpow (mixingLength_le m hu.1) hs) le_rfl

theorem exists_ae_eventually_abs_sum_le (hX2 : MemLp (X 0) 2 μ) (hX0 : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * Real.log (Real.log n)) := by
  have h := lintegral_mixingLength_mul_ne_top (μ := μ) (m := m) (s := 1) (p := 2) zero_le_one two_pos (by simpa using hX2)
  refine exists_ae_eventually_abs_sum_le_of_mixing (q := normQuantile μ (X 0)) (isQuantileBound_tailQuantile μ _)
    (antitone_finiteRangeRate m) (stronglyMeasurable_past hε hX) (fun i => (hid i).memLp_iff.2 hX2)
    (fun i => by rw [(hid i).integral_eq, hX0]) (alphaMixingLE_finiteRange hε hi hX)
    (fun k u _ => (normQuantile_eq_of_identDistrib (hid k) u).le) ?_
  simpa using h

theorem exists_forall_lintegral_iSup_rpow_le {p : ℝ} (hp : 2 ≤ p) (hXp : MemLp (X 0) (ENNReal.ofReal p) μ)
    (hX0 : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
      ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, X i ω‖ₑ ^ p ∂μ ≤ C * (n : ℝ≥0∞) ^ (p / 2) := by
  have hX2 : MemLp (X 0) 2 μ := hXp.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp)
  exact StrongMixing.exists_forall_lintegral_iSup_rpow_le (q := normQuantile μ (X 0)) (isQuantileBound_tailQuantile μ _)
    (antitone_finiteRangeRate m) (stronglyMeasurable_past hε hX) (fun i => (hid i).memLp_iff.2 hX2)
    (fun i => by rw [(hid i).integral_eq, hX0]) (alphaMixingLE_finiteRange hε hi hX)
    (fun k u _ => (normQuantile_eq_of_identDistrib (hid k) u).le) hp
    (lintegral_mixingLength_mul_ne_top (by linarith) (by linarith) hXp)

end

end StrongMixingExamples
