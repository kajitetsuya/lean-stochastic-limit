/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.InMeasure
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Process.Filtration

/-!
# Domination between adapted sums and their compensators

For nonnegative adapted variables `Z 0, Z 1, …`, the sum `∑_{j < K} Z j` and its compensator
`∑_{j < K} E[Z j | ℱ j]` control each other in probability. These are the discrete forms of
Lenglart's (1977) domination inequalities; the first goes back to Dvoretzky (1972). They let one pass
between conditions on realized quantities (such as `∑ X²` and `max |X|`) and on conditional ones
(such as the conditional variance and the conditional Lindeberg condition), which is how the
various forms of the martingale central limit theorem are related.

## Main statements

* `measureReal_sum_ge_le`: `P(∑ Z ≥ ε) ≤ δ / ε + P(∑ E[Z | ℱ] > δ)`.
* `measureReal_compensator_ge_le`: `P(∑ E[Z | ℱ] ≥ ε) ≤ (δ + E W) / ε + P(∑ Z > δ)` when every
  `Z j ≤ W`.
* `measureReal_abs_sum_sub_compensator_ge_le`: if `0 ≤ Z j ≤ b`, then
  `P(|∑ Z - ∑ E[Z | ℱ]| ≥ ε) ≤ b M / ε² + P(∑ E[Z | ℱ] > M)`.
* `tendstoInMeasure_sum_of_compensator`, `tendstoInMeasure_compensator_of_sum`: the resulting
  equivalence of `∑ Z → 0` and `∑ E[Z | ℱ] → 0` for arrays.
* `tendstoInMeasure_sum_sub_compensator`: `∑ Z - ∑ E[Z | ℱ] → 0` for arrays under a conditional
  Lindeberg condition and tightness.
* `tendsto_measure_exists_sum_sub_compensator`: the same uniformly over partial sums. With `Z = X²`
  it is the first part of Theorem 2.23 of Hall and Heyde (1980).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

/-! ### Deterministic lemmas -/

section Deterministic

variable {v : ℕ → ℝ} {c : ℝ}

theorem sum_range_mono_of_nonneg (hv : ∀ j, 0 ≤ v j) :
    Monotone fun k => ∑ j ∈ Finset.range k, v j :=
  monotone_nat_of_le_succ fun k => by
    rw [Finset.sum_range_succ]
    linarith [hv k]

/-- A geometric sum started at `J` is at most two. -/
theorem sum_half_pow_sub_le (J n : ℕ) :
    ∑ k ∈ Finset.range n, (if J ≤ k then (1 / 2 : ℝ) ^ (k - J) else 0) ≤ 2 := by
  rw [← Finset.sum_filter]
  have h1 : ∑ k ∈ (Finset.range n).filter (J ≤ ·), (1 / 2 : ℝ) ^ (k - J) ≤
      ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i := by
    rw [← Finset.sum_image (s := (Finset.range n).filter (J ≤ ·)) (g := fun k => k - J)
      (f := fun i => (1 / 2 : ℝ) ^ i)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => by positivity
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      have := Finset.mem_range.1 (Finset.mem_filter.1 hk).1
      exact Finset.mem_range.2 (by omega)
    · intro a ha b hb hab
      have h1 := (Finset.mem_filter.1 ha).2
      have h2 := (Finset.mem_filter.1 hb).2
      simp only at hab
      omega
  refine h1.trans ?_
  have := Summable.sum_le_tsum (Finset.range n) (fun i _ => by positivity)
    summable_geometric_two
  rwa [tsum_geometric_two] at this

/-- Summing `v j` only while the sum including `v j` is at most `c` gives at most `c`. -/
theorem sum_ite_succ_le (hv : ∀ j, 0 ≤ v j) (hc : 0 ≤ c) (K : ℕ) :
    ∑ j ∈ Finset.range K, (if ∑ i ∈ Finset.range (j + 1), v i ≤ c then v j else 0) ≤ c := by
  induction K with
  | zero => simpa using hc
  | succ K ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · refine le_trans ?_ h
      rw [Finset.sum_range_succ]
      gcongr with j _
      split_ifs
      · exact le_rfl
      · exact hv j
    · simpa using ih

/-- Summing `v j` only while the sum before `v j` is at most `c` gives at most `c + W`, if every
`v j ≤ W`. -/
theorem sum_ite_le (hv : ∀ j, 0 ≤ v j) (hc : 0 ≤ c) {W : ℝ} (hW0 : 0 ≤ W) (K : ℕ)
    (hW : ∀ j < K, v j ≤ W) :
    ∑ j ∈ Finset.range K, (if ∑ i ∈ Finset.range j, v i ≤ c then v j else 0) ≤ c + W := by
  induction K with
  | zero => simpa using add_nonneg hc hW0
  | succ K ih =>
    rw [Finset.sum_range_succ]
    split_ifs with h
    · refine add_le_add (le_trans ?_ h) (hW K (Nat.lt_succ_self K))
      gcongr with j _
      split_ifs
      · exact le_rfl
      · exact hv j
    · simpa using ih fun j hj => hW j (hj.trans (Nat.lt_succ_self K))

end Deterministic

/-! ### Inequalities for one row -/

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The compensator `∑_{j < k} E[Z j | ℱ j]` of the sum `∑_{j < k} Z j`. -/
noncomputable def compensator (Z : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (k : ℕ)
    (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, (μ[Z j | ℱ j]) ω

variable {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}

theorem stronglyMeasurable_compensator {k i : ℕ} (h : k ≤ i + 1) :
    StronglyMeasurable[ℱ i] (compensator Z ℱ μ k) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ hj =>
    stronglyMeasurable_condExp.mono (ℱ.mono (by have := Finset.mem_range.1 hj; omega))

theorem measurable_compensator (k : ℕ) : Measurable (compensator Z ℱ μ k) :=
  ((stronglyMeasurable_compensator (Nat.le_succ k)).mono (ℱ.le k)).measurable

theorem integrable_compensator (k : ℕ) : Integrable (compensator Z ℱ μ k) μ :=
  integrable_finsetSum _ fun _ _ => integrable_condExp

theorem stronglyMeasurable_partialSum {G : Type*} [NormedAddCommGroup G] {X : ℕ → Ω → G}
    (hX : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (k : ℕ) :
    StronglyMeasurable[ℱ k] fun ω => ∑ j ∈ Finset.range k, X j ω :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj => (hX j).mono (ℱ.mono (Finset.mem_range.1 hj))

theorem ae_condExp_nonneg (h0 : ∀ j ω, 0 ≤ Z j ω) : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (μ[Z j | ℱ j]) ω :=
  ae_all_iff.2 fun j => condExp_nonneg (ae_of_all _ (h0 j))

theorem ae_compensator_nonneg (h0 : ∀ j ω, 0 ≤ Z j ω) (k : ℕ) :
    ∀ᵐ ω ∂μ, 0 ≤ compensator Z ℱ μ k ω := by
  filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) h0] with ω hω
  exact Finset.sum_nonneg fun j _ => hω j

theorem ae_compensator_mono {Z' : ℕ → Ω → ℝ} (hZ : ∀ j, Integrable (Z j) μ)
    (hZ' : ∀ j, Integrable (Z' j) μ) (h : ∀ j ω, Z j ω ≤ Z' j ω) (k : ℕ) :
    ∀ᵐ ω ∂μ, compensator Z ℱ μ k ω ≤ compensator Z' ℱ μ k ω := by
  filter_upwards [ae_all_iff.2 fun j => condExp_mono (m := ℱ j) (hZ j) (hZ' j)
    (ae_of_all _ (h j))] with ω hω
  exact Finset.sum_le_sum fun j _ => hω j

variable [IsProbabilityMeasure μ]

/-- For predictable events `s j ∈ ℱ j`, `E ∑ 1_{s j} Z j = E ∑ 1_{s j} E[Z j | ℱ j]`. -/
theorem integral_sum_indicator_eq (hZ : ∀ j, Integrable (Z j) μ) {s : ℕ → Set Ω}
    (hs : ∀ j, MeasurableSet[ℱ j] (s j)) (K : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range K, (s j).indicator (Z j) ω ∂μ =
      ∫ ω, ∑ j ∈ Finset.range K, (s j).indicator (μ[Z j | ℱ j]) ω ∂μ := by
  rw [integral_finsetSum _ fun j _ => (hZ j).indicator (ℱ.le j _ (hs j)),
    integral_finsetSum _ fun j _ => integrable_condExp.indicator (ℱ.le j _ (hs j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator (ℱ.le j _ (hs j)), integral_indicator (ℱ.le j _ (hs j)),
    setIntegral_condExp (ℱ.le j) (hZ j) (hs j)]

private theorem integral_le_of_ae_le_const {f : Ω → ℝ} (hf : Integrable f μ) {C : ℝ}
    (h : ∀ᵐ ω ∂μ, f ω ≤ C) : ∫ ω, f ω ∂μ ≤ C := by
  simpa using integral_mono_ae hf (integrable_const C) h

/-- Markov's inequality after stopping: if `S` agrees off `B` with a nonnegative `S'` of mean at
most `C`, then `P(S ≥ ε) ≤ C / ε + P(B)`. -/
private theorem measureReal_ge_le_of_agree {S S' : Ω → ℝ} (hS' : Integrable S' μ)
    (h0 : 0 ≤ᵐ[μ] S') {C : ℝ} (hC : ∫ ω, S' ω ∂μ ≤ C) {B : Set Ω}
    (hB : ∀ᵐ ω ∂μ, ω ∉ B → S ω = S' ω) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ S ω} ≤ C / ε + μ.real B := by
  have h1 : μ.real {ω | ε ≤ S ω} ≤ μ.real ({ω | ε ≤ S' ω} ∪ B) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hB] with ω hω (h : ε ≤ S ω)
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · exact Or.inl (show ε ≤ S' ω by rw [← hω hb]; exact h)
  have h2 := mul_meas_ge_le_integral_of_nonneg h0 hS' ε
  have h3 : μ.real {ω | ε ≤ S' ω} ≤ C / ε := by
    rw [le_div_iff₀ hε, mul_comm]
    exact h2.trans hC
  linarith [measureReal_union_le (μ := μ) {ω | ε ≤ S' ω} B]

/-- **The sum is dominated by its compensator**: for nonnegative adapted `Z j`,
`P(∑ Z ≥ ε) ≤ δ / ε + P(∑ E[Z | ℱ] > δ)`. -/
theorem measureReal_sum_ge_le (hZ : ∀ j, Integrable (Z j) μ) (h0 : ∀ j ω, 0 ≤ Z j ω) (K : ℕ)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    μ.real {ω | ε ≤ ∑ j ∈ Finset.range K, Z j ω} ≤
      δ / ε + μ.real {ω | δ < compensator Z ℱ μ K ω} := by
  set s : ℕ → Set Ω := fun j => {ω | compensator Z ℱ μ (j + 1) ω ≤ δ} with hs
  have hsm : ∀ j, MeasurableSet[ℱ j] (s j) := fun j =>
    (stronglyMeasurable_compensator le_rfl).measurable measurableSet_Iic
  refine measureReal_ge_le_of_agree (μ := μ)
    (S' := fun ω => ∑ j ∈ Finset.range K, (s j).indicator (Z j) ω)
    (integrable_finsetSum _ fun j _ => (hZ j).indicator (ℱ.le j _ (hsm j)))
    (ae_of_all _ fun ω => Finset.sum_nonneg fun j _ => indicator_nonneg (fun ω _ => h0 j ω) ω)
    ?_ ?_ hε
  · rw [integral_sum_indicator_eq hZ hsm]
    refine integral_le_of_ae_le_const (integrable_finsetSum _ fun j _ =>
      integrable_condExp.indicator (ℱ.le j _ (hsm j))) ?_
    filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) h0] with ω hω
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (sum_ite_succ_le hω hδ K)
    simp only [indicator_apply, hs, mem_ofPred_eq, compensator]
  · filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) h0] with ω hω hb
    refine Finset.sum_congr rfl fun j hj => (indicator_of_mem ?_ _).symm
    exact (sum_range_mono_of_nonneg hω (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).trans
      (not_lt.1 hb)

/-- **The compensator is dominated by the sum**, up to the size of the summands: for nonnegative
adapted `Z j ≤ W`, `P(∑ E[Z | ℱ] ≥ ε) ≤ (δ + E W) / ε + P(∑ Z > δ)`. -/
theorem measureReal_compensator_ge_le (hZm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j))
    (hZ : ∀ j, Integrable (Z j) μ) (h0 : ∀ j ω, 0 ≤ Z j ω) (K : ℕ) {W : Ω → ℝ}
    (hW : Integrable W μ) (hW0 : ∀ ω, 0 ≤ W ω) (hZW : ∀ j < K, ∀ ω, Z j ω ≤ W ω)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    μ.real {ω | ε ≤ compensator Z ℱ μ K ω} ≤
      (δ + ∫ ω, W ω ∂μ) / ε + μ.real {ω | δ < ∑ j ∈ Finset.range K, Z j ω} := by
  set s : ℕ → Set Ω := fun j => {ω | ∑ i ∈ Finset.range j, Z i ω ≤ δ} with hs
  have hsm : ∀ j, MeasurableSet[ℱ j] (s j) := fun j =>
    (stronglyMeasurable_partialSum hZm j).measurable measurableSet_Iic
  refine measureReal_ge_le_of_agree (μ := μ)
    (S' := fun ω => ∑ j ∈ Finset.range K, (s j).indicator (μ[Z j | ℱ j]) ω)
    (integrable_finsetSum _ fun j _ => integrable_condExp.indicator (ℱ.le j _ (hsm j)))
    ?_ ?_ ?_ hε
  · filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) h0] with ω hω
    exact Finset.sum_nonneg fun j _ => indicator_apply_nonneg fun _ => hω j
  · rw [← integral_sum_indicator_eq hZ hsm]
    calc ∫ ω, ∑ j ∈ Finset.range K, (s j).indicator (Z j) ω ∂μ ≤ ∫ ω, (δ + W ω) ∂μ := by
          refine integral_mono (integrable_finsetSum _ fun j _ =>
            (hZ j).indicator (ℱ.le j _ (hsm j))) ((integrable_const δ).add hW) fun ω => ?_
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
            (sum_ite_le (fun j => h0 j ω) hδ (hW0 ω) K fun j hj => hZW j hj ω)
          simp only [indicator_apply, hs, mem_ofPred_eq]
      _ = δ + ∫ ω, W ω ∂μ := by
          rw [integral_add (integrable_const δ) hW]
          simp
  · refine ae_of_all _ fun ω hb => ?_
    refine Finset.sum_congr rfl fun j hj => (indicator_of_mem ?_ _).symm
    exact (sum_range_mono_of_nonneg (fun j => h0 j ω) (Finset.mem_range.1 hj).le).trans
      (not_lt.1 hb)

omit [IsProbabilityMeasure μ] in
/-- Orthogonality, real form: a bounded `m₀`-measurable multiplier integrates `f - E[f | m₀]` to
zero. -/
theorem integral_mul_sub_condExp_eq_zero_real [IsFiniteMeasure μ] {m₀ : MeasurableSpace Ω}
    (hm : m₀ ≤ mΩ) {W f : Ω → ℝ} (hW : StronglyMeasurable[m₀] W) {B : ℝ}
    (hWB : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ B) (hf : Integrable f μ) :
    ∫ ω, W ω * (f ω - (μ[f | m₀]) ω) ∂μ = 0 := by
  have hWm : AEStronglyMeasurable[mΩ] W μ := (hW.mono hm).aestronglyMeasurable
  have h1 : Integrable (fun ω => W ω * f ω) μ := hf.bdd_mul hWm hWB
  have h2 : Integrable (fun ω => W ω * (μ[f | m₀]) ω) μ := integrable_condExp.bdd_mul hWm hWB
  have h3 : μ[fun ω => W ω * f ω | m₀] =ᵐ[μ] fun ω => W ω * (μ[f | m₀]) ω :=
    condExp_mul_of_stronglyMeasurable_left hW h1 hf
  simp_rw [mul_sub]
  rw [integral_sub h1 h2, ← integral_condExp hm (f := fun ω => W ω * f ω), integral_congr_ae h3,
    sub_self]

/-- **The sum is close to its compensator** when the summands are small: for adapted
`0 ≤ Z j ≤ b`, `P(|∑ Z - ∑ E[Z | ℱ]| ≥ ε) ≤ b M / ε² + P(∑ E[Z | ℱ] > M)`. -/
theorem measureReal_abs_sum_sub_compensator_ge_le
    (hZm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j)) (h0 : ∀ j ω, 0 ≤ Z j ω) {b : ℝ}
    (hb : ∀ j ω, Z j ω ≤ b) (K : ℕ) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    μ.real {ω | ε ≤ |∑ j ∈ Finset.range K, Z j ω - compensator Z ℱ μ K ω|} ≤
      b * M / ε ^ 2 + μ.real {ω | M < compensator Z ℱ μ K ω} := by
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hb0 : 0 ≤ b := (h0 0 hΩ.some).trans (hb 0 _)
  have hZms : ∀ j, StronglyMeasurable (Z j) := fun j => (hZm j).mono (ℱ.le _)
  have hZb : ∀ j ω, ‖Z j ω‖ ≤ b := fun j ω => by
    rw [Real.norm_of_nonneg (h0 j ω)]; exact hb j ω
  have hZ : ∀ j, Integrable (Z j) μ := fun j =>
    Integrable.of_bound (hZms j).aestronglyMeasurable b (ae_of_all _ (hZb j))
  have hEb : ∀ᵐ ω ∂μ, ∀ j, ‖(μ[Z j | ℱ j]) ω‖ ≤ b := ae_all_iff.2 fun j =>
    ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ (hZb j))
  have hE0 := ae_condExp_nonneg (μ := μ) (ℱ := ℱ) h0
  set s : ℕ → Set Ω := fun j => {ω | compensator Z ℱ μ (j + 1) ω ≤ M} with hs
  have hsm : ∀ j, MeasurableSet[ℱ j] (s j) := fun j =>
    (stronglyMeasurable_compensator le_rfl).measurable measurableSet_Iic
  -- the stopped differences and their sums
  set D : ℕ → Ω → ℝ := fun j => (s j).indicator fun ω => Z j ω - (μ[Z j | ℱ j]) ω with hD
  set N : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, D j ω with hN
  have hDm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (D j) := fun j =>
    ((hZm j).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ j)))).indicator
      (ℱ.mono (Nat.le_succ j) _ (hsm j))
  have hNm : ∀ k, StronglyMeasurable[ℱ k] (N k) := stronglyMeasurable_partialSum hDm
  have hDb : ∀ᵐ ω ∂μ, ∀ j, ‖D j ω‖ ≤ 2 * b := by
    filter_upwards [hEb] with ω hω j
    simp only [hD, indicator_apply]
    split_ifs
    · refine (norm_sub_le _ _).trans ?_
      linarith [hZb j ω, hω j]
    · simpa using hb0
  have hNb : ∀ k, ∀ᵐ ω ∂μ, ‖N k ω‖ ≤ k * (2 * b) := fun k => by
    filter_upwards [hDb] with ω hω
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hω j).trans ?_)
    simp
  have hbi : ∀ {f : Ω → ℝ} {B : ℝ}, StronglyMeasurable f → (∀ᵐ ω ∂μ, ‖f ω‖ ≤ B) → Integrable f μ :=
    fun hf hB => Integrable.of_bound hf.aestronglyMeasurable _ hB
  have hDms : ∀ j, StronglyMeasurable (D j) := fun j => (hDm j).mono (ℱ.le _)
  have hNms : ∀ j, StronglyMeasurable (N j) := fun j => (hNm j).mono (ℱ.le _)
  have hDi : ∀ j, Integrable (D j) μ := fun j => hbi (hDms j) (hDb.mono fun ω hω => hω j)
  have hsq : ∀ {f : Ω → ℝ} {B : ℝ}, StronglyMeasurable f → (∀ᵐ ω ∂μ, ‖f ω‖ ≤ B) →
      Integrable (fun ω => f ω ^ 2) μ := fun {f B} hf hB =>
    hbi (B := B ^ 2) (hf.pow 2) (hB.mono fun ω hω => by
      rw [norm_pow]; gcongr)
  -- the variance of one difference
  have hvar : ∀ j, ∫ ω, D j ω ^ 2 ∂μ ≤ b * ∫ ω, (s j).indicator (Z j) ω ∂μ := fun j => by
    have horth := integral_mul_sub_condExp_eq_zero_real (μ := μ) (ℱ.le j) (B := b)
      ((stronglyMeasurable_condExp (μ := μ) (m := ℱ j) (f := Z j)).indicator (hsm j))
      (by
        filter_upwards [hEb] with ω hω
        simp only [indicator_apply]
        split_ifs
        · exact hω j
        · simpa using hb0) (hZ j)
    have hi1 : Integrable (fun ω => (s j).indicator (μ[Z j | ℱ j]) ω *
        (Z j ω - (μ[Z j | ℱ j]) ω)) μ :=
      ((hZ j).sub integrable_condExp).bdd_mul (c := b)
        ((stronglyMeasurable_condExp.mono (ℱ.le j)).indicator (ℱ.le j _ (hsm j))).aestronglyMeasurable
        (by
          filter_upwards [hEb] with ω hω
          simp only [indicator_apply]
          split_ifs
          · exact hω j
          · simpa using hb0)
    rw [← add_zero (∫ ω, D j ω ^ 2 ∂μ), ← horth,
      ← integral_add (hsq (hDms j) (hDb.mono fun ω hω => hω j)) hi1, ← integral_const_mul]
    refine integral_mono_ae ((hsq (hDms j) (hDb.mono fun ω hω => hω j)).add hi1)
      (((hZ j).indicator (ℱ.le j _ (hsm j))).const_mul b) ?_
    filter_upwards [hE0] with ω hω
    simp only [hD, indicator_apply]
    split_ifs
    · nlinarith [h0 j ω, hb j ω, hω j, mul_nonneg (h0 j ω) (hω j),
        mul_le_mul_of_nonneg_left (hb j ω) (h0 j ω)]
    · simp
  -- orthogonality
  have hNsq : ∀ k, ∫ ω, N k ω ^ 2 ∂μ = ∑ j ∈ Finset.range k, ∫ ω, D j ω ^ 2 ∂μ := fun k => by
    induction k with
    | zero => simp [hN]
    | succ k ih =>
      have hcross : ∫ ω, N k ω * D k ω ∂μ = 0 := by
        have h := integral_mul_sub_condExp_eq_zero_real (μ := μ) (ℱ.le k)
          ((hNm k).indicator (hsm k)) (B := k * (2 * b)) (by
            filter_upwards [hNb k] with ω hω
            simp only [indicator_apply]
            split_ifs
            · exact hω
            · simp only [norm_zero]; positivity) (hZ k)
        rw [← h]
        congr 1
        funext ω
        simp only [hD, indicator_apply]
        split_ifs <;> ring
      have hNi := hsq (hNms k) (hNb k)
      have hDi2 := hsq (hDms k) (hDb.mono fun ω hω => hω k)
      have hci : Integrable (fun ω => 2 * (N k ω * D k ω)) μ :=
        ((hDi k).bdd_mul (hNms k).aestronglyMeasurable (hNb k)).const_mul 2
      rw [Finset.sum_range_succ, ← ih]
      have e : ∀ ω, N (k + 1) ω ^ 2 = N k ω ^ 2 + 2 * (N k ω * D k ω) + D k ω ^ 2 := fun ω => by
        simp only [hN, Finset.sum_range_succ]; ring
      simp_rw [e]
      have h12 : Integrable (fun ω => N k ω ^ 2 + 2 * (N k ω * D k ω)) μ := hNi.add hci
      rw [integral_add h12 hDi2, integral_add hNi hci, integral_const_mul, hcross]
      ring
  have hEN : ∫ ω, N K ω ^ 2 ∂μ ≤ b * M := by
    rw [hNsq]
    refine (Finset.sum_le_sum fun j _ => hvar j).trans ?_
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun j _ => (hZ j).indicator (ℱ.le j _ (hsm j))]
    gcongr
    rw [integral_sum_indicator_eq hZ hsm]
    refine integral_le_of_ae_le_const (integrable_finsetSum _ fun j _ =>
      integrable_condExp.indicator (ℱ.le j _ (hsm j))) ?_
    filter_upwards [hE0] with ω hω
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (sum_ite_succ_le hω hM K)
    simp only [indicator_apply, hs, mem_ofPred_eq, compensator]
  have hset : {ω | ε ≤ |∑ j ∈ Finset.range K, Z j ω - compensator Z ℱ μ K ω|} =
      {ω | ε ^ 2 ≤ (∑ j ∈ Finset.range K, Z j ω - compensator Z ℱ μ K ω) ^ 2} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [← sq_abs (_ - _)]
    exact (pow_le_pow_iff_left₀ hε.le (abs_nonneg _) two_ne_zero).symm
  rw [hset]
  refine measureReal_ge_le_of_agree (μ := μ) (S' := fun ω => N K ω ^ 2)
    (hsq (hNms K) (hNb K)) (ae_of_all _ fun ω => sq_nonneg _) hEN ?_ (by positivity)
  filter_upwards [hE0] with ω hω hb
  congr 1
  simp only [hN, hD, compensator, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => (indicator_of_mem ?_ (fun ω => Z j ω - (μ[Z j | ℱ j]) ω)).symm
  exact (sum_range_mono_of_nonneg hω (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).trans
    (not_lt.1 hb)

end Row

/-! ### Arrays -/

section Array

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}

/-- Real random variables that are bounded above in probability, uniformly along `l`. -/
def BoundedAboveInMeasure (μ : Measure Ω) (V : ι → Ω → ℝ) (l : Filter ι) : Prop :=
  ∀ η > 0, ∃ M, 0 ≤ M ∧ ∀ᶠ n in l, μ.real {ω | M < V n ω} ≤ η

theorem tendstoInMeasure_zero_iff_of_nonneg [IsFiniteMeasure μ] {V : ι → Ω → ℝ}
    (hV : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω) :
    TendstoInMeasure μ V l 0 ↔
      ∀ ε > 0, ∀ η > 0, ∀ᶠ n in l, μ.real {ω | ε ≤ V n ω} ≤ η := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  have e : ∀ ε n, μ.real {ω | ε ≤ ‖V n ω - (0 : Ω → ℝ) ω‖} = μ.real {ω | ε ≤ V n ω} :=
    fun ε n => measureReal_congr (by
      filter_upwards [hV n] with ω hω
      simp [abs_of_nonneg hω])
  simp_rw [e]
  refine ⟨fun h ε hε η hη => (h ε hε).eventually_le_const hη, fun h ε hε => ?_⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [h ε hε (η / 2) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith

theorem BoundedAboveInMeasure.of_le [IsFiniteMeasure μ] {V V' : ι → Ω → ℝ}
    (h : BoundedAboveInMeasure μ V' l) (hV : ∀ᶠ n in l, ∀ᵐ ω ∂μ, V n ω ≤ V' n ω) :
    BoundedAboveInMeasure μ V l := fun η hη => by
  obtain ⟨M, hM, h1⟩ := h η hη
  refine ⟨M, hM, ?_⟩
  filter_upwards [h1, hV] with n h2 h3
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans h2
  filter_upwards [h3] with ω h4 (h5 : M < V n ω)
  exact h5.trans_le h4

/-- A family that converges in measure to an a.e. measurable real function is bounded in measure. -/
theorem _root_.MeasureTheory.TendstoInMeasure.boundedAbove [IsFiniteMeasure μ] {V : ι → Ω → ℝ}
    {V' : Ω → ℝ} (h : TendstoInMeasure μ V l V') (hV' : AEMeasurable V' μ) :
    BoundedAboveInMeasure μ V l := by
  intro η hη
  have htail : Tendsto (fun k : ℕ => μ.real {ω | (k : ℝ) < V' ω}) atTop (𝓝 0) := by
    have hanti : Antitone fun k : ℕ => {ω | (k : ℝ) < V' ω} := fun a b hab ω
        (hω : (b : ℝ) < V' ω) => show (a : ℝ) < V' ω from
      lt_of_le_of_lt (Nat.cast_le.2 hab) hω
    have hem : ⋂ k : ℕ, {ω | (k : ℝ) < V' ω} = ∅ := by
      ext ω
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge (V' ω)
    have := tendsto_measure_iInter_atTop (μ := μ)
      (fun k : ℕ => nullMeasurableSet_lt aemeasurable_const hV') hanti ⟨0, measure_ne_top _ _⟩
    rw [hem, measure_empty] at this
    exact (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).2 this
  obtain ⟨k, hk⟩ := (htail.eventually_le_const (show 0 < η / 2 by positivity)).exists
  rw [tendstoInMeasure_iff_measureReal_norm] at h
  refine ⟨k + 1, by positivity, ?_⟩
  filter_upwards [(h 1 one_pos).eventually_le_const (show 0 < η / 2 by positivity)] with n hn
  calc μ.real {ω | (k : ℝ) + 1 < V n ω}
      ≤ μ.real ({ω | 1 ≤ ‖V n ω - V' ω‖} ∪ {ω | (k : ℝ) < V' ω}) := by
        refine measureReal_mono fun ω (hω : (k : ℝ) + 1 < V n ω) => ?_
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_le, not_lt, Real.norm_eq_abs] at hcon
        linarith [(abs_lt.1 hcon.1).2, hcon.2]
    _ ≤ η / 2 + η / 2 := (measureReal_union_le _ _).trans (add_le_add hn hk)
    _ = η := by ring

/-- A product of nonnegative variables, one vanishing in measure and the other bounded in measure,
vanishes in measure. -/
theorem tendstoInMeasure_mul_of_boundedAbove [IsFiniteMeasure μ] {U V : ι → Ω → ℝ}
    (hU0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ U n ω) (hV0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω)
    (hU : TendstoInMeasure μ U l 0) (hV : BoundedAboveInMeasure μ V l) :
    TendstoInMeasure μ (fun n ω => U n ω * V n ω) l 0 := by
  rw [tendstoInMeasure_zero_iff_of_nonneg hU0] at hU
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => by
    filter_upwards [hU0 n, hV0 n] with ω h1 h2 using mul_nonneg h1 h2]
  intro ε hε η hη
  obtain ⟨M, hM, h1⟩ := hV (η / 2) (by positivity)
  filter_upwards [h1, hU (ε / (M + 1)) (by positivity) (η / 2) (by positivity)] with n h2 h3
  calc μ.real {ω | ε ≤ U n ω * V n ω}
      ≤ μ.real ({ω | ε / (M + 1) ≤ U n ω} ∪ {ω | M < V n ω}) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hU0 n, hV0 n] with ω h4 h5 (h6 : ε ≤ U n ω * V n ω)
        by_contra hcon
        obtain ⟨h7, h8⟩ := not_or.1 hcon
        have h7' : U n ω < ε / (M + 1) := not_le.1 h7
        have h8' : V n ω ≤ M := not_lt.1 h8
        rw [lt_div_iff₀ (by positivity)] at h7'
        nlinarith
    _ ≤ η / 2 + η / 2 := (measureReal_union_le _ _).trans (add_le_add h3 h2)
    _ = η := by ring

variable [IsProbabilityMeasure μ] {ℱ : ι → Filtration ℕ mΩ} {Z : ι → ℕ → Ω → ℝ} {K : ι → ℕ}

/-- If the compensators of nonnegative adapted sums vanish in probability, so do the sums. -/
theorem tendstoInMeasure_sum_of_compensator (hZ : ∀ n j, Integrable (Z n j) μ)
    (h0 : ∀ n j ω, 0 ≤ Z n j ω)
    (h : TendstoInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l 0) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω) l 0 := by
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_compensator_nonneg (h0 n) _] at h
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_of_all _ fun ω =>
    Finset.sum_nonneg fun j _ => h0 n j ω]
  intro ε hε η hη
  filter_upwards [h (ε * η / 2) (by positivity) (η / 2) (by positivity)] with n hn
  refine (measureReal_sum_ge_le (ℱ := ℱ n) (hZ n) (h0 n) (K n) hε
    (show 0 ≤ ε * η / 2 by positivity)).trans ?_
  have h1 : μ.real {ω | ε * η / 2 < compensator (Z n) (ℱ n) μ (K n) ω} ≤ η / 2 :=
    (measureReal_mono (ofPred_subset_ofPred.2 fun ω hω => hω.le)).trans hn
  have h2 : ε * η / 2 / ε = η / 2 := by field_simp
  linarith

/-- If nonnegative adapted sums vanish in probability, so do their compensators, provided that the
summands of row `n` are at most `W n` with `E W n → 0`. -/
theorem tendstoInMeasure_compensator_of_sum
    (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j)) (hZ : ∀ n j, Integrable (Z n j) μ)
    (h0 : ∀ n j ω, 0 ≤ Z n j ω) {W : ι → Ω → ℝ} (hW : ∀ n, Integrable (W n) μ)
    (hW0 : ∀ n ω, 0 ≤ W n ω) (hZW : ∀ n, ∀ j < K n, ∀ ω, Z n j ω ≤ W n ω)
    (hWl : Tendsto (fun n => ∫ ω, W n ω ∂μ) l (𝓝 0))
    (h : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω) l 0) :
    TendstoInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l 0 := by
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_compensator_nonneg (h0 n) _]
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_of_all _ fun ω =>
    Finset.sum_nonneg fun j _ => h0 n j ω] at h
  intro ε hε η hη
  filter_upwards [h (ε * η / 4) (by positivity) (η / 2) (by positivity),
    hWl.eventually_le_const (show 0 < ε * η / 4 by positivity)] with n hn hWn
  refine (measureReal_compensator_ge_le (hZm n) (hZ n) (h0 n) (K n) (hW n) (hW0 n) (hZW n) hε
    (show 0 ≤ ε * η / 4 by positivity)).trans ?_
  have h1 : μ.real {ω | ε * η / 4 < ∑ j ∈ Finset.range (K n), Z n j ω} ≤ η / 2 :=
    (measureReal_mono (ofPred_subset_ofPred.2 fun ω hω => hω.le)).trans hn
  have h2 : (ε * η / 4 + ∫ ω, W n ω ∂μ) / ε ≤ η / 2 := by
    rw [div_le_iff₀ hε]
    linarith
  linarith

/-- The bounded case of `tendstoInMeasure_compensator_of_sum`: uniformly bounded summands. -/
theorem tendstoInMeasure_compensator_of_sum_of_le
    (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j)) (h0 : ∀ n j ω, 0 ≤ Z n j ω) {b : ℝ}
    (hb : ∀ n j ω, Z n j ω ≤ b)
    (h : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω) l 0) :
    TendstoInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l 0 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · rw [Filter.filter_eq_bot_of_isEmpty l]
    exact fun _ _ => tendsto_bot
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  have hb0 : 0 ≤ b := (h0 n₀ 0 hΩ.some).trans (hb n₀ 0 _)
  have hZms : ∀ n j, StronglyMeasurable (Z n j) := fun n j => (hZm n j).mono ((ℱ n).le _)
  have hZb : ∀ n j ω, ‖Z n j ω‖ ≤ b := fun n j ω => by
    rw [Real.norm_of_nonneg (h0 n j ω)]; exact hb n j ω
  set W : ι → Ω → ℝ := fun n ω => min b (∑ j ∈ Finset.range (K n), Z n j ω) with hW
  have hS0 : ∀ n ω, 0 ≤ ∑ j ∈ Finset.range (K n), Z n j ω := fun n ω =>
    Finset.sum_nonneg fun j _ => h0 n j ω
  have hW0 : ∀ n ω, 0 ≤ W n ω := fun n ω => le_min hb0 (hS0 n ω)
  have hWm : ∀ n, StronglyMeasurable (W n) := fun n =>
    (measurable_const.min (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      hZms n j).measurable).stronglyMeasurable
  have hWb : ∀ n ω, ‖W n ω‖ ≤ b := fun n ω => by
    rw [Real.norm_of_nonneg (hW0 n ω)]; exact min_le_left _ _
  have hWl : TendstoInMeasure μ W l 0 := tendstoInMeasure_zero_of_le h
    (Eventually.of_forall fun n => ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hW0 n ω)]; exact min_le_right _ _)
  refine tendstoInMeasure_compensator_of_sum hZm
    (fun n j => Integrable.of_bound (hZms n j).aestronglyMeasurable b (ae_of_all _ (hZb n j)))
    h0 (fun n => Integrable.of_bound (hWm n).aestronglyMeasurable b (ae_of_all _ (hWb n))) hW0
    (fun n j hj ω => le_min (hb n j ω)
      (Finset.single_le_sum (f := fun j => Z n j ω) (fun j _ => h0 n j ω)
        (Finset.mem_range.2 hj))) ?_ h
  have := tendsto_integral_norm_of_tendstoInMeasure (μ := μ)
    (Eventually.of_forall fun n => (hWm n).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ (hWb n)) hWl
  simpa only [Real.norm_of_nonneg (hW0 _ _)] using this

/-- **Sums and compensators are asymptotically equivalent** under a conditional Lindeberg condition.
Let `Z n j ≥ 0` be adapted and integrable. If `∑ E[Z 1{Z > δ} | ℱ] → 0` in probability for every
`δ > 0`, and the compensators are bounded in probability, then `∑ Z - ∑ E[Z | ℱ] → 0` in
probability. `tendsto_measure_exists_sum_sub_compensator` is the version uniform over the row. -/
theorem tendstoInMeasure_sum_sub_compensator
    (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j)) (hZ : ∀ n j, Integrable (Z n j) μ)
    (h0 : ∀ n j ω, 0 ≤ Z n j ω)
    (hL : ∀ δ > 0, TendstoInMeasure μ (fun n => compensator
      (fun j => {ω | δ < Z n j ω}.indicator (Z n j)) (ℱ n) μ (K n)) l 0)
    (hB : BoundedAboveInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l) :
    TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω -
      compensator (Z n) (ℱ n) μ (K n) ω) l 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨M, hM, hBM⟩ := hB (η / 8) (by positivity)
  set δ : ℝ := η * ε ^ 2 / (32 * (M + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  -- small and large parts
  set A : ι → ℕ → Set Ω := fun n j => {ω | δ < Z n j ω} with hA
  have hAm : ∀ n j, MeasurableSet[ℱ n (j + 1)] (A n j) := fun n j =>
    (hZm n j).measurable measurableSet_Ioi
  set Z₁ : ι → ℕ → Ω → ℝ := fun n j => (A n j)ᶜ.indicator (Z n j) with hZ₁
  set Z₂ : ι → ℕ → Ω → ℝ := fun n j => (A n j).indicator (Z n j) with hZ₂
  have hZ₁m : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z₁ n j) := fun n j =>
    (hZm n j).indicator (hAm n j).compl
  have hZ₂i : ∀ n j, Integrable (Z₂ n j) μ := fun n j =>
    (hZ n j).indicator ((ℱ n).le _ _ (hAm n j))
  have hZ₁i : ∀ n j, Integrable (Z₁ n j) μ := fun n j =>
    (hZ n j).indicator ((ℱ n).le _ _ (hAm n j)).compl
  have h10 : ∀ n j ω, 0 ≤ Z₁ n j ω := fun n j ω => indicator_nonneg (fun ω _ => h0 n j ω) ω
  have h20 : ∀ n j ω, 0 ≤ Z₂ n j ω := fun n j ω => indicator_nonneg (fun ω _ => h0 n j ω) ω
  have h1δ : ∀ n j ω, Z₁ n j ω ≤ δ := fun n j ω => by
    simp only [hZ₁, indicator_apply]
    split_ifs with h
    · exact not_lt.1 h
    · exact hδ0.le
  have hsplit : ∀ n j, Z n j = Z₁ n j + Z₂ n j := fun n j => by
    rw [hZ₁, hZ₂]; exact (indicator_compl_add_self _ _).symm
  have hC : ∀ n, ∀ᵐ ω ∂μ, compensator (Z n) (ℱ n) μ (K n) ω =
      compensator (Z₁ n) (ℱ n) μ (K n) ω + compensator (Z₂ n) (ℱ n) μ (K n) ω := fun n => by
    filter_upwards [ae_all_iff.2 fun j => condExp_add (hZ₁i n j) (hZ₂i n j) (ℱ n j)] with ω hω
    simp only [compensator, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsplit n j]
    exact hω j
  have h2 := hL δ hδ0
  have h3 := tendstoInMeasure_sum_of_compensator hZ₂i h20 h2
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_compensator_nonneg (h20 n) _] at h2
  rw [tendstoInMeasure_zero_iff_of_nonneg fun n => ae_of_all _ fun ω =>
    Finset.sum_nonneg fun j _ => h20 n j ω] at h3
  filter_upwards [hBM, h2 (ε / 4) (by positivity) (η / 8) (by positivity),
    h3 (ε / 4) (by positivity) (η / 8) (by positivity)] with n hn1 hn2 hn3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have h4 := measureReal_abs_sum_sub_compensator_ge_le (μ := μ) (hZ₁m n) (h10 n) (h1δ n) (K n)
    (show 0 < ε / 2 by positivity) hM
  have h5 : μ.real {ω | M < compensator (Z₁ n) (ℱ n) μ (K n) ω} ≤ η / 8 := by
    refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans hn1
    filter_upwards [hC n, ae_compensator_nonneg (μ := μ) (ℱ := ℱ n) (h20 n) (K n)] with ω h6 h7
      (h8 : M < compensator (Z₁ n) (ℱ n) μ (K n) ω)
    linarith
  have h6 : δ * M / (ε / 2) ^ 2 ≤ η / 8 := by
    rw [div_le_iff₀ (by positivity), hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : 0 ≤ η * ε ^ 2 := by positivity
    nlinarith
  calc μ.real {ω | ε ≤ ‖∑ j ∈ Finset.range (K n), Z n j ω - compensator (Z n) (ℱ n) μ (K n) ω -
        (0 : Ω → ℝ) ω‖}
      ≤ μ.real ({ω | ε / 2 ≤ |∑ j ∈ Finset.range (K n), Z₁ n j ω -
          compensator (Z₁ n) (ℱ n) μ (K n) ω|} ∪ ({ω | ε / 4 ≤ compensator (Z₂ n) (ℱ n) μ (K n) ω} ∪
          {ω | ε / 4 ≤ ∑ j ∈ Finset.range (K n), Z₂ n j ω})) := by
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hC n, ae_compensator_nonneg (μ := μ) (ℱ := ℱ n) (h20 n) (K n)] with ω h7 h8
          (h9 : ε ≤ ‖∑ j ∈ Finset.range (K n), Z n j ω - compensator (Z n) (ℱ n) μ (K n) ω -
            (0 : Ω → ℝ) ω‖)
        by_contra hcon
        obtain ⟨h10', h11⟩ := not_or.1 hcon
        obtain ⟨h12, h13⟩ := not_or.1 h11
        have h10'' := abs_lt.1 (not_le.1 (show ¬ (ε / 2 ≤ |∑ j ∈ Finset.range (K n), Z₁ n j ω -
          compensator (Z₁ n) (ℱ n) μ (K n) ω|) from h10'))
        have h12' : compensator (Z₂ n) (ℱ n) μ (K n) ω < ε / 4 := not_le.1 h12
        have h13' : ∑ j ∈ Finset.range (K n), Z₂ n j ω < ε / 4 := not_le.1 h13
        have h14 : 0 ≤ ∑ j ∈ Finset.range (K n), Z₂ n j ω := Finset.sum_nonneg fun j _ => h20 n j ω
        have h15 : ∑ j ∈ Finset.range (K n), Z n j ω =
            ∑ j ∈ Finset.range (K n), Z₁ n j ω + ∑ j ∈ Finset.range (K n), Z₂ n j ω := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [hsplit n j]; rfl
        rw [Pi.zero_apply, sub_zero, h15, h7, Real.norm_eq_abs] at h9
        refine absurd h9 (not_le.2 (abs_lt.2 ⟨?_, ?_⟩)) <;> linarith [h10''.1, h10''.2]
    _ ≤ (η / 8 + η / 8) + (η / 8 + η / 8) := by
        refine (measureReal_union_le _ _).trans (add_le_add (by linarith)
          ((measureReal_union_le _ _).trans (add_le_add hn2 hn3)))
    _ < η := by linarith

/-- Stopping a partial sum when it first reaches `ε` keeps it at `ε` or above. -/
private theorem le_abs_sum_stopped (z : ℕ → ℝ) (ε : ℝ) (K : ℕ) (h : ∃ i ≤ K, ε ≤ |∑ j ∈ Finset.range i, z j|) :
    ε ≤ |∑ j ∈ Finset.range K, if ∀ i ≤ j, |∑ m ∈ Finset.range i, z m| < ε then z j else 0| := by
  classical
  have hT := Nat.find_spec h
  set T := Nat.find h
  have hmin : ∀ i < T, |∑ j ∈ Finset.range i, z j| < ε := fun i hi =>
    not_le.1 fun hc => Nat.find_min h hi ⟨hi.le.trans hT.1, hc⟩
  have e : ∑ j ∈ Finset.range K, (if ∀ i ≤ j, |∑ m ∈ Finset.range i, z m| < ε then z j else 0) =
      ∑ j ∈ Finset.range T, z j := by
    rw [← Finset.sum_subset (Finset.range_mono hT.1)]
    · exact Finset.sum_congr rfl fun j hj => ite_eq_left fun i hi => hmin i (hi.trans_lt (Finset.mem_range.1 hj))
    · intro j _ hj
      exact ite_eq_right fun hc => absurd hT.2 (not_le.2 (hc T (not_lt.1 fun h => hj (Finset.mem_range.2 h))))
  rw [e]; exact hT.2

/-- **Sums and compensators are asymptotically equivalent, uniformly over the row**: under the
assumptions of `tendstoInMeasure_sum_sub_compensator`,
`max_{i ≤ K n} |∑_{j<i} Z n j - ∑_{j<i} E[Z n j | ℱ n j]| → 0` in probability. With `Z = X²` for
martingale differences `X`, this is the first part of Theorem 2.23 of Hall and Heyde (1980), their
(2.26): the sum of squares and the conditional variance are uniformly equivalent. The parts on
convergence in `L^p` are not included. The proof stops at the first large difference. -/
theorem tendsto_measure_exists_sum_sub_compensator
    (hZm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z n j)) (hZ : ∀ n j, Integrable (Z n j) μ)
    (h0 : ∀ n j ω, 0 ≤ Z n j ω)
    (hL : ∀ δ > 0, TendstoInMeasure μ (fun n => compensator
      (fun j => {ω | δ < Z n j ω}.indicator (Z n j)) (ℱ n) μ (K n)) l 0)
    (hB : BoundedAboveInMeasure μ (fun n => compensator (Z n) (ℱ n) μ (K n)) l) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ {ω | ∃ i ≤ K n, ε ≤ |∑ j ∈ Finset.range i, Z n j ω -
      compensator (Z n) (ℱ n) μ i ω|}) l (𝓝 0) := by
  classical
  let A : ι → ℕ → Set Ω := fun n j => {ω | ∀ i ≤ j, |∑ m ∈ Finset.range i, Z n m ω - compensator (Z n) (ℱ n) μ i ω| < ε}
  have hA : ∀ n j, MeasurableSet[ℱ n j] (A n j) := fun n j => by
    have : A n j = ⋂ i ∈ Iic j, {ω | |∑ m ∈ Finset.range i, Z n m ω - compensator (Z n) (ℱ n) μ i ω| < ε} := by
      ext; simp [A]
    rw [this]
    refine MeasurableSet.biInter (to_countable _) fun i hi => ?_
    have h1 := ((stronglyMeasurable_partialSum (hZm n) i).mono ((ℱ n).mono hi)).sub
      (stronglyMeasurable_compensator (Z := Z n) (ℱ := ℱ n) (μ := μ) (show i ≤ j + 1 from Nat.le_succ_of_le hi))
    have h2 : Measurable[ℱ n j] fun ω => |∑ m ∈ Finset.range i, Z n m ω - compensator (Z n) (ℱ n) μ i ω| :=
      (continuous_abs.comp_stronglyMeasurable h1).measurable
    exact h2 measurableSet_Iio
  have hAm := fun n j => (ℱ n).le j _ (hA n j)
  let Z' : ι → ℕ → Ω → ℝ := fun n j => (A n j).indicator (Z n j)
  have hZ'le : ∀ n j ω, Z' n j ω ≤ Z n j ω := fun n j ω => indicator_le_self' (fun _ _ => h0 n j _) ω
  have h0' : ∀ n j ω, 0 ≤ Z' n j ω := fun n j ω => indicator_nonneg (fun _ _ => h0 n j _) ω
  have hZ' : ∀ n j, Integrable (Z' n j) μ := fun n j => (hZ n j).indicator (hAm n j)
  have hZm' : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Z' n j) := fun n j =>
    (hZm n j).indicator ((ℱ n).mono j.le_succ _ (hA n j))
  have hmeas : ∀ n j (δ : ℝ), MeasurableSet {ω | δ < Z n j ω} := fun n j δ =>
    measurableSet_lt measurable_const ((hZm n j).mono ((ℱ n).le _)).measurable
  have hmeas' : ∀ n j (δ : ℝ), MeasurableSet {ω | δ < Z' n j ω} := fun n j δ =>
    measurableSet_lt measurable_const ((hZm' n j).mono ((ℱ n).le _)).measurable
  have key := tendstoInMeasure_sum_sub_compensator (K := K) hZm' hZ' h0' (l := l) (fun δ hδ => ?_)
    (hB.of_le (Eventually.of_forall fun n => ae_compensator_mono (hZ' n) (hZ n) (hZ'le n) _))
  · rw [tendstoInMeasure_iff_norm] at key
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (key ε hε) (fun _ => zero_le) fun n => ?_
    refine measure_mono_ae ?_
    have h1 : ∀ᵐ ω ∂μ, ∀ j, (μ[Z' n j | ℱ n j]) ω = (A n j).indicator (μ[Z n j | ℱ n j]) ω :=
      ae_all_iff.2 fun j => condExp_indicator (hZ n j) (hA n j)
    filter_upwards [h1] with ω h2 (h3 : ∃ i ≤ K n, _)
    change ε ≤ ‖∑ j ∈ Finset.range (K n), Z' n j ω - compensator (Z' n) (ℱ n) μ (K n) ω - (0 : Ω → ℝ) ω‖
    have h4 := le_abs_sum_stopped (fun j => Z n j ω - (μ[Z n j | ℱ n j]) ω) ε (K n)
      (by simpa only [Finset.sum_sub_distrib, compensator] using h3)
    refine h4.trans (le_of_eq ?_)
    simp only [compensator, Pi.zero_apply, sub_zero, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2]
    by_cases h : ω ∈ A n j
    · have h' : ∀ i ≤ j, |∑ m ∈ Finset.range i, Z n m ω - ∑ m ∈ Finset.range i, (μ[Z n m | ℱ n m]) ω| < ε := h
      simp only [← Finset.sum_sub_distrib] at h'
      simp only [Z', indicator_of_mem h]; rw [ite_eq_left h']
    · have h' : ¬ ∀ i ≤ j, |∑ m ∈ Finset.range i, Z n m ω - ∑ m ∈ Finset.range i, (μ[Z n m | ℱ n m]) ω| < ε := h
      simp only [← Finset.sum_sub_distrib] at h'
      simp only [Z', indicator_of_notMem h]; rw [ite_eq_right h', sub_zero]
  · refine tendstoInMeasure_zero_of_le (hL δ hδ) (Eventually.of_forall fun n => ?_)
    have h1 := ae_compensator_mono (μ := μ) (ℱ := ℱ n) (Z := fun j => {ω | δ < Z' n j ω}.indicator (Z' n j))
      (Z' := fun j => {ω | δ < Z n j ω}.indicator (Z n j)) (fun j => (hZ' n j).indicator (hmeas' n j δ))
      (fun j => (hZ n j).indicator (hmeas n j δ)) (fun j ω => by
        by_cases h : δ < Z' n j ω
        · have h5 : δ < Z n j ω := h.trans_le (hZ'le n j ω)
          simpa [indicator, h, h5] using hZ'le n j ω
        · simp only [indicator, mem_ofPred_eq, h, ite_false]; split
          · exact h0 n j ω
          · exact le_rfl) (K n)
    filter_upwards [h1, ae_compensator_nonneg (μ := μ) (ℱ := ℱ n) (Z := fun j => {ω | δ < Z' n j ω}.indicator (Z' n j))
      (fun j ω => indicator_nonneg (fun _ _ => h0' n j _) ω) (K n)] with ω h2 h3
    rwa [Real.norm_of_nonneg h3]

end Array

end MartingaleLimit
