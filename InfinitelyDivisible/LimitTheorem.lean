/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.NullArray

/-!
# The general limit theorem for sums of independent variables

* `tendstoInDistribution_sum_iff`: for a null array of independent random vectors, the centered row sums
  converge in distribution to the law with triplet `(b, C, ν)` if and only if the truncated means, the
  truncated variances, and the sums of the laws converge (`ArrayLimitConditions`). The rows may live on
  different probability spaces.
* `exists_hasLevyTriplet_of_tendstoInDistribution`: every limit has a triplet.
* `isInfinitelyDivisible_iff`: a law is infinitely divisible if and only if it has a triplet
  (**Lévy–Khintchine representation**), and `IsInfinitelyDivisible.of_tendsto`: the class is closed
  under weak limits.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {ι J : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Random variables -/

section RandomVariables

variable {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, J → Ω n → E} {s : ι → Finset J} {a : ι → E}
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → E}

theorem aemeasurable_rowSum {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : J → Ω → E}
    {s : Finset J} (hX : ∀ j ∈ s, AEMeasurable (X j) P) (a : E) :
    AEMeasurable (fun ω => ∑ j ∈ s, X j ω - a) P :=
  (Finset.aemeasurable_fun_sum s hX).sub_const a

/-- The characteristic function of a centered sum of independent random vectors. -/
theorem charFun_map_sum_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : J → Ω → E} {s : Finset J} (hX : ∀ j ∈ s, AEMeasurable (X j) P)
    (hind : iIndepFun (s.restrict X) P) (a t : E) :
    charFun (P.map fun ω => ∑ j ∈ s, X j ω - a) t =
      (∏ j ∈ s, charFun (P.map (X j)) t) * exp (-(⟪a, t⟫ * I)) := by
  have hm : AEMeasurable (fun ω => ∑ j ∈ s, X j ω) P := Finset.aemeasurable_fun_sum s hX
  have h1 : P.map (fun ω => ∑ j ∈ s, X j ω - a) =
      (P.map fun ω => ∑ j ∈ s, X j ω).map (· + -a) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_add_const' _).aemeasurable hm]
    congr 1; funext ω; simp [sub_eq_add_neg]
  rw [h1, charFun_shift, hind.charFun_map_fun_finsetSum_eq_prod hX, Finset.prod_apply]

theorem tendstoInDistribution_iff_charFun [l.IsCountablyGenerated] {Y : ∀ n, Ω n → E}
    (hY : ∀ n, AEMeasurable (Y n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution Y l Z P P' ↔
      ∀ t, Tendsto (fun n => charFun ((P n).map (Y n)) t) l (𝓝 (charFun (P'.map Z) t)) := by
  constructor
  · intro h t
    refine tendsto_of_seq_tendsto fun u hu => ?_
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (h.tendsto.comp hu) t
  · refine fun h => ⟨hY, hZ, tendsto_of_seq_tendsto fun u hu => ?_⟩
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => (h t).comp hu

/-- Limit theorems for row sums of independent random vectors, stated with the characteristic
functions of the summands, translate to convergence in distribution. -/
theorem tendstoInDistribution_sum_iff_prod [l.IsCountablyGenerated]
    (hX : ∀ n, ∀ j ∈ s n, AEMeasurable (X n j) (P n)) (hind : ∀ n, iIndepFun ((s n).restrict (X n)) (P n))
    (hZ : AEMeasurable Z P') :
    TendstoInDistribution (fun n ω => ∑ j ∈ s n, X n j ω - a n) l Z P P' ↔
      ∀ t, Tendsto (fun n => (∏ j ∈ s n, charFun ((P n).map (X n j)) t) * exp (-(⟪a n, t⟫ * I))) l
        (𝓝 (charFun (P'.map Z) t)) := by
  rw [tendstoInDistribution_iff_charFun (fun n => aemeasurable_rowSum (hX n) (a n)) hZ]
  simp only [charFun_map_sum_sub (hX _) (hind _)]

/-- **The general limit theorem for null arrays of independent random vectors.** -/
theorem tendstoInDistribution_sum_iff [l.IsCountablyGenerated]
    (hX : ∀ n, ∀ j ∈ s n, AEMeasurable (X n j) (P n)) (hind : ∀ n, iIndepFun ((s n).restrict (X n)) (P n))
    (hnull : ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, (P n).real {ω | ε ≤ ‖X n j ω‖} ≤ ε)
    (hZm : AEMeasurable Z P') {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E}
    (hZ : HasLevyTriplet (P'.map Z) b C ν) :
    TendstoInDistribution (fun n ω => ∑ j ∈ s n, X n j ω - a n) l Z P P' ↔
      ArrayLimitConditions (fun n j => (P n).map (X n j)) s a l b C ν := by
  have hnull' : IsNullArray (fun n j => (P n).map (X n j)) s l := by
    intro ε hε
    filter_upwards [hnull ε hε] with n hn j hj
    rw [map_measureReal_apply_of_aemeasurable (hX n j hj)
      (isClosed_le continuous_const continuous_norm).measurableSet]
    exact hn j hj
  rw [tendstoInDistribution_iff_charFun (fun n => aemeasurable_rowSum (hX n) _) hZm,
    ← tendsto_prod_charFun_iff hnull' hZ]
  simp_rw [fun n t => charFun_map_sum_sub (hX n) (hind n) (a n) t]

/-- **Every limit of sums over a null array has a Lévy triplet.** -/
theorem exists_hasLevyTriplet_of_tendstoInDistribution [l.NeBot] [l.IsCountablyGenerated]
    (hX : ∀ n, ∀ j ∈ s n, AEMeasurable (X n j) (P n)) (hind : ∀ n, iIndepFun ((s n).restrict (X n)) (P n))
    (hnull : ∀ ε > 0, ∀ᶠ n in l, ∀ j ∈ s n, (P n).real {ω | ε ≤ ‖X n j ω‖} ≤ ε)
    (h : TendstoInDistribution (fun n ω => ∑ j ∈ s n, X n j ω - a n) l Z P P') :
    ∃ b C ν, HasLevyTriplet (P'.map Z) b C ν := by
  have hnull' : IsNullArray (fun n j => (P n).map (X n j)) s l := by
    intro ε hε
    filter_upwards [hnull ε hε] with n hn j hj
    rw [map_measureReal_apply_of_aemeasurable (hX n j hj)
      (isClosed_le continuous_const continuous_norm).measurableSet]
    exact hn j hj
  rw [tendstoInDistribution_iff_charFun h.forall_aemeasurable h.aemeasurable_limit] at h
  simp_rw [fun n t => charFun_map_sum_sub (hX n) (hind n) (a n) t] at h
  exact exists_hasLevyTriplet_of_tendsto_prod hnull'.isSymmetrizedNullArray (Q := ⟨P'.map Z, inferInstance⟩) h

end RandomVariables

/-! ### Infinitely divisible laws -/

/-- A probability measure is infinitely divisible if it has convolution roots of every order. -/
structure IsInfinitelyDivisible (μ : Measure E) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure μ
  exists_root : ∀ n : ℕ, n ≠ 0 → ∃ ρ : Measure E, IsProbabilityMeasure ρ ∧ convPow ρ n = μ

omit [FiniteDimensional ℝ E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem LevyIntegrable.smul {ν : Measure E} (h : LevyIntegrable ν) (c : ℝ≥0) :
    LevyIntegrable (c • ν) := Integrable.smul_measure_nnreal h

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- Scaling the triplet scales the exponent. -/
theorem levyExponent_smul (b : E) (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) (c : ℝ≥0) (t : E) :
    levyExponent ((c : ℝ) • b) ((c : ℝ) • C) (c • ν) t = c * levyExponent b C ν t := by
  have h1 : ((c : ℝ) • C) t t = c * C t t := rfl
  rw [levyExponent, levyExponent, integral_smul_nnreal_measure, h1, real_inner_smul_left,
    NNReal.smul_def, Complex.real_smul]
  push_cast; ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem IsLevyPair.smul {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E} (h : IsLevyPair C ν) (c : ℝ≥0) :
    IsLevyPair ((c : ℝ) • C) (c • ν) where
  nonneg t := mul_nonneg c.2 (h.nonneg t)
  symm s t := congrArg (fun x => (c : ℝ) * x) (h.symm s t)
  levyIntegrable := h.levyIntegrable.smul c
  singleton_zero := by simp [h.singleton_zero]

/-- The triplet of a convolution power. -/
theorem HasLevyTriplet.convPow {μ : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E}
    (h : HasLevyTriplet μ b C ν) (n : ℕ) :
    HasLevyTriplet (convPow μ n) ((n : ℝ) • b) ((n : ℝ) • C) ((n : ℝ≥0) • ν) := by
  have := h.isProbabilityMeasure
  refine ⟨by simpa using h.toIsLevyPair.smul (n : ℝ≥0), inferInstance, fun t => ?_⟩
  have h1 := levyExponent_smul b C ν (n : ℝ≥0) t
  simp only [NNReal.coe_natCast] at h1
  rw [h1, charFun_convPow, h.charFun_eq, ← Complex.exp_natCast_mul]
  simp

theorem HasLevyTriplet.isInfinitelyDivisible {μ : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ}
    {ν : Measure E} (h : HasLevyTriplet μ b C ν) : IsInfinitelyDivisible μ := by
  refine ⟨h.isProbabilityMeasure, fun n hn => ?_⟩
  obtain ⟨ρ, hρ⟩ := (h.toIsLevyPair.smul (n : ℝ≥0)⁻¹).exists_hasLevyTriplet
    (((n : ℝ≥0)⁻¹ : ℝ≥0) • b)
  have := hρ.isProbabilityMeasure
  have := h.isProbabilityMeasure
  refine ⟨ρ, inferInstance, Measure.ext_of_charFun (funext fun t => ?_)⟩
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [charFun_convPow, hρ.charFun_eq, h.charFun_eq, ← Complex.exp_natCast_mul]
  have h1 := levyExponent_smul b C ν (n : ℝ≥0)⁻¹ t
  rw [NNReal.smul_def, h1]
  congr 1
  push_cast
  field_simp

/-- **Lévy–Khintchine representation**: a law on a finite-dimensional space is infinitely divisible if
and only if it has a Lévy triplet. -/
theorem isInfinitelyDivisible_iff {μ : Measure E} :
    IsInfinitelyDivisible μ ↔ ∃ b C ν, HasLevyTriplet μ b C ν := by
  refine ⟨fun h => ?_, fun ⟨b, C, ν, h⟩ => h.isInfinitelyDivisible⟩
  have hμ := h.isProbabilityMeasure
  choose ρ hρ hroot using fun n : ℕ => h.exists_root (n + 1) n.succ_ne_zero
  let Q : ProbabilityMeasure E := ⟨μ, hμ⟩
  have hprod : ∀ (n : ℕ) (t : E), charFun (Q : Measure E) t =
      (∏ _j ∈ Finset.range (n + 1), charFun (ρ n) t) * exp (-(⟪(0 : E), t⟫ * I)) := by
    intro n t
    change charFun μ t = _
    rw [← hroot n, charFun_convPow]; simp
  obtain ⟨W, hW0, hW⟩ := exists_bound_symmetrizedLaw (μ := fun n (_ : ℕ) => ρ n)
    (s := fun n => Finset.range (n + 1)) (a := fun _ => 0) (P := fun _ => Q) (Q := Q) hprod
    fun t => tendsto_const_nhds
  refine exists_hasLevyTriplet_of_tendsto_prod (l := atTop) (μ := fun n (_ : ℕ) => ρ n)
    (s := fun n => Finset.range (n + 1)) (a := fun _ => 0) (Q := Q) (fun ε hε => ?_) fun t => ?_
  · have hlim : Tendsto (fun n : ℕ => W / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    filter_upwards [hW, hlim.eventually (ge_mem_nhds hε)] with n h1 h2 j _
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    refine le_trans ?_ h2
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast h1
  · exact tendsto_const_nhds.congr fun n => hprod n t

/-- **Weak limits of infinitely divisible laws are infinitely divisible.** -/
theorem IsInfinitelyDivisible.of_tendsto [l.NeBot] [l.IsCountablyGenerated]
    {P : ι → ProbabilityMeasure E} {Q : ProbabilityMeasure E}
    (hP : ∀ n, IsInfinitelyDivisible (P n : Measure E)) (h : Tendsto P l (𝓝 Q)) :
    IsInfinitelyDivisible (Q : Measure E) := by
  choose b C ν hν using fun n => isInfinitelyDivisible_iff.1 (hP n)
  exact isInfinitelyDivisible_iff.2 (hasLevyTriplet_of_tendsto hν h)

end InfinitelyDivisible
