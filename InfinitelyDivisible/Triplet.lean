/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.Closure

/-!
# Laws with a Lévy triplet

* `IsLevyPair C ν`: `C` is a covariance (symmetric and nonnegative) and `ν` is a Lévy measure.
* `HasLevyTriplet μ b C ν`: the probability measure `μ` has the Lévy–Khintchine representation with
  drift `b`, Gaussian covariance `C`, and Lévy measure `ν`.
* `IsLevyPair.exists_hasLevyTriplet`: every triplet has a law.
* `HasLevyTriplet.unique`: a law has at most one triplet, and `HasLevyTriplet.measure_eq`: a triplet has
  at most one law.
* `HasLevyTriplet.tendsto_iff`: weak convergence is convergence of the triplets.
* `hasLevyTriplet_of_tendsto`: weak limits of laws with a triplet have a triplet.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A Gaussian covariance together with a Lévy measure. -/
structure IsLevyPair (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) : Prop where
  nonneg : ∀ t, 0 ≤ C t t
  symm : ∀ s t, C s t = C t s
  levyIntegrable : LevyIntegrable ν
  singleton_zero : ν {0} = 0

/-- The Lévy–Khintchine representation of a probability measure. -/
structure HasLevyTriplet (μ : Measure E) (b : E) (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) : Prop
    extends IsLevyPair C ν where
  isProbabilityMeasure : IsProbabilityMeasure μ
  charFun_eq : ∀ t, charFun μ t = exp (levyExponent b C ν t)

variable [FiniteDimensional ℝ E] {μ μ' : Measure E} {b b' : E} {C C' : E →L[ℝ] E →L[ℝ] ℝ}
  {ν ν' : Measure E}

theorem IsLevyPair.sigmaFinite (h : IsLevyPair C ν) : SigmaFinite ν :=
  h.levyIntegrable.sigmaFinite h.singleton_zero

/-- **Existence.** Every Lévy triplet has a law. -/
theorem IsLevyPair.exists_hasLevyTriplet (h : IsLevyPair C ν) (b : E) :
    ∃ μ : Measure E, HasLevyTriplet μ b C ν := by
  obtain ⟨P, hP⟩ := exists_charFun_eq_exp_levyExponent b h.nonneg h.levyIntegrable
  exact ⟨P, h, inferInstance, hP⟩

/-- **Uniqueness of the triplet.** -/
theorem HasLevyTriplet.unique (h : HasLevyTriplet μ b C ν) (h' : HasLevyTriplet μ b' C' ν') :
    b = b' ∧ C = C' ∧ ν = ν' := by
  obtain ⟨h1, h2, h3⟩ := levyTriplet_unique h.levyIntegrable h'.levyIntegrable h.singleton_zero
    h'.singleton_zero h.nonneg h'.nonneg fun t => by rw [← h.charFun_eq, ← h'.charFun_eq]
  refine ⟨h1, ?_, h3⟩
  ext s t
  have e1 := h2 (s + t)
  have e2 := h2 s
  have e3 := h2 t
  simp only [map_add, add_apply] at e1
  linarith [h.symm s t, h'.symm s t]

/-- **Uniqueness of the law.** -/
theorem HasLevyTriplet.measure_eq (h : HasLevyTriplet μ b C ν) (h' : HasLevyTriplet μ' b C ν) :
    μ = μ' := by
  have := h.isProbabilityMeasure
  have := h'.isProbabilityMeasure
  exact Measure.ext_of_charFun (funext fun t => by rw [h.charFun_eq, h'.charFun_eq])

variable {ι : Type*} {l : Filter ι}

/-- **Weak limits of laws with a triplet have a triplet.** -/
theorem hasLevyTriplet_of_tendsto [l.NeBot] [l.IsCountablyGenerated] {P : ι → ProbabilityMeasure E}
    {Q : ProbabilityMeasure E} {b : ι → E} {C : ι → E →L[ℝ] E →L[ℝ] ℝ} {ν : ι → Measure E}
    (hP : ∀ n, HasLevyTriplet (P n : Measure E) (b n) (C n) (ν n)) (h : Tendsto P l (𝓝 Q)) :
    ∃ b₀ C₀ ν₀, HasLevyTriplet (Q : Measure E) b₀ C₀ ν₀ := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have := fun n => (hP (u n)).sigmaFinite
  obtain ⟨b₀, C₀, ν₀, h1, h2, h3, h4, h5, -⟩ := exists_triplet_of_tendsto
    (fun n => (hP (u n)).levyIntegrable) (fun n => (hP (u n)).nonneg) (fun n => (hP (u n)).symm)
    (P := P ∘ u) (fun n => (hP (u n)).charFun_eq)
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (h.comp hu))
  exact ⟨b₀, C₀, ν₀, ⟨⟨h3, h4, h1, h2⟩, inferInstance, h5⟩⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem TendstoLevyTriplet.comp {κ : Type*} {l' : Filter κ} {u : κ → ι} {b : ι → E}
    {C : ι → E →L[ℝ] E →L[ℝ] ℝ} {ν : ι → Measure E} {b₀ : E} {C₀ : E →L[ℝ] E →L[ℝ] ℝ}
    {ν₀ : Measure E} (h : TendstoLevyTriplet b C ν l b₀ C₀ ν₀) (hu : Tendsto u l' l) :
    TendstoLevyTriplet (b ∘ u) (C ∘ u) (ν ∘ u) l' b₀ C₀ ν₀ :=
  ⟨h.drift.comp hu, fun t => (h.cov t).comp hu, fun f hf hc h0 => (h.away f hf hc h0).comp hu⟩

omit [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Convergence of triplets can be checked along sequences. -/
theorem TendstoLevyTriplet.of_seq [l.IsCountablyGenerated] {b : ι → E}
    {C : ι → E →L[ℝ] E →L[ℝ] ℝ} {ν : ι → Measure E} {b₀ : E} {C₀ : E →L[ℝ] E →L[ℝ] ℝ}
    {ν₀ : Measure E} (h : ∀ u : ℕ → ι, Tendsto u atTop l →
      TendstoLevyTriplet (b ∘ u) (C ∘ u) (ν ∘ u) atTop b₀ C₀ ν₀) : TendstoLevyTriplet b C ν l b₀ C₀ ν₀ :=
  ⟨tendsto_of_seq_tendsto fun u hu => (h u hu).drift,
    fun t => tendsto_of_seq_tendsto fun u hu => (h u hu).cov t,
    fun f hf hc h0 => tendsto_of_seq_tendsto fun u hu => (h u hu).away f hf hc h0⟩

/-- **Weak convergence of laws with a triplet is convergence of the triplets.** -/
theorem HasLevyTriplet.tendsto_iff [l.IsCountablyGenerated] {P : ι → ProbabilityMeasure E}
    {Q : ProbabilityMeasure E} {b : ι → E} {C : ι → E →L[ℝ] E →L[ℝ] ℝ} {ν : ι → Measure E}
    {b₀ : E} {C₀ : E →L[ℝ] E →L[ℝ] ℝ} {ν₀ : Measure E}
    (hP : ∀ n, HasLevyTriplet (P n : Measure E) (b n) (C n) (ν n))
    (hQ : HasLevyTriplet (Q : Measure E) b₀ C₀ ν₀) :
    Tendsto P l (𝓝 Q) ↔ TendstoLevyTriplet b C ν l b₀ C₀ ν₀ := by
  constructor
  · refine fun h => TendstoLevyTriplet.of_seq fun u hu => ?_
    have := fun n => (hP (u n)).sigmaFinite
    obtain ⟨b₁, C₁, ν₁, h1, h2, h3, h4, h5, h6⟩ := exists_triplet_of_tendsto
      (fun n => (hP (u n)).levyIntegrable) (fun n => (hP (u n)).nonneg)
      (fun n => (hP (u n)).symm) (P := P ∘ u) (fun n => (hP (u n)).charFun_eq)
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (h.comp hu))
    obtain ⟨rfl, rfl, rfl⟩ := hQ.unique ⟨⟨h3, h4, h1, h2⟩, inferInstance, h5⟩
    exact h6
  · refine fun h => tendsto_of_seq_tendsto fun u hu =>
      ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 fun t => ?_
    simp only [Function.comp_apply, (hP _).charFun_eq, hQ.charFun_eq]
    exact (Complex.continuous_exp.tendsto _).comp
      ((h.comp hu).tendsto_levyExponent (fun n => (hP (u n)).levyIntegrable) hQ.levyIntegrable
        (fun n => (hP (u n)).nonneg) t)

end InfinitelyDivisible
