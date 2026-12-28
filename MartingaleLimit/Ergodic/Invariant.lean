/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.MeasureTheory.MeasurableSpace.Invariants
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# Invariant sets and the invariant σ-algebra of a measure-preserving map

Source: J. Davidson, *Stochastic Limit Theory*, 2nd ed. (Oxford University Press, 2021),
Section 14.2, pp. 273–278: the invariant events (p. 273), Theorem 14.2 (p. 274), and the
identities used in the proof of Theorem 14.4 (equation (14.20), p. 278).

Davidson calls an event `E` invariant when `P(TE △ E) = 0` and writes `ℐ` for the σ-field of
such events. mathlib's `MeasurableSpace.invariants f` is the σ-algebra of measurable sets with
`f ⁻¹' s = s` (strict invariance). Here:

* `MartingaleLimit.aeInvariants f μ` is Davidson's `ℐ`: measurable sets with `f ⁻¹' s =ᵐ[μ] s`;
  that it is a σ-algebra is D 14.2 (proved for any self-map `f`, not only a bijective shift).
* every set of `aeInvariants f μ` is a.e. equal to a set of `invariants f`, and the two
  conditional expectations agree a.e. (`condExp_invariants_ae_eq_condExp_aeInvariants`), so the
  limit `E(X₁ | ℐ)` of D 14.4 may be taken with respect to either σ-algebra;
* Birkhoff sums of indicators of invariant sets, of invariant functions, and the invariance of
  set integrals over invariant sets (D (14.20)); the conditional expectation on the invariant
  σ-algebra is unchanged by composing with `f` or by Birkhoff averaging.

All statements are for a measure-preserving `f` on an arbitrary measure space; Davidson's
setting is the shift on a stationary sequence.
-/

open MeasureTheory MeasurableSpace Filter Set Function
open scoped ENNReal

namespace MartingaleLimit

variable {α : Type*}

section Algebraic

variable {f : α → α}

private lemma preimage_iterate_eq_self {s : Set α} (hs : f ⁻¹' s = s) (k : ℕ) :
    f^[k] ⁻¹' s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ, preimage_comp, ih, hs]

/-- The Birkhoff sum of `s.indicator g` along a map `f` with `f ⁻¹' s = s` is the indicator of the
Birkhoff sum of `g`. Restriction to an invariant event, as in the proof of Davidson (2021),
Lemma 14.5, p. 275 and equation (14.20), p. 278. -/
theorem birkhoffSum_indicator_of_preimage_eq {M : Type*} [AddCommMonoid M] {s : Set α}
    (hs : f ⁻¹' s = s) (g : α → M) (n : ℕ) :
    birkhoffSum f (s.indicator g) n = s.indicator (birkhoffSum f g n) := by
  funext x
  have hk : ∀ k, f^[k] x ∈ s ↔ x ∈ s := fun k ↦ by
    rw [← mem_preimage, preimage_iterate_eq_self hs k]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, birkhoffSum, birkhoffSum]
    exact Finset.sum_congr rfl fun k _ ↦ indicator_of_mem ((hk k).2 hx) _
  · rw [indicator_of_notMem hx, birkhoffSum]
    exact Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem (fun h ↦ hx ((hk k).1 h)) _

/-- The Birkhoff sum of an invariant (`invariants f`-measurable) function `h` is `n • h`.
Davidson (2021), p. 274: an invariant random variable satisfies `Z(Tω) = Z(ω)`. -/
theorem birkhoffSum_of_measurable_invariants [MeasurableSpace α] {M : Type*} [AddCommMonoid M]
    [MeasurableSpace M] [MeasurableSingletonClass M] {h : α → M}
    (hh : Measurable[invariants f] h) (n : ℕ) : birkhoffSum f h n = n • h :=
  birkhoffSum_of_comp_eq (comp_eq_of_measurable_invariants hh) n

end Algebraic

section Integrals

variable [MeasurableSpace α] {μ : Measure α} {f : α → α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under a measure-preserving `f`, the integral of `g ∘ f` over an `f`-invariant set equals the
integral of `g` over it. Davidson (2021), equation (14.20), p. 278 (one step of it). -/
theorem setIntegral_comp_of_measurableSet_invariants (hf : MeasurePreserving f μ μ) {s : Set α}
    (hs : MeasurableSet[invariants f] s) {g : α → E} (hg : AEStronglyMeasurable g μ) :
    ∫ x in s, g (f x) ∂μ = ∫ x in s, g x ∂μ := by
  rw [← integral_indicator hs.1, ← integral_indicator hs.1]
  have hcomp : s.indicator (fun x ↦ g (f x)) = fun x ↦ s.indicator g (f x) := by
    funext x
    have hx : f x ∈ s ↔ x ∈ s := by rw [← mem_preimage, hs.2]
    by_cases h : x ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (hx.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' ↦ h (hx.1 h'))]
  rw [hcomp, ← integral_map hf.measurable.aemeasurable
    (by rw [hf.map_eq]; exact hg.indicator hs.1), hf.map_eq]

omit [NormedSpace ℝ E] in
/-- Birkhoff sums of an integrable function along a measure-preserving map are integrable. -/
theorem integrable_birkhoffSum (hf : MeasurePreserving f μ μ) {g : α → E} (hg : Integrable g μ)
    (n : ℕ) : Integrable (birkhoffSum f g n) μ := by
  show Integrable (fun x ↦ ∑ k ∈ Finset.range n, (g ∘ f^[k]) x) μ
  exact integrable_finsetSum _ fun k _ ↦ (hf.iterate k).integrable_comp_of_integrable hg

/-- Birkhoff averages of an integrable function along a measure-preserving map are integrable. -/
theorem integrable_birkhoffAverage (hf : MeasurePreserving f μ μ) {g : α → E}
    (hg : Integrable g μ) (n : ℕ) : Integrable (birkhoffAverage ℝ f g n) μ :=
  (integrable_birkhoffSum hf hg n).smul _

/-- The integral of a Birkhoff sum over an invariant set is `n` times the integral of `g` over it.
Davidson (2021), equation (14.20), p. 278. -/
theorem setIntegral_birkhoffSum_of_measurableSet_invariants (hf : MeasurePreserving f μ μ)
    {s : Set α} (hs : MeasurableSet[invariants f] s) {g : α → E} (hg : Integrable g μ) (n : ℕ) :
    ∫ x in s, birkhoffSum f g n x ∂μ = n • ∫ x in s, g x ∂μ := by
  simp only [birkhoffSum]
  rw [integral_finsetSum (f := fun k x ↦ g (f^[k] x)) _ fun k _ ↦
    ((hf.iterate k).integrable_comp_of_integrable hg).integrableOn]
  have : ∀ k, ∫ x in s, g (f^[k] x) ∂μ = ∫ x in s, g x ∂μ := fun k ↦
    setIntegral_comp_of_measurableSet_invariants (hf.iterate k) (le_invariants_iterate f k s hs)
      hg.aestronglyMeasurable
  simp [this]

/-- The integral of a Birkhoff average (`n ≠ 0`) over an invariant set equals the integral of `g`
over it. Davidson (2021), equation (14.20), p. 278. -/
theorem setIntegral_birkhoffAverage_of_measurableSet_invariants (hf : MeasurePreserving f μ μ)
    {s : Set α} (hs : MeasurableSet[invariants f] s) {g : α → E} (hg : Integrable g μ) {n : ℕ}
    (hn : n ≠ 0) : ∫ x in s, birkhoffAverage ℝ f g n x ∂μ = ∫ x in s, g x ∂μ := by
  simp only [birkhoffAverage]
  rw [integral_smul, setIntegral_birkhoffSum_of_measurableSet_invariants hf hs hg n,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn), one_smul]

variable [CompleteSpace E]

/-- The conditional expectation on the invariant σ-algebra is unchanged by composing with a
measure-preserving map: `μ[g ∘ f | invariants f] = μ[g | invariants f]` a.e. A consequence of
Davidson (2021), equation (14.20), p. 278, used for D 14.4. -/
theorem condExp_comp_ae_eq (hf : MeasurePreserving f μ μ)
    [SigmaFinite (μ.trim (invariants_le f))] {g : α → E} (hg : Integrable g μ) :
    μ[g ∘ f | invariants f] =ᵐ[μ] μ[g | invariants f] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (invariants_le f)
    (hf.integrable_comp_of_integrable hg) (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun s hs _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp (invariants_le f) hg hs]
  exact (setIntegral_comp_of_measurableSet_invariants hf hs hg.aestronglyMeasurable).symm

/-- The conditional expectation on the invariant σ-algebra of a Birkhoff average (`n ≠ 0`) is that
of `g`. Davidson (2021), equation (14.20), p. 278. -/
theorem condExp_birkhoffAverage_ae_eq (hf : MeasurePreserving f μ μ)
    [SigmaFinite (μ.trim (invariants_le f))] {g : α → E} (hg : Integrable g μ) {n : ℕ}
    (hn : n ≠ 0) :
    μ[birkhoffAverage ℝ f g n | invariants f] =ᵐ[μ] μ[g | invariants f] := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (invariants_le f)
    (integrable_birkhoffAverage hf hg n) (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun s hs _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable).symm
  rw [setIntegral_condExp (invariants_le f) hg hs]
  exact (setIntegral_birkhoffAverage_of_measurableSet_invariants hf hs hg hn).symm

end Integrals

section AEInvariants

variable [MeasurableSpace α]

/-- **Davidson's invariant σ-field** `ℐ`: the measurable sets `s` with `f ⁻¹' s =ᵐ[μ] s`
(Davidson (2021), p. 273, "invariant under `T` if `P(TE △ E) = 0`"). That these sets form a
σ-field is Theorem 14.2, p. 274. Davidson uses the image `TE` of a bijective, bimeasurable,
measure-preserving `T`; under those hypotheses `P(TE △ E) = P(E △ T⁻¹E)`, so his ℐ is this one.
The preimage form is what is generalized here: the σ-field proof needs no hypothesis on `f`. -/
@[instance_reducible]
def aeInvariants (f : α → α) (μ : Measure α) : MeasurableSpace α where
  MeasurableSet' s := MeasurableSet s ∧ f ⁻¹' s =ᵐ[μ] s
  measurableSet_empty := ⟨MeasurableSet.empty, by rw [preimage_empty]⟩
  measurableSet_compl s hs := ⟨hs.1.compl, by rw [preimage_compl]; exact hs.2.compl⟩
  measurableSet_iUnion s hs := ⟨MeasurableSet.iUnion fun i ↦ (hs i).1, by
    rw [preimage_iUnion]; exact EventuallyEqSet.countable_iUnion fun i ↦ (hs i).2⟩

variable {f : α → α} {μ : Measure α}

/-- Membership in `aeInvariants f μ` (Davidson (2021), p. 273). -/
theorem measurableSet_aeInvariants {s : Set α} :
    MeasurableSet[aeInvariants f μ] s ↔ MeasurableSet s ∧ f ⁻¹' s =ᵐ[μ] s :=
  Iff.rfl

/-- Davidson's `ℐ` is a sub-σ-algebra of the ambient one. -/
theorem aeInvariants_le : aeInvariants f μ ≤ ‹MeasurableSpace α› := fun _ hs ↦ hs.1

/-- Strictly invariant measurable sets are a.e. invariant. -/
theorem invariants_le_aeInvariants : invariants f ≤ aeInvariants f μ := fun _ hs ↦
  ⟨hs.1, by rw [hs.2]⟩

/-- Every a.e.-invariant measurable set is a.e. equal to a strictly invariant measurable set, for a
quasi-measure-preserving `f`. Davidson (2021), p. 274: allowing invariance up to null sets "does
not change anything important". A wrapper of mathlib's
`QuasiMeasurePreserving.exists_preimage_eq_of_preimage_ae`. -/
theorem exists_measurableSet_invariants_ae_eq (hf : QuasiMeasurePreserving f μ μ)
    (hfm : Measurable f) {s : Set α} (hs : MeasurableSet[aeInvariants f μ] s) :
    ∃ t, MeasurableSet[invariants f] t ∧ t =ᵐ[μ] s := by
  obtain ⟨t, htm, hts, htf⟩ :=
    hf.exists_preimage_eq_of_preimage_ae hfm hs.1.nullMeasurableSet hs.2
  exact ⟨t, ⟨htm, htf⟩, hts⟩

/-- The conditional expectations on the strictly invariant σ-algebra `invariants f` and on
Davidson's a.e.-invariant σ-field `aeInvariants f μ` agree a.e., for a quasi-measure-preserving
`f`. So the limit `E(X₁ | ℐ)` of Davidson (2021), Theorem 14.4, p. 275, can be taken with respect
to mathlib's `invariants f`. -/
theorem condExp_invariants_ae_eq_condExp_aeInvariants {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hf : QuasiMeasurePreserving f μ μ)
    (hfm : Measurable f) [SigmaFinite (μ.trim (invariants_le f))] (g : α → E) :
    μ[g | invariants f] =ᵐ[μ] μ[g | aeInvariants f μ] := by
  by_cases hg : Integrable g μ
  swap
  · rw [condExp_of_not_integrable hg, condExp_of_not_integrable hg]
  have : SigmaFinite (μ.trim (aeInvariants_le (f := f) (μ := μ))) :=
    sigmaFiniteTrim_mono aeInvariants_le invariants_le_aeInvariants
  refine ae_eq_condExp_of_forall_setIntegral_eq aeInvariants_le hg
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_condExp.mono invariants_le_aeInvariants).aestronglyMeasurable)
  obtain ⟨t, ht, hts⟩ := exists_measurableSet_invariants_ae_eq hf hfm hs
  rw [← setIntegral_congr_set hts, ← setIntegral_congr_set hts,
    setIntegral_condExp (invariants_le f) hg ht]

end AEInvariants

end MartingaleLimit
