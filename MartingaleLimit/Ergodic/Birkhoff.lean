/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Ergodic.Maximal
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.Dynamics.BirkhoffSum.QuasiMeasurePreserving
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Birkhoff's pointwise ergodic theorem

Source: J. Davidson, *Stochastic Limit Theory*, 2nd ed. (Oxford University Press, 2021),
Theorem 14.4, p. 275 (proof pp. 277–278), and its ergodic case, Theorem 14.6, p. 279.

For a measure-preserving map `f` of a finite measure space and an integrable real `g`,
the Birkhoff averages `birkhoffAverage ℝ f g n x = n⁻¹ ∑_{k<n} g (f^[k] x)` converge for a.e. `x`
to `μ[g | invariants f] x` (`ae_tendsto_birkhoffAverage_condExp`); the limit may equally be taken
to be the conditional expectation on Davidson's a.e.-invariant σ-field `ℐ`
(`ae_tendsto_birkhoffAverage_condExp_aeInvariants`). If `f` is ergodic and `μ` a probability,
the limit is the constant `∫ g dμ` (`ae_tendsto_birkhoffAverage_integral_of_ergodic`).

## Proof

Davidson first proves a.s. convergence of the averages to an invariant limit (via the invariance
of `limsup` and `liminf`, (14.16)–(14.18)), then identifies the limit with `E(X₁ | ℐ)` by uniform
integrability ((14.19)–(14.22)). Here the limit is identified directly, which avoids both the
`limsup` invariance argument and uniform integrability. Write `Sₙ = birkhoffSum f g n` and
`h = μ[g | invariants f]`. For `β : ℝ` the set
`B(β) = {x | supₙ (Sₙ x − n β) = ∞}` is strictly `f`-invariant
(`preimage_setOf_forall_exists_lt_birkhoffSum_sub`), because
`S_{n+1} x − (n+1) β = (g x − β) + (Sₙ (f x) − n β)`. For `γ < β` the set
`s = B(β) ∩ {h < γ}` is strictly invariant and contained in Davidson's `Λ(β)`, so Lemma 14.5
(`mul_measureReal_le_setIntegral_of_measurableSet_invariants`) gives
`β μ(s) ≤ ∫_s g = ∫_s h ≤ γ μ(s)`, whence `μ(s) = 0`
(`measure_setOf_forall_exists_lt_birkhoffSum_sub_inter_condExp_lt`). Off these countably many
null sets (rational `γ < β`), `limsupₙ Sₙ x / n ≤ h x`; the same applied to `-g` bounds the
`liminf` below.
-/

open MeasureTheory MeasurableSpace Filter Set Function
open scoped ENNReal Topology

namespace MartingaleLimit

variable {α : Type*}

section Pointwise

variable {f : α → α} {g : α → ℝ}

/-- The set `{x | supₙ (Sₙ x − n β) = ∞}` (written with natural-number thresholds) is strictly
invariant: its preimage under `f` is itself. This replaces the invariance of
`limsupₙ Sₙ / n` in Davidson (2021), proof of Theorem 14.4, (14.16), p. 277. -/
theorem preimage_setOf_forall_exists_lt_birkhoffSum_sub (β : ℝ) :
    f ⁻¹' {x | ∀ C : ℕ, ∃ n : ℕ, (C : ℝ) < birkhoffSum f g n x - n * β} =
      {x | ∀ C : ℕ, ∃ n : ℕ, (C : ℝ) < birkhoffSum f g n x - n * β} := by
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  constructor
  · intro h C
    obtain ⟨C', hC'⟩ := exists_nat_ge ((C : ℝ) - (g x - β))
    obtain ⟨n, hn⟩ := h C'
    refine ⟨n + 1, ?_⟩
    rw [birkhoffSum_succ_apply']
    push_cast
    linarith
  · intro h C
    obtain ⟨C', hC'⟩ := exists_nat_ge (max ((C : ℝ) + (g x - β)) 0)
    obtain ⟨n, hn⟩ := h C'
    have h1 := le_max_left ((C : ℝ) + (g x - β)) 0
    have h2 := le_max_right ((C : ℝ) + (g x - β)) 0
    cases n with
    | zero =>
      simp only [birkhoffSum_zero_apply, CharP.cast_eq_zero, zero_mul, sub_zero] at hn
      linarith
    | succ n =>
      refine ⟨n, ?_⟩
      rw [birkhoffSum_succ_apply'] at hn
      push_cast at hn
      linarith

end Pointwise

section Measure

variable [MeasurableSpace α] {μ : Measure α} {f : α → α} {g : α → ℝ}

/-- Birkhoff sums of a measurable function along a measurable map are measurable. -/
theorem measurable_birkhoffSum (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable (birkhoffSum f g n) := by
  show Measurable fun x ↦ ∑ k ∈ Finset.range n, g (f^[k] x)
  exact Finset.measurable_sum _ fun k _ ↦ hg.comp (hf.iterate k)

/-- For measurable `g` and measurable `f`, the set `{x | supₙ (Sₙ x − n β) = ∞}` lies in the
invariant σ-algebra `invariants f`. -/
theorem measurableSet_invariants_setOf_forall_exists_lt_birkhoffSum_sub (hf : Measurable f)
    (hg : Measurable g) (β : ℝ) :
    MeasurableSet[invariants f]
      {x | ∀ C : ℕ, ∃ n : ℕ, (C : ℝ) < birkhoffSum f g n x - n * β} := by
  refine ⟨?_, preimage_setOf_forall_exists_lt_birkhoffSum_sub β⟩
  simp only [ofPred_forall, ofPred_exists]
  exact MeasurableSet.iInter fun C ↦ MeasurableSet.iUnion fun n ↦
    measurableSet_lt measurable_const ((measurable_birkhoffSum hf hg n).sub_const _)

/-- The key null set: for `γ < β`, the invariant set where `supₙ (Sₙ − n β) = ∞` and
`μ[g | invariants f] < γ` is null. Davidson (2021), proof of Theorem 14.4, (14.17)–(14.18),
p. 277, with the set `M(α, β)` replaced by this one (Lemma 14.5 is applied once). -/
theorem measure_setOf_forall_exists_lt_birkhoffSum_sub_inter_condExp_lt [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hgm : Measurable g) (hg : Integrable g μ) {β γ : ℝ}
    (hγβ : γ < β) :
    μ ({x | ∀ C : ℕ, ∃ n : ℕ, (C : ℝ) < birkhoffSum f g n x - n * β} ∩
      {x | μ[g | invariants f] x < γ}) = 0 := by
  set B := {x | ∀ C : ℕ, ∃ n : ℕ, (C : ℝ) < birkhoffSum f g n x - n * β}
  set h := μ[g | invariants f]
  set s := B ∩ {x | h x < γ}
  have hB : MeasurableSet[invariants f] B :=
    measurableSet_invariants_setOf_forall_exists_lt_birkhoffSum_sub hf.measurable hgm β
  have hhm : Measurable[invariants f] h := stronglyMeasurable_condExp.measurable
  have hlt : MeasurableSet[invariants f] {x | h x < γ} := hhm measurableSet_Iio
  have hs : MeasurableSet[invariants f] s := hB.inter hlt
  have hsΛ : s ∩ {x | ∃ n : ℕ, n * β < birkhoffSum f g n x} = s := by
    refine inter_eq_left.2 fun x hx ↦ ?_
    obtain ⟨n, hn⟩ := hx.1 0
    exact ⟨n, by simp only [CharP.cast_eq_zero] at hn; linarith⟩
  have key := mul_measureReal_le_setIntegral_of_measurableSet_invariants hf hg hs β
  rw [hsΛ, ← setIntegral_condExp (invariants_le f) hg hs] at key
  have h2 : ∫ x in s, h x ∂μ ≤ ∫ _ in s, γ ∂μ :=
    setIntegral_mono_on integrable_condExp.integrableOn (integrable_const γ).integrableOn hs.1
      fun x hx ↦ hx.2.le
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 : (β - γ) * μ.real s ≤ 0 := by linarith
  have h4 : μ.real s = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h3 (sub_pos.2 hγβ)) measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 h4

/-- The upper half of the pointwise ergodic theorem for measurable `g`: for a.e. `x`, every
`a > μ[g | invariants f] x` eventually exceeds the Birkhoff averages at `x`
(`limsupₙ Sₙ x / n ≤ μ[g | invariants f] x`). Davidson (2021), proof of Theorem 14.4, p. 277. -/
theorem ae_eventually_birkhoffAverage_lt [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hgm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ a, μ[g | invariants f] x < a →
      ∀ᶠ n in atTop, birkhoffAverage ℝ f g n x < a := by
  have hnull : ∀ q : ℚ × ℚ, ∀ᵐ x ∂μ, ((q.1 : ℝ) < q.2) →
      x ∉ {x | ∀ C : ℕ, ∃ n : ℕ, (C : ℝ) < birkhoffSum f g n x - n * (q.2 : ℝ)} ∩
        {x | μ[g | invariants f] x < q.1} := by
    intro q
    by_cases hq : (q.1 : ℝ) < q.2
    · exact (measure_eq_zero_iff_ae_notMem.1
        (measure_setOf_forall_exists_lt_birkhoffSum_sub_inter_condExp_lt hf hgm hg hq)).mono
          fun x hx _ ↦ hx
    · exact ae_of_all _ fun x h' ↦ absurd h' hq
  filter_upwards [ae_all_iff.2 hnull] with x hx a ha
  obtain ⟨γ, hγ1, hγ2⟩ := exists_rat_btwn ha
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn hγ2
  have hxB : x ∉ {x | ∀ C : ℕ, ∃ n : ℕ, (C : ℝ) < birkhoffSum f g n x - n * (β : ℝ)} :=
    fun hB ↦ hx (γ, β) (by exact_mod_cast hβ1) ⟨hB, hγ1⟩
  simp only [mem_ofPred_eq, not_forall, not_exists, not_lt] at hxB
  obtain ⟨C, hC⟩ := hxB
  have hlim : Tendsto (fun n : ℕ ↦ (C : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 hβ2)), eventually_ge_atTop 1]
    with n hn hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hCn := hC n
  rw [birkhoffAverage, smul_eq_mul]
  calc (n : ℝ)⁻¹ * birkhoffSum f g n x ≤ (n : ℝ)⁻¹ * (n * β + C) := by
        gcongr
        linarith
    _ = β + C / n := by field_simp
    _ < a := by linarith

/-- **Birkhoff's pointwise ergodic theorem** for a measurable `g` (the general case is
`ae_tendsto_birkhoffAverage_condExp`). Davidson (2021), Theorem 14.4, p. 275. -/
theorem ae_tendsto_birkhoffAverage_condExp_of_measurable [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hgm : Measurable g) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (μ[g | invariants f] x)) := by
  filter_upwards [ae_eventually_birkhoffAverage_lt hf hgm hg,
    ae_eventually_birkhoffAverage_lt hf hgm.neg hg.neg, condExp_neg g (invariants f)]
    with x hu hl hneg
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ hu a ha⟩
  have hl' := hl (-a) (by rw [hneg, Pi.neg_apply]; linarith)
  filter_upwards [hl'] with n hn
  rw [birkhoffAverage_neg_apply] at hn
  linarith

/-- **Birkhoff's pointwise ergodic theorem**: for a measure-preserving map `f` of a finite measure
space and an integrable real `g`, the Birkhoff averages `n⁻¹ ∑_{k<n} g (f^[k] x)` converge for
a.e. `x` to `μ[g | invariants f] x`. Davidson (2021), Theorem 14.4, p. 275 (there for the shift
of a stationary integrable sequence on a probability space, `g = X₁`, with the limit
`E(X₁ | ℐ)`; see `ae_tendsto_birkhoffAverage_condExp_aeInvariants` for that σ-field). -/
theorem ae_tendsto_birkhoffAverage_condExp [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (μ[g | invariants f] x)) := by
  set g' := hg.1.mk g
  have hgg' : g =ᵐ[μ] g' := hg.1.ae_eq_mk
  have hm' : Measurable g' := hg.1.stronglyMeasurable_mk.measurable
  have hall : ∀ᵐ x ∂μ, ∀ n, birkhoffAverage ℝ f g n x = birkhoffAverage ℝ f g' n x :=
    ae_all_iff.2 fun n ↦ hf.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℝ hgg' n
  filter_upwards [ae_tendsto_birkhoffAverage_condExp_of_measurable hf hm' (hg.congr hgg'), hall,
    condExp_congr_ae (m := invariants f) hgg'] with x hx hxn hc
  rw [show (birkhoffAverage ℝ f g · x) = (birkhoffAverage ℝ f g' · x) from funext hxn, hc]
  exact hx

/-- **Birkhoff's pointwise ergodic theorem**, with Davidson's invariant σ-field `ℐ`
(`aeInvariants f μ`, sets invariant up to null sets) in the limit. Davidson (2021),
Theorem 14.4, p. 275. -/
theorem ae_tendsto_birkhoffAverage_condExp_aeInvariants [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (μ[g | aeInvariants f μ] x)) := by
  filter_upwards [ae_tendsto_birkhoffAverage_condExp hf hg,
    condExp_invariants_ae_eq_condExp_aeInvariants hf.quasiMeasurePreserving hf.measurable g]
    with x hx hc
  rwa [← hc]

/-- The conditional expectation on the invariant σ-algebra of an ergodic map on a probability
space is a.e. the constant `∫ g dμ`. Davidson (2021), proof of Theorem 14.6, p. 279 (an ergodic
process has a trivial invariant σ-field, so `E(X₁ | ℐ) = E(X₁)`). -/
theorem condExp_invariants_ae_eq_integral_of_ergodic [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (g : α → ℝ) : μ[g | invariants f] =ᵐ[μ] fun _ ↦ ∫ y, g y ∂μ := by
  have hcomp : μ[g | invariants f] ∘ f = μ[g | invariants f] :=
    comp_eq_of_measurable_invariants stronglyMeasurable_condExp.measurable
  obtain ⟨c, hc⟩ := hf.ae_eq_const_of_ae_eq_comp_ae
    (stronglyMeasurable_condExp.mono (invariants_le f)).aestronglyMeasurable hcomp.eventuallyEq
  have hci : c = ∫ y, g y ∂μ := by
    have := integral_congr_ae hc
    rw [integral_condExp (invariants_le f)] at this
    simpa using this.symm
  rw [← hci]
  exact hc

/-- **Birkhoff's ergodic theorem, ergodic case**: for an ergodic map `f` of a probability space
and an integrable real `g`, the Birkhoff averages converge a.e. to the constant `∫ g dμ`.
Davidson (2021), Theorem 14.6, p. 279 (the ergodic theorem). -/
theorem ae_tendsto_birkhoffAverage_integral_of_ergodic [IsProbabilityMeasure μ] (hf : Ergodic f μ)
    (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (∫ y, g y ∂μ)) := by
  filter_upwards [ae_tendsto_birkhoffAverage_condExp hf.toMeasurePreserving hg,
    condExp_invariants_ae_eq_integral_of_ergodic hf g] with x hx hc
  rwa [hc] at hx

/-- Along a measure-preserving map, `g ∘ f^[k]` has the law of `g` (stationarity of
`Xₜ = X₁ ∘ T^{t-1}`, Davidson (2021), Section 14.2). -/
theorem identDistrib_comp_iterate (hf : MeasurePreserving f μ μ) (hg : AEMeasurable g μ)
    (k : ℕ) : ProbabilityTheory.IdentDistrib (g ∘ f^[k]) g μ μ where
  aemeasurable_fst := hg.comp_quasiMeasurePreserving (hf.iterate k).quasiMeasurePreserving
  aemeasurable_snd := hg
  map_eq := by
    rw [← AEMeasurable.map_map_of_aemeasurable (by rw [(hf.iterate k).map_eq]; exact hg)
      (hf.iterate k).measurable.aemeasurable, (hf.iterate k).map_eq]

/-- The Birkhoff averages of an `Lᵖ` function (`1 ≤ p < ∞`) along a measure-preserving map of a
finite measure space are uniformly integrable. Davidson (2021), proof of Theorem 14.4,
(14.21)–(14.22), p. 278 (there for `p = 1`). -/
theorem uniformIntegrable_birkhoffAverage [IsFiniteMeasure μ] (hf : MeasurePreserving f μ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : MemLp g p μ) :
    UniformIntegrable (birkhoffAverage ℝ f g) p μ := by
  have hF : UniformIntegrable (fun k ↦ g ∘ f^[k]) p μ :=
    ProbabilityTheory.MemLp.uniformIntegrable_of_identDistrib (j := 0) hp hp' (by simpa using hg)
      fun k ↦ (identDistrib_comp_iterate hf hg.aestronglyMeasurable.aemeasurable k).trans
        (identDistrib_comp_iterate hf hg.aestronglyMeasurable.aemeasurable 0).symm
  have heq : birkhoffAverage ℝ f g =
      fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, g ∘ f^[k] := by
    funext n x
    simp [birkhoffAverage, birkhoffSum, Finset.sum_apply]
  rw [heq]
  exact uniformIntegrable_average hp hF

/-- **Birkhoff's ergodic theorem in `Lᵖ`** (`1 ≤ p < ∞`): for a measure-preserving map `f` of a
finite measure space and `g ∈ Lᵖ`, the Birkhoff averages converge in `Lᵖ` to
`μ[g | invariants f]`. Beyond Davidson (2021), Theorem 14.4, p. 275 (a.s. convergence); the
`p = 1` case is the uniform-integrability step of its proof, (14.21)–(14.22), p. 278. Proof:
a.e. convergence (`ae_tendsto_birkhoffAverage_condExp`) and Vitali's theorem. -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_condExp [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : MemLp g p μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ f g n - μ[g | invariants f]) p μ) atTop
      (𝓝 0) := by
  have hgi : Integrable g μ := hg.integrable hp
  exact tendsto_Lp_finite_of_tendsto_ae hp hp'
    (fun n ↦ (integrable_birkhoffAverage hf hgi n).aestronglyMeasurable) (hg.condExp hp)
    (uniformIntegrable_birkhoffAverage hf hp hp' hg).1 (ae_tendsto_birkhoffAverage_condExp hf hgi)

/-- **Ergodic theorem in `Lᵖ`** (`1 ≤ p < ∞`): for an ergodic map of a probability space and
`g ∈ Lᵖ`, the Birkhoff averages converge in `Lᵖ` to the constant `∫ g dμ`. Beyond Davidson
(2021), Theorem 14.6, p. 279 (a.s. convergence). -/
theorem tendsto_eLpNorm_birkhoffAverage_sub_integral_of_ergodic [IsProbabilityMeasure μ]
    (hf : Ergodic f μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (hg : MemLp g p μ) :
    Tendsto (fun n ↦ eLpNorm (birkhoffAverage ℝ f g n - fun _ ↦ ∫ y, g y ∂μ) p μ) atTop
      (𝓝 0) := by
  refine (tendsto_eLpNorm_birkhoffAverage_sub_condExp hf.toMeasurePreserving hp hp' hg).congr
    fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [condExp_invariants_ae_eq_integral_of_ergodic hf g] with x hx
  simp [hx]

end Measure

end MartingaleLimit
