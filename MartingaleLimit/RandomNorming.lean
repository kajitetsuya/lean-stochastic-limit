/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.StableLimit
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Random norming and the full σ-field

## Main statements

* `StableTendsto.lift`: if the variables are eventually measurable for `m₀`, stable convergence
  relative to `m₀` is stable convergence relative to the full σ-field.
* `StableTendsto.studentize`: if `S n → N(0, Q)` stably and `U n → Q > 0` in measure, then
  `S n / √(U n) → N(0, 1)` stably. Convergence in distribution alone does not give this when `Q` is
  random.
* `tendstoInMeasure_comp_of_continuousAt`: the continuous mapping theorem for convergence in
  measure along countably generated filters.
* `exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure`: a limit in measure of `m₀`-measurable
  functions has an `m₀`-measurable version.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MartingaleLimit

variable {ι Ω E : Type*} {m₀ mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}

/-- A limit in measure of functions that are eventually measurable for `m₀` has an
`m₀`-measurable version. -/
theorem exists_stronglyMeasurable_ae_eq_of_tendstoInMeasure [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ᶠ n in l, StronglyMeasurable[m₀] (f n))
    (h : TendstoInMeasure μ f l g) : ∃ g', StronglyMeasurable[m₀] g' ∧ g =ᵐ[μ] g' := by
  obtain ⟨ns, hns, hae⟩ := h.exists_seq_tendsto_ae'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hns.eventually hf)
  refine ⟨fun ω => limUnder atTop fun i => f (ns (i + N)) ω,
    @StronglyMeasurable.limUnder _ _ _ m₀ _ _ _ _ _ _ _ fun i => hN _ (Nat.le_add_left N i), ?_⟩
  filter_upwards [hae] with ω hω
  exact ((hω.comp (tendsto_add_atTop_nat N)).limUnder_eq).symm

/-- **Continuous mapping theorem** for convergence in measure, for a function that is continuous at
almost every value of the limit. -/
theorem tendstoInMeasure_comp_of_continuousAt [IsFiniteMeasure μ] [l.IsCountablyGenerated]
    {f : ι → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ n, AEMeasurable (f n) μ) (h : TendstoInMeasure μ f l g)
    {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (hc : ∀ᵐ ω ∂μ, ContinuousAt Φ (g ω)) :
    TendstoInMeasure μ (fun n ω => Φ (f n ω)) l (fun ω => Φ (g ω)) := by
  intro ε hε
  refine tendsto_of_seq_tendsto fun s hs => ?_
  have h1 : TendstoInMeasure μ (fun k => f (s k)) atTop g := fun ε hε => (h ε hε).comp hs
  have h2 : TendstoInMeasure μ (fun k ω => Φ (f (s k) ω)) atTop (fun ω => Φ (g ω)) := by
    refine (exists_seq_tendstoInMeasure_atTop_iff
      fun k => (hΦ.comp_aemeasurable (hf (s k))).aestronglyMeasurable).2 ?_
    intro ns hns
    obtain ⟨ns', hns', hae⟩ :=
      (exists_seq_tendstoInMeasure_atTop_iff fun k => (hf (s k)).aestronglyMeasurable).1 h1 ns hns
    refine ⟨ns', hns', ?_⟩
    filter_upwards [hae, hc] with ω h3 h4
    exact h4.tendsto.comp h3
  exact h2 ε hε

section Lift

variable [TopologicalSpace E] [mE : MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E}
  {κ κ' : Kernel[m₀, mE] Ω E}

omit [BorelSpace E] in
/-- Almost surely equal sequences have the same stable limits. -/
theorem StableTendsto.congr_ae {X' : ι → Ω → E} (h : StableTendsto μ X l κ)
    (hX : ∀ᶠ n in l, X n =ᵐ[μ] X' n) : StableTendsto μ X' l κ := fun f Y hY hYm => by
  refine (h f Y hY hYm).congr' ?_
  filter_upwards [hX] with n hn
  exact integral_congr_ae (hn.mono fun ω hω => by simp only [hω])

omit [BorelSpace E] in
theorem StableTendsto.congr_kernel (h : StableTendsto μ X l κ) (hκ : ∀ᵐ ω ∂μ, κ ω = κ' ω) :
    StableTendsto μ X l κ' := fun f Y hY hYm => by
  have e : ∫ ω, Y ω * ∫ x, f x ∂(κ' ω) ∂μ = ∫ ω, Y ω * ∫ x, f x ∂(κ ω) ∂μ :=
    integral_congr_ae (hκ.mono fun ω hω => by simp only [hω])
  rw [e]
  exact h f Y hY hYm

/-- If the variables are eventually measurable for `m₀`, then stable convergence relative to `m₀`
is stable convergence relative to the full σ-field. -/
theorem StableTendsto.lift [IsFiniteMeasure μ] [IsMarkovKernel κ] (hm : m₀ ≤ mΩ)
    (h : StableTendsto μ X l κ) (hX : ∀ᶠ n in l, Measurable[m₀] (X n)) :
    StableTendsto μ X l (liftKernel hm κ) := by
  intro f Y hY _
  have key : ∀ W : Ω → ℝ, StronglyMeasurable[m₀] W → (∀ ω, ‖W ω‖ ≤ ‖f‖) →
      ∫ ω, (μ[Y | m₀]) ω * W ω ∂μ = ∫ ω, Y ω * W ω ∂μ := fun W hW hWb => by
    have hi : Integrable (Y * W) μ :=
      hY.mul_bdd (hW.mono hm).aestronglyMeasurable (ae_of_all _ hWb)
    have h1 := condExp_mul_of_stronglyMeasurable_right hW hi hY
    rw [← integral_condExp hm (f := fun ω => Y ω * W ω)]
    exact (integral_congr_ae h1).symm
  have hκ : StronglyMeasurable[m₀] fun ω => ∫ x, f x ∂(κ ω) :=
    StronglyMeasurable.integral_kernel (mα := m₀) f.continuous.measurable.stronglyMeasurable
  have h1 := h f (μ[Y | m₀]) integrable_condExp stronglyMeasurable_condExp
  rw [key _ hκ fun ω => by
    simpa using norm_integral_le_of_norm_le_const (μ := κ ω) (f := f) (C := ‖f‖)
      (ae_of_all _ fun x => f.norm_coe_le_norm x)] at h1
  refine h1.congr' ?_
  filter_upwards [hX] with n hn
  exact key (fun ω => f (X n ω)) (f.continuous.measurable.comp hn).stronglyMeasurable
    fun ω => f.norm_coe_le_norm _

end Lift

/-- **Random norming.** If `S n → N(0, Q)` stably and `U n → Q > 0` in measure, then
`S n / √(U n) → N(0, 1)` stably. In particular the limit does not depend on the random `Q`. -/
theorem StableTendsto.studentize [IsFiniteMeasure μ] [l.IsCountablyGenerated] (hm : m₀ ≤ mΩ)
    {S U : ι → Ω → ℝ} {Q : Ω → ℝ} (hQm : Measurable[m₀] Q) (hQ0 : ∀ᵐ ω ∂μ, 0 < Q ω)
    (hSm : ∀ n, AEMeasurable (S n) μ) (hUm : ∀ n, AEMeasurable (U n) μ)
    (hS : StableTendsto μ S l
      (gaussianKernel (@measurable_const _ _ _ m₀ (0 : ℝ)) hQm))
    (hU : TendstoInMeasure μ U l Q) :
    StableTendsto μ (fun n ω => S n ω / √(U n ω)) l
      (@Kernel.const Ω ℝ m₀ _ (gaussianReal 0 1)) := by
  have hΦ : Measurable fun x : ℝ => (√x)⁻¹ := by fun_prop
  have hV : Measurable[m₀] fun ω => (√(Q ω))⁻¹ := hΦ.comp hQm
  have h1 := tendstoInMeasure_comp_of_continuousAt hUm hU hΦ (hQ0.mono fun ω hω =>
    (Real.continuous_sqrt.continuousAt).inv₀ (Real.sqrt_pos.2 hω).ne')
  have h2 := (hS.prodMk hm hSm hV (fun n => hΦ.comp_aemeasurable (hUm n)) h1).continuous_comp
    (g := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
  simp only [div_eq_mul_inv]
  refine h2.congr_kernel (hQ0.mono fun ω hω => ?_)
  have hmul : Measurable fun p : ℝ × ℝ => p.1 * p.2 := by fun_prop
  rw [Kernel.map_apply _ hmul, Kernel.const_apply]
  have e1 : prodDiracKernel (gaussianKernel (@measurable_const _ _ _ m₀ (0 : ℝ)) hQm) hV ω =
      (gaussianReal 0 (Q ω).toNNReal).prod (Measure.dirac (√(Q ω))⁻¹) := by
    unfold prodDiracKernel
    rw [Kernel.prod_apply, Kernel.deterministic_apply, gaussianKernel_apply]
  rw [e1, Measure.prod_dirac, Measure.map_map hmul (by fun_prop)]
  have e2 : (fun p : ℝ × ℝ => p.1 * p.2) ∘ (fun x => (x, (√(Q ω))⁻¹)) =
      fun x => x * (√(Q ω))⁻¹ := rfl
  rw [e2, gaussianReal_map_mul_const, mul_zero]
  congr 1
  ext
  push_cast
  rw [inv_pow, Real.sq_sqrt hω.le, Real.coe_toNNReal _ hω.le, inv_mul_cancel₀ hω.ne']

end MartingaleLimit
