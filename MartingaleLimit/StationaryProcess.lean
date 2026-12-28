/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.StationaryVariance
import Mathlib.MeasureTheory.Function.FactorsThrough

/-!
# The functional central limit theorem for a stationary process

The theorems of `MartingaleLimit.StationaryCLT` are about a measure-preserving map `T` and a σ-field
`F₀ ≤ T⁻¹ F₀`. The intended model is the two-sided shift with the σ-field of the past. (For a one-sided
shift, `F₀ ≤ T⁻¹ F₀` would put `F₀` inside the tail σ-field.) This file states the theorem for a
stationary process `ξ i`, `i ∈ ℤ`, with values in a measurable space `S`, on an arbitrary probability
space, and for the sequence `X j = g (…, ξ (j - 1), ξ j)` of values of a function of its past. The case
`g x = x 0` with `S = ℝ` is the process itself, and a process `ξ` with more information than `X` is
allowed.

## Main definitions

* `shiftMap`: the shift on `ℤ → S`.
* `coordPastSigmaAlgebra S`: the σ-field on `ℤ → S` of the coordinates `i ≤ 0`.
* `processPath ξ`: the path `ω ↦ (i ↦ ξ i ω)`.

## Main results

* `StableTendsto.comp_measurePreserving`: stable limits relative to the full σ-field are preserved by
  measure-preserving maps, and remain stable relative to the full σ-field of the new space.
* `exists_stableTendsto_of_stationary`: the theorem for functions of the past of a stationary process.
* `exists_stableTendsto_of_stationary_real`: the theorem for a real stationary process under the
  condition `∑ n ^ (-3 / 2) ‖E[S n | ξ i, i ≤ 0]‖₂ < ∞`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace MartingaleLimit

section Factor

variable {ι Ω Ω₂ E : Type*} {mΩ : MeasurableSpace Ω} {mΩ₂ : MeasurableSpace Ω₂} {μ : Measure Ω}
  {ν : Measure Ω₂} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {l : Filter ι} [TopologicalSpace E]
  [mE : MeasurableSpace E] [BorelSpace E]

omit [IsFiniteMeasure ν] in
/-- **Stable convergence and measure-preserving maps.** If `X n → κ` stably relative to the full σ-field
of the space `(Ω₂, ν)` and `φ` is a measure-preserving map to that space, then `X n ∘ φ → κ ∘ φ` stably
relative to the full σ-field of the first space, which may be larger than that of `φ`. -/
theorem StableTendsto.comp_measurePreserving {φ : Ω → Ω₂} (hφ : MeasurePreserving φ μ ν)
    {X : ι → Ω₂ → E} (hX : ∀ n, AEMeasurable (X n) ν) {κ : Kernel Ω₂ E} [IsMarkovKernel κ]
    (h : StableTendsto ν X l κ) {κ' : Kernel Ω E} (hκ : ∀ᵐ ω ∂μ, κ' ω = κ (φ ω)) :
    StableTendsto μ (fun n ω => X n (φ ω)) l κ' := by
  intro f Y hY _
  have hle : mΩ₂.comap φ ≤ mΩ := hφ.measurable.comap_le
  have hYc : StronglyMeasurable[mΩ₂.comap φ] (μ[Y | mΩ₂.comap φ]) := stronglyMeasurable_condExp
  obtain ⟨Z, hZm, hZ⟩ := StronglyMeasurable.exists_eq_measurable_comp hYc
  have hZi : Integrable Z ν := by
    rw [← hφ.integrable_comp hZm.aestronglyMeasurable, ← hZ]
    exact integrable_condExp
  -- integrals against `Y` are integrals against `Z`
  have key : ∀ G : Ω₂ → ℝ, StronglyMeasurable G → (∀ x, ‖G x‖ ≤ ‖f‖) →
      ∫ ω, Y ω * G (φ ω) ∂μ = ∫ x, Z x * G x ∂ν := fun G hG hGb => by
    have hGm : StronglyMeasurable[mΩ₂.comap φ] (G ∘ φ) := hG.comp_measurable (comap_measurable φ)
    have hi : Integrable (Y * G ∘ φ) μ :=
      hY.mul_bdd (hGm.mono hle).aestronglyMeasurable (ae_of_all _ fun ω => hGb (φ ω))
    change ∫ ω, (Y * G ∘ φ) ω ∂μ = _
    rw [← integral_condExp hle, integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hGm hi hY), hZ,
      ← hφ.map_eq]
    exact (integral_map hφ.aemeasurable (hZm.mul hG).aestronglyMeasurable).symm
  have hlim : ∫ ω, Y ω * ∫ x, f x ∂(κ' ω) ∂μ = ∫ x, Z x * ∫ y, f y ∂(κ x) ∂ν := by
    rw [← key (fun x => ∫ y, f y ∂(κ x)) (StronglyMeasurable.integral_kernel
      f.continuous.measurable.stronglyMeasurable) fun x => by
        simpa using norm_integral_le_of_norm_le_const (μ := κ x) (ae_of_all _ f.norm_coe_le_norm)]
    exact integral_congr_ae (hκ.mono fun ω hω => by simp only [hω])
  rw [hlim]
  refine (h f Z hZi hZm).congr fun n => ?_
  set X' := (hX n).mk (X n) with hX'
  have h1 : ∫ x, Z x * f (X n x) ∂ν = ∫ x, Z x * f (X' x) ∂ν :=
    integral_congr_ae ((hX n).ae_eq_mk.mono fun x hx => by simp only [hx, hX'])
  rw [h1, ← key (fun x => f (X' x)) (f.continuous.measurable.comp (hX n).measurable_mk).stronglyMeasurable
    fun x => f.norm_coe_le_norm _]
  refine integral_congr_ae ((hφ.quasiMeasurePreserving.ae_eq_comp (hX n).ae_eq_mk).mono fun ω hω => ?_)
  have h2 : X n (φ ω) = X' (φ ω) := hω
  simp only [h2]

end Factor

/-- The shift `x ↦ (i ↦ x (i + 1))` on two-sided sequences. -/
def shiftMap (S : Type*) (x : ℤ → S) : ℤ → S := fun i => x (i + 1)

theorem shiftMap_iterate {S : Type*} (n : ℕ) (x : ℤ → S) (i : ℤ) :
    (shiftMap S)^[n] x i = x (i + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, shiftMap]; push_cast; ring_nf

variable (S : Type*) [mS : MeasurableSpace S]

theorem measurable_shiftMap : Measurable (shiftMap S) :=
  measurable_pi_iff.2 fun i => measurable_pi_apply (i + 1)

/-- The σ-field of the past: the coordinates `x i` with `i ≤ 0`. -/
@[instance_reducible] def coordPastSigmaAlgebra : MeasurableSpace (ℤ → S) :=
  ⨆ i : Iic (0 : ℤ), mS.comap fun x => x i

theorem coordPastSigmaAlgebra_le : coordPastSigmaAlgebra S ≤ MeasurableSpace.pi :=
  iSup_le fun i => (measurable_pi_apply (i : ℤ)).comap_le

theorem measurable_coordPastSigmaAlgebra_apply {i : ℤ} (hi : i ≤ 0) :
    Measurable[coordPastSigmaAlgebra S] fun x : ℤ → S => x i :=
  Measurable.of_comap_le (le_iSup (fun i : Iic (0 : ℤ) => mS.comap fun x : ℤ → S => x i) ⟨i, hi⟩)

theorem coordPastSigmaAlgebra_le_comap_shiftMap : coordPastSigmaAlgebra S ≤ (coordPastSigmaAlgebra S).comap (shiftMap S) := by
  refine iSup_le fun i => Measurable.comap_le ?_
  have h : Measurable[(coordPastSigmaAlgebra S).comap (shiftMap S)]
      ((fun x : ℤ → S => x (i - 1)) ∘ shiftMap S) :=
    (measurable_coordPastSigmaAlgebra_apply S (by have := i.2; simp only [mem_Iic] at this; omega)).comp
      (comap_measurable _)
  simpa [Function.comp_def, shiftMap] using h

variable {S} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℤ → Ω → S}

/-- The path of a process. -/
def processPath (ξ : ℤ → Ω → S) (ω : Ω) : ℤ → S := fun i => ξ i ω

theorem measurable_processPath (hξ : ∀ i, Measurable (ξ i)) : Measurable (processPath ξ) :=
  measurable_pi_iff.2 hξ

/-- Conditional means given the invariant σ-field do not change on passing to an extension. -/
theorem condExp_invariants_factor {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {ν : Measure Ω₂}
    [IsProbabilityMeasure ν] {T : Ω → Ω} {T₂ : Ω₂ → Ω₂} (hT : MeasurePreserving T μ μ)
    (hT₂ : MeasurePreserving T₂ ν ν) {φ : Ω → Ω₂} (hφ : MeasurePreserving φ μ ν)
    (hc : ∀ ω, φ (T ω) = T₂ (φ ω)) {h : Ω₂ → ℝ} (hh : Integrable h ν) :
    μ[h ∘ φ | MeasurableSpace.invariants T] =ᵐ[μ] ν[h | MeasurableSpace.invariants T₂] ∘ φ := by
  have h1 := ae_tendsto_birkhoffAverage_condExp hT (hφ.integrable_comp_of_integrable hh)
  have h2 := hφ.quasiMeasurePreserving.ae (ae_tendsto_birkhoffAverage_condExp hT₂ hh)
  filter_upwards [h1, h2] with ω h1 h2
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  have hi : ∀ k, φ (T^[k] ω) = T₂^[k] (φ ω) := fun k => (Function.Semiconj.iterate_right hc k) ω
  simp [birkhoffAverage, birkhoffSum, hi]

/-- For `X = Ψ(ξ)` with `Ψ` commuting with the shift, the invariant σ-fields of `X` and of `ξ` give the
same conditional means of functions of `X`. -/
theorem condExp_invariants_process {R : Type*} [MeasurableSpace R] (hξ : ∀ i, Measurable (ξ i))
    (hstat : μ.map (processPath fun i => ξ (i + 1)) = μ.map (processPath ξ))
    {Ψ : (ℤ → S) → ℤ → R} (hΨ : Measurable Ψ) (hc : ∀ x, Ψ (shiftMap S x) = shiftMap R (Ψ x))
    {h : (ℤ → R) → ℝ} (hh : Integrable h ((μ.map (processPath ξ)).map Ψ)) :
    μ[fun ω => h (Ψ (processPath ξ ω)) | (MeasurableSpace.invariants (shiftMap S)).comap (processPath ξ)]
      =ᵐ[μ] μ[fun ω => h (Ψ (processPath ξ ω)) |
        (MeasurableSpace.invariants (shiftMap R)).comap fun ω => Ψ (processPath ξ ω)] := by
  have hp : MeasurePreserving (processPath ξ) μ (μ.map (processPath ξ)) :=
    ⟨measurable_processPath hξ, rfl⟩
  have hq : MeasurePreserving Ψ (μ.map (processPath ξ)) ((μ.map (processPath ξ)).map Ψ) := ⟨hΨ, rfl⟩
  have : IsProbabilityMeasure (μ.map (processPath ξ)) :=
    ⟨by rw [Measure.map_apply hp.measurable .univ]; simp⟩
  have : IsProbabilityMeasure ((μ.map (processPath ξ)).map Ψ) :=
    ⟨by rw [Measure.map_apply hΨ .univ]; simp⟩
  have hT : MeasurePreserving (shiftMap S) (μ.map (processPath ξ)) (μ.map (processPath ξ)) :=
    ⟨measurable_shiftMap S, by
      rw [Measure.map_map (measurable_shiftMap S) hp.measurable]; exact hstat⟩
  have hT₂ : MeasurePreserving (shiftMap R) ((μ.map (processPath ξ)).map Ψ)
      ((μ.map (processPath ξ)).map Ψ) := ⟨measurable_shiftMap R, by
    rw [Measure.map_map (measurable_shiftMap R) hΨ,
      show shiftMap R ∘ Ψ = Ψ ∘ shiftMap S from funext fun x => (hc x).symm,
      ← Measure.map_map hΨ (measurable_shiftMap S), hT.map_eq]⟩
  have h1 := condExp_comp_comap hp (MeasurableSpace.invariants_le (shiftMap S))
    (hq.integrable_comp_of_integrable hh)
  have h2 := condExp_comp_comap (hq.comp hp) (MeasurableSpace.invariants_le (shiftMap R)) hh
  have h3 := hp.quasiMeasurePreserving.ae_eq_comp (condExp_invariants_factor hT hT₂ hq hc hh)
  exact (h1.trans h3).trans h2.symm
/-- **Functional central limit theorem for functions of the past of a stationary process**, under the
Maxwell–Woodroofe condition. Let `ξ i`, `i ∈ ℤ`, be stationary, let `g` depend on the coordinates `i ≤ 0`,
and let `X j = g (ξ (· + j))`. If `X 0` is square-integrable and
`∑ n ^ (-3 / 2) ‖E[∑_{j < n} X j | ξ i, i ≤ 0]‖₂ < ∞`, then the interpolation of `∑_{j < n t} X j / √n`
converges stably, relative to the full σ-field of the probability space, to `t ↦ W (t Q)`. The random
variance `Q` is a shift-invariant function of the path of `ξ`, and the `L¹` limit of
`E[S n ^ 2 | I] / n`, where `I` is the invariant σ-field of the process. The invariant σ-field of the
process `X` gives the same conditional means of functions of the path of `X`
(`condExp_invariants_process`). -/
theorem exists_stableTendsto_of_stationary (hξ : ∀ i, Measurable (ξ i))
    (hstat : μ.map (processPath fun i => ξ (i + 1)) = μ.map (processPath ξ)) {g : (ℤ → S) → ℝ}
    (hg : StronglyMeasurable[coordPastSigmaAlgebra S] g) (hX : MemLp (fun ω => g (processPath ξ ω)) 2 μ)
    (hMW : ∑' n : ℕ, (n : ℝ≥0∞) ^ (-(3 / 2) : ℝ) * eLpNorm (μ[fun ω => ∑ j ∈ Finset.range n,
      g (processPath (fun i => ξ (i + j)) ω) | (coordPastSigmaAlgebra S).comap (processPath ξ)]) 2 μ ≠ ∞)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ∃ (q : (ℤ → S) → ℝ≥0) (hQm : Measurable fun ω => q (processPath ξ ω)),
      Measurable[MeasurableSpace.invariants (shiftMap S)] q ∧
      Integrable (fun ω => (q (processPath ξ ω) : ℝ)) μ ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => (n : ℝ)⁻¹ *
        μ[fun ω => (∑ j ∈ Finset.range n, g (processPath (fun i => ξ (i + j)) ω)) ^ 2 |
          (MeasurableSpace.invariants (shiftMap S)).comap (processPath ξ)] ω - q (processPath ξ ω)) 1 μ)
        atTop (𝓝 0) ∧
      StableTendsto μ (fun (n : ℕ) ω => interpolatedProcess (fun j => (√n)⁻¹ *
        g (processPath (fun i => ξ (i + j)) ω)) n (linearClock n)) atTop
        (timeChangeKernel P hWm hWc (measurable_scaleClock hQm) (continuous_scaleClock _)) := by
  have hpm := measurable_processPath hξ
  set ν := μ.map (processPath ξ) with hν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 inferInstance
  have hφ : MeasurePreserving (processPath ξ) μ ν := ⟨hpm, rfl⟩
  have hT : MeasurePreserving (shiftMap S) ν ν := by
    refine ⟨measurable_shiftMap S, ?_⟩
    rw [hν, Measure.map_map (measurable_shiftMap S) hpm]
    exact hstat
  have hgm := (hg.mono (coordPastSigmaAlgebra_le S)).aestronglyMeasurable (μ := ν)
  have hg2 : MemLp g 2 ν := (memLp_map_measure_iff hgm hpm.aemeasurable).2 hX
  have hshift : ∀ (j : ℕ) ω, (shiftMap S)^[j] (processPath ξ ω) = processPath (fun i => ξ (i + j)) ω :=
    fun j ω => funext fun i => shiftMap_iterate j _ i
  have hsum : ∀ n : ℕ, (fun ω => ∑ j ∈ Finset.range n, g (processPath (fun i => ξ (i + j)) ω)) =
      birkhoffSum (shiftMap S) g n ∘ processPath ξ := fun n => by
    funext ω
    simp only [birkhoffSum, Function.comp_apply, hshift]
  have hSi := fun n => integrable_birkhoffSum hT (hg2.integrable one_le_two) n
  have hΛ : maxwellWoodroofeNorm (coordPastSigmaAlgebra S) ν (shiftMap S) g ≠ ∞ := by
    refine maxwellWoodroofeNorm_ne_top hT (coordPastSigmaAlgebra_le S) (coordPastSigmaAlgebra_le_comap_shiftMap S)
      (hg2.integrable one_le_two) ?_
    convert hMW using 4 with n
    rw [hsum, eLpNorm_congr_ae (condExp_comp_comap hφ (coordPastSigmaAlgebra_le S) (hSi n)),
      eLpNorm_comp_measurePreserving (stronglyMeasurable_condExp.mono
        (coordPastSigmaAlgebra_le S)).aestronglyMeasurable hφ]
  obtain ⟨q, hqm, hqI, hqi, -, hqL, hq⟩ := exists_stableTendsto_of_maxwellWoodroofe hT (coordPastSigmaAlgebra_le S)
    (coordPastSigmaAlgebra_le_comap_shiftMap S) hg hg2 hΛ hW hWm hWc
  refine ⟨q, hqm.comp hpm, hqI, hφ.integrable_comp_of_integrable hqi, hqL.congr fun n => ?_, ?_⟩
  · have hI : MeasurableSpace.invariants (shiftMap S) ≤ MeasurableSpace.pi :=
      MeasurableSpace.invariants_le _
    refine (eLpNorm_comp_measurePreserving (((stronglyMeasurable_condExp.mono hI).const_mul _).sub
      hqm.coe_nnreal_real.stronglyMeasurable).aestronglyMeasurable hφ).symm.trans ?_
    refine eLpNorm_congr_ae ?_
    have h1 := condExp_comp_comap hφ hI (memLp_birkhoffSum hT hg2 n).integrable_sq
    have h2 : (fun ω => (∑ j ∈ Finset.range n, g (processPath (fun i => ξ (i + j)) ω)) ^ 2) =
        (fun x => birkhoffSum (shiftMap S) g n x ^ 2) ∘ processPath ξ := by
      funext ω
      exact congrArg (· ^ 2) (congrFun (hsum n) ω)
    rw [h2]
    filter_upwards [h1] with ω hω
    rw [hω]; rfl
  · have h1 := hq.comp_measurePreserving hφ (fun n => aemeasurable_birkhoffPath hT hgm n)
      (κ' := timeChangeKernel P hWm hWc (measurable_scaleClock (hqm.comp hpm)) (continuous_scaleClock _))
      (ae_of_all _ fun ω => rfl)
    simpa only [birkhoffPath, hshift] using h1

/-- **Functional central limit theorem for a stationary real process** `X i`, `i ∈ ℤ`, under the
condition of Maxwell and Woodroofe (2000), `∑ n ^ (-3 / 2) ‖E[∑_{j < n} X j | X i, i ≤ 0]‖₂ < ∞`. The
condition implies that the mean of `X 0` is zero. Ergodicity is not needed. -/
theorem exists_stableTendsto_of_stationary_real {X : ℤ → Ω → ℝ} (hXm : ∀ i, Measurable (X i))
    (hstat : μ.map (processPath fun i => X (i + 1)) = μ.map (processPath X)) (hX : MemLp (X 0) 2 μ)
    (hMW : ∑' n : ℕ, (n : ℝ≥0∞) ^ (-(3 / 2) : ℝ) * eLpNorm (μ[fun ω => ∑ j ∈ Finset.range n, X j ω |
      ⨆ i : Iic (0 : ℤ), MeasurableSpace.comap (X i) inferInstance]) 2 μ ≠ ∞)
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ∃ (q : (ℤ → ℝ) → ℝ≥0) (hQm : Measurable fun ω => q (processPath X ω)),
      Measurable[MeasurableSpace.invariants (shiftMap ℝ)] q ∧
      Integrable (fun ω => (q (processPath X ω) : ℝ)) μ ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => (n : ℝ)⁻¹ *
        μ[fun ω => (∑ j ∈ Finset.range n, X j ω) ^ 2 |
          (MeasurableSpace.invariants (shiftMap ℝ)).comap (processPath X)] ω - q (processPath X ω)) 1 μ)
        atTop (𝓝 0) ∧
      StableTendsto μ (fun (n : ℕ) ω => interpolatedProcess (fun j => (√n)⁻¹ * X j ω) n (linearClock n))
        atTop (timeChangeKernel P hWm hWc (measurable_scaleClock hQm) (continuous_scaleClock _)) := by
  have e : ∀ (j : ℕ) ω, processPath (fun i => X (i + j)) ω 0 = X j ω := fun j ω => by
    simp [processPath]
  have hpast : (coordPastSigmaAlgebra ℝ).comap (processPath X) =
      ⨆ i : Iic (0 : ℤ), MeasurableSpace.comap (X i) inferInstance := by
    simp only [coordPastSigmaAlgebra, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  have h := exists_stableTendsto_of_stationary hXm hstat (g := fun x => x 0)
    (measurable_coordPastSigmaAlgebra_apply ℝ le_rfl).stronglyMeasurable hX (by simpa only [e, hpast] using hMW)
    hW hWm hWc
  simpa only [e] using h

end MartingaleLimit
