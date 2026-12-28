/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.NearEpoch
import MartingaleLimit.Ergodic.Birkhoff

/-!
# Stationary sequences

Let `T` be a measure-preserving map of a probability space, `f` a square-integrable function, and
`X t = f ∘ T^[t]` for `t ≥ 0`. Under Hannan's condition, the kernel estimator converges in probability to a
long-run variance `V`, which is random when `T` is not ergodic: it is the `L¹` limit of the Bartlett sums of
the conditional autocovariances given the invariant σ-algebra.

A stationary process on another probability space is covered through its path: `T` is the shift on the space
of two-sided paths and `f` is a function of the path.

## Main results

* `tendsto_integral_norm_lagForm_stationary`: the ergodic theorem for sample autocovariances, in `L¹`.
* `exists_shortRange_of_stationary`: Hannan's condition implies `ShortRange`.
* `exists_isLongRunVariance`: the existence of `V`.
* `IsLongRunVariance.tendsto_integral_norm_sub`: the kernel estimator converges to `V` in `L¹`, and the variance
  of the normalized sums converges to the mean of `V`.
* `IsLongRunVariance.tendstoInProb_bandwidth_estimated_sub`: consistency with estimated scores and a
  data-dependent bandwidth. `exists_longRunVariance_of_hannan` collects these results.
* `IsLongRunVariance.ae_eq_const`: in the ergodic case `V` is a constant.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

/-! ### Conditional expectations along a measure-preserving map -/

theorem integral_comp_measurePreserving {Ω Ω' F : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : Ω → Ω'}
    (hφ : MeasurePreserving φ μ ν) {g : Ω' → F} (hg : AEStronglyMeasurable g ν) :
    ∫ ω, g (φ ω) ∂μ = ∫ ω, g ω ∂ν := by
  rw [← hφ.map_eq] at hg ⊢
  exact (integral_map hφ.aemeasurable hg).symm

theorem condExp_comp_comap_vector {Ω Ω' F : Type*} {mΩ : MeasurableSpace Ω} {m mΩ' : MeasurableSpace Ω'}
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    (hm : m ≤ mΩ') {g : Ω' → F} (hg : Integrable g ν) :
    μ[g ∘ φ | m.comap φ] =ᵐ[μ] ν[g | m] ∘ φ := by
  have hmc : m.comap φ ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hφ.measurable.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmc (hφ.integrable_comp_of_integrable hg)
    (fun _ _ _ => (hφ.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · obtain ⟨A, hA, rfl⟩ := hs
    have hAm := hm _ hA
    have key : ∀ {u : Ω' → F}, AEStronglyMeasurable u ν →
        ∫ ω in φ ⁻¹' A, (u ∘ φ) ω ∂μ = ∫ ω in A, u ω ∂ν := by
      intro u hu
      rw [← integral_indicator (hφ.measurable hAm), ← integral_indicator hAm,
        ← integral_comp_measurePreserving hφ (hu.indicator hAm)]
      rfl
    rw [key integrable_condExp.aestronglyMeasurable, key hg.aestronglyMeasurable, setIntegral_condExp hm hg hA]
  · exact (stronglyMeasurable_condExp.comp_measurable (comap_measurable φ)).aestronglyMeasurable

/-! ### The ergodic theorem for sample autocovariances -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

open MeasurableSpace (invariants)

/-- The ergodic theorem in `L¹` for vectors. -/
theorem tendsto_integral_norm_birkhoffAverage_sub [FiniteDimensional ℝ G] (hT : MeasurePreserving T μ μ)
    {g : Ω → G} (hg : Integrable g μ) :
    Tendsto (fun n : ℕ => ∫ ω, ‖birkhoffAverage ℝ T g n ω - (μ[g | invariants T]) ω‖ ∂μ) atTop (𝓝 0) := by
  let b := stdOrthonormalBasis ℝ G
  have hi : ∀ n, Integrable (birkhoffAverage ℝ T g n) μ := fun n =>
    MartingaleLimit.integrable_birkhoffAverage hT hg n
  have h1 : ∀ i, Tendsto (fun n : ℕ => ∫ ω, |⟪b i, birkhoffAverage ℝ T g n ω - (μ[g | invariants T]) ω⟫_ℝ| ∂μ)
      atTop (𝓝 0) := by
    intro i
    generalize b i = e
    have hge : Integrable (fun ω => ⟪e, g ω⟫_ℝ) μ := hg.const_inner e
    have h2 := MartingaleLimit.tendsto_eLpNorm_birkhoffAverage_sub_condExp hT le_rfl ENNReal.one_ne_top
      (memLp_one_iff_integrable.2 hge)
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    rw [ENNReal.toReal_zero] at h3
    refine h3.congr fun n => ?_
    have h4 : Integrable (birkhoffAverage ℝ T (fun ω => ⟪e, g ω⟫_ℝ) n -
        μ[fun ω => ⟪e, g ω⟫_ℝ | invariants T]) μ :=
      (MartingaleLimit.integrable_birkhoffAverage hT hge n).sub integrable_condExp
    have h5 : (eLpNorm (birkhoffAverage ℝ T (fun ω => ⟪e, g ω⟫_ℝ) n -
        μ[fun ω => ⟪e, g ω⟫_ℝ | invariants T]) 1 μ).toReal = ∫ ω, ‖(birkhoffAverage ℝ T
          (fun ω => ⟪e, g ω⟫_ℝ) n - μ[fun ω => ⟪e, g ω⟫_ℝ | invariants T]) ω‖ ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm h4.aestronglyMeasurable,
        integral_norm_eq_lintegral_eNorm h4.aestronglyMeasurable]
    rw [Function.comp, h5]
    refine integral_congr_ae ?_
    filter_upwards [(innerSL ℝ e).comp_condExp_comm hg (m := invariants T)] with ω hω
    have h6 : ⟪e, (μ[g | invariants T]) ω⟫_ℝ = (μ[fun ω => ⟪e, g ω⟫_ℝ | invariants T]) ω := hω
    rw [Pi.sub_apply, Real.norm_eq_abs, inner_sub_right, h6]
    congr 2
    simp [birkhoffAverage, birkhoffSum, inner_smul_right, inner_sum]
  have h2 : Tendsto (fun n : ℕ => ∑ i, ∫ ω, |⟪b i, birkhoffAverage ℝ T g n ω -
      (μ[g | invariants T]) ω⟫_ℝ| ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => h1 i
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) h2
  have hu : Integrable (fun ω => birkhoffAverage ℝ T g n ω - (μ[g | invariants T]) ω) μ :=
    (hi n).sub integrable_condExp
  have hj : ∀ i ∈ Finset.univ, Integrable (fun ω => |⟪b i, birkhoffAverage ℝ T g n ω -
      (μ[g | invariants T]) ω⟫_ℝ|) μ := fun i _ => (hu.const_inner (b i)).abs
  rw [← integral_finsetSum _ hj]
  exact integral_mono hu.norm (integrable_finsetSum _ hj) fun ω => norm_le_sum_abs_inner b _

/-- The product whose averages along `T` are the sample autocovariances at lag `h`. -/
def lagProduct (T : Ω → Ω) (B : E →L[ℝ] E →L[ℝ] G) (f : Ω → E) (h : ℤ) (ω : Ω) : G :=
  if 0 ≤ h then B (f ω) (f (T^[h.natAbs] ω)) else B (f (T^[h.natAbs] ω)) (f ω)

theorem memLp_comp_iterate (hT : MeasurePreserving T μ μ) {f : Ω → E} (hf : MemLp f 2 μ) (j : ℕ) :
    MemLp (fun ω => f (T^[j] ω)) 2 μ := hf.comp_measurePreserving (hT.iterate j)

theorem integrable_lagProduct (hT : MeasurePreserving T μ μ) (B : E →L[ℝ] E →L[ℝ] G) {f : Ω → E}
    (hf : MemLp f 2 μ) (h : ℤ) : Integrable (lagProduct T B f h) μ := by
  unfold lagProduct
  split_ifs
  · exact integrable_bilin B hf (memLp_comp_iterate hT hf _)
  · exact integrable_bilin B (memLp_comp_iterate hT hf _) hf

/-- The rows of the normalized array: `n ^ (-1/2) • X t`. -/
noncomputable def normalizedRow (X : ℤ → Ω → E) (n : ℕ) (t : ℤ) (ω : Ω) : E := (√(n : ℝ))⁻¹ • X t ω

theorem lagForm_normalizedRow {X : ℤ → Ω → E} {f : Ω → E} (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (n : ℕ)
    (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G) (ω : Ω) :
    lagForm (Finset.Ico 0 (n : ℤ)) h B (fun t => normalizedRow X n t ω) =
      (n : ℝ)⁻¹ • birkhoffSum T (lagProduct T B f h) (n - h.natAbs) ω := by
  have hs : (√(n : ℝ))⁻¹ * (√(n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [lagForm_eq_sum_filter, birkhoffSum, Finset.smul_sum]
  rcases le_total 0 h with h0 | h0
  · refine Finset.sum_nbij' (fun t => t.toNat) (fun u => (u : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hu ⊢; omega
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_Ico] at ht; omega
    · intro u _; simp
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht
      obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht.1.1
      have e : (u : ℤ) + h = ((h.natAbs + u : ℕ) : ℤ) := by omega
      simp only [normalizedRow, map_smul, _root_.smul_apply, smul_smul, hs, Int.toNat_natCast]
      rw [e, hX, hX, lagProduct, ite_eq_left h0, Function.iterate_add_apply]
  · refine Finset.sum_nbij' (fun t => (t + h).toNat) (fun u => (u : ℤ) - h) ?_ ?_ ?_ ?_ ?_
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at ht ⊢; omega
    · intro u hu; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hu ⊢; omega
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_Ico] at ht; omega
    · intro u _; simp
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_Ico] at ht
      obtain ⟨u, hu⟩ := Int.eq_ofNat_of_zero_le ht.2.1
      have e : t = ((h.natAbs + u : ℕ) : ℤ) := by omega
      simp only [normalizedRow, map_smul, _root_.smul_apply, smul_smul, hs, hu, Int.toNat_natCast]
      rw [e, hX, hX, lagProduct]
      rcases h0.eq_or_lt with rfl | h1
      · simp
      · rw [ite_eq_right (not_le.2 h1), Function.iterate_add_apply]

/-- **The ergodic theorem for sample autocovariances**, in `L¹`, without ergodicity. -/
theorem tendsto_integral_norm_lagForm_stationary [FiniteDimensional ℝ G] (hT : MeasurePreserving T μ μ)
    {X : ℤ → Ω → E} {f : Ω → E} (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ) (h : ℤ)
    (B : E →L[ℝ] E →L[ℝ] G) :
    Tendsto (fun n : ℕ => ∫ ω, ‖lagForm (Finset.Ico 0 (n : ℤ)) h B (fun t => normalizedRow X n t ω) -
      (μ[lagProduct T B f h | invariants T]) ω‖ ∂μ) atTop (𝓝 0) := by
  set g := lagProduct T B f h
  have hg : Integrable g μ := integrable_lagProduct hT B hf h
  set q := h.natAbs
  have h1 := (tendsto_integral_norm_birkhoffAverage_sub hT hg).comp (tendsto_sub_atTop_nat q)
  have h2 : Tendsto (fun n : ℕ => (q : ℝ) / n * ∫ ω, ‖(μ[g | invariants T]) ω‖ ∂μ) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).mul_const (∫ ω, ‖(μ[g | invariants T]) ω‖ ∂μ)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (.of_forall fun n => integral_nonneg fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop q] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le q).trans_lt hn
  have hm0 : ((n - q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hn).ne'
  have hcast : ((n - q : ℕ) : ℝ) = n - q := Nat.cast_sub hn.le
  have i1 : Integrable (fun ω => ‖birkhoffAverage ℝ T g (n - q) ω - (μ[g | invariants T]) ω‖) μ :=
    ((MartingaleLimit.integrable_birkhoffAverage hT hg _).sub integrable_condExp).norm
  have i2 : Integrable (fun ω => (q : ℝ) / n * ‖(μ[g | invariants T]) ω‖) μ :=
    integrable_condExp.norm.const_mul _
  simp only [Function.comp]
  rw [← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (i1.add i2) (.of_forall fun ω => ?_)
  beta_reduce
  rw [lagForm_normalizedRow hX]
  have e : (n : ℝ)⁻¹ • birkhoffSum T g (n - q) ω - (μ[g | invariants T]) ω =
      (((n - q : ℕ) : ℝ) / n) • (birkhoffAverage ℝ T g (n - q) ω - (μ[g | invariants T]) ω) -
        ((q : ℝ) / n) • (μ[g | invariants T]) ω := by
    have e1 : birkhoffSum T g (n - q) ω = ((n - q : ℕ) : ℝ) • birkhoffAverage ℝ T g (n - q) ω := by
      rw [birkhoffAverage, smul_smul, mul_inv_cancel₀ hm0, one_smul]
    have e2 : (μ[g | invariants T]) ω = (((n - q : ℕ) : ℝ) / n) • (μ[g | invariants T]) ω +
        ((q : ℝ) / n) • (μ[g | invariants T]) ω := by
      rw [← add_smul, ← add_div, hcast, sub_add_cancel, div_self hn0.ne', one_smul]
    rw [e1, smul_smul, inv_mul_eq_div, smul_sub]
    nth_rewrite 1 [e2]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hn0).2 ?_)
    exact_mod_cast Nat.sub_le n q
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]

/-! ### Random limits in `L¹` -/

/-- The Bartlett sum with `M` lags of a family of autocovariances. -/
noncomputable def bartlettSum (Γ : ℤ → Ω → G) (M : ℕ) (ω : Ω) : G :=
  ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • Γ h ω

omit [IsProbabilityMeasure μ] in
theorem integrable_bartlettSum {Γ : ℤ → Ω → G} (hΓ : ∀ h, Integrable (Γ h) μ) (M : ℕ) :
    Integrable (bartlettSum Γ M) μ := integrable_finsetSum _ fun h _ => (hΓ h).smul _

section L1

variable {ι : Type*} {l : Filter ι} {I : ι → Finset ℤ} {c : ι → ℤ → ℝ} {Y : ι → ℤ → Ω → E}
  [CompleteSpace G]

/-- If the sample autocovariances converge in `L¹`, then the estimator and the target are eventually close to
the Bartlett sums of the limits. -/
theorem ShortRange.exists_bartlettSum_approx (hY : ShortRange l (fun _ => μ) I c Y)
    (B : E →L[ℝ] E →L[ℝ] G) {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C)
    {Γ : ℤ → Ω → G} (hΓi : ∀ h, Integrable (Γ h) μ)
    (hΓ : ∀ h, Tendsto (fun n => ∫ ω, ‖lagForm (I n) h B (fun t => Y n t ω) - Γ h ω‖ ∂μ) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ᶠ n in l,
      ∫ ω, ‖weightedForm (I n) (w n) B (fun t => Y n t ω) (fun t => Y n t ω) - bartlettSum Γ M ω‖ ∂μ ≤ ε ∧
      ‖∫ ω, bartlettSum Γ M ω ∂μ - rowSumCovariance μ (I n) B (Y n)‖ ≤ ε := by
  have hε2 := half_pos hε
  obtain ⟨M₀, hM₀, H⟩ := hY.exists_bartlett_approx B hC hw hε2
  refine ⟨M₀, fun M hM => ?_⟩
  have hMpos := hM₀.trans_le hM
  have hsum : Tendsto (fun n => ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h *
      ∫ ω, ‖lagForm (I n) h B (fun t => Y n t ω) - Γ h ω‖ ∂μ) l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Ioo (-M : ℤ) M) fun h _ => (hΓ h).const_mul (bartlett M h)
  filter_upwards [H M hM, hsum.eventually (gt_mem_nhds hε2)] with n h1 h2
  have hm := hY.memLp n
  have i0 := integrable_weightedForm (w n) B hm hm
  have iM := integrable_weightedForm (fun t s => bartlett M (s - t)) B hm hm
  have iG := integrable_bartlettSum hΓi M
  have iL : ∀ h ∈ Finset.Ioo (-M : ℤ) M, Integrable (fun ω => bartlett M h •
      (lagForm (I n) h B (fun t => Y n t ω) - Γ h ω)) μ := fun h _ =>
    ((integrable_lagForm h B hm).sub (hΓi h)).smul _
  have k3 := integral_norm_sum_le (Finset.Ioo (-M : ℤ) M) iL
  simp only [norm_smul, integral_const_mul, Real.norm_of_nonneg (bartlett_nonneg _ _)] at k3
  have e : ∀ ω, ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • (lagForm (I n) h B (fun t => Y n t ω) - Γ h ω) =
      weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => Y n t ω) (fun t => Y n t ω) -
        bartlettSum Γ M ω := by
    intro ω
    rw [weightedForm_eq_sum_lagForm (I n) (fun h hh => bartlett_eq_zero hMpos hh) B, bartlettSum]
    simp only [smul_sub, Finset.sum_sub_distrib]
  simp_rw [e] at k3
  constructor
  · have k1 := integral_norm_add_le (i0.sub iM) (iM.sub iG)
    simp only [Pi.sub_apply, sub_add_sub_cancel] at k1
    linarith [h1.1]
  · have k1 := norm_integral_le_integral_norm (μ := μ) fun ω => weightedForm (I n)
      (fun t s => bartlett M (s - t)) B (fun t => Y n t ω) (fun t => Y n t ω) - bartlettSum Γ M ω
    rw [integral_sub iM iG, norm_sub_rev] at k1
    have k2 := norm_sub_le_norm_sub_add_norm_sub (∫ ω, bartlettSum Γ M ω ∂μ) (∫ ω, weightedForm (I n)
      (fun t s => bartlett M (s - t)) B (fun t => Y n t ω) (fun t => Y n t ω) ∂μ) (rowSumCovariance μ (I n) B (Y n))
    have := h1.2
    rw [rowSumCovariance] at k2 ⊢
    linarith

/-- The Bartlett sums of the limits of the sample autocovariances converge in `L¹`. -/
theorem ShortRange.exists_tendsto_bartlettSum [l.NeBot] (hY : ShortRange l (fun _ => μ) I c Y)
    (B : E →L[ℝ] E →L[ℝ] G) {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C)
    {Γ : ℤ → Ω → G} (hΓi : ∀ h, Integrable (Γ h) μ)
    (hΓ : ∀ h, Tendsto (fun n => ∫ ω, ‖lagForm (I n) h B (fun t => Y n t ω) - Γ h ω‖ ∂μ) l (𝓝 0)) :
    ∃ V : Ω → G, Integrable V μ ∧
      Tendsto (fun M => ∫ ω, ‖bartlettSum Γ M ω - V ω‖ ∂μ) atTop (𝓝 0) := by
  have hi := integrable_bartlettSum hΓi
  have hdist : ∀ (u v : Ω → G) (hu : Integrable u μ) (hv : Integrable v μ),
      dist (hu.toL1 u) (hv.toL1 v) = ∫ ω, ‖u ω - v ω‖ ∂μ := by
    intro u v hu hv
    rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]
    rfl
  have hc : CauchySeq fun M => (hi M).toL1 (bartlettSum Γ M) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨M₀, H⟩ := hY.exists_bartlettSum_approx B hC hw hΓi hΓ (ε := ε / 3) (by positivity)
    refine ⟨M₀, fun M hM M' hM' => ?_⟩
    rw [hdist]
    obtain ⟨n, h1, h2⟩ := ((H M hM).and (H M' hM')).exists
    have hm := hY.memLp n
    have i0 := integrable_weightedForm (w n) B hm hm
    have k := integral_norm_add_le ((hi M).sub i0) (i0.sub (hi M'))
    simp only [Pi.sub_apply, sub_add_sub_cancel] at k
    simp_rw [norm_sub_rev (bartlettSum Γ M _)  (weightedForm _ _ _ _ _)] at k
    linarith [h1.1, h2.1]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨v, L1.integrable_coeFn v, ?_⟩
  refine (tendsto_iff_dist_tendsto_zero.1 hv).congr fun M => ?_
  rw [← hdist _ _ (hi M) (L1.integrable_coeFn v), Integrable.toL1_coeFn]

/-- **Consistency in `L¹` with a random limit**, and convergence of the target to the mean of the limit. -/
theorem ShortRange.tendsto_integral_norm_sub_limit (hY : ShortRange l (fun _ => μ) I c Y)
    (B : E →L[ℝ] E →L[ℝ] G) {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C)
    {Γ : ℤ → Ω → G} (hΓi : ∀ h, Integrable (Γ h) μ)
    (hΓ : ∀ h, Tendsto (fun n => ∫ ω, ‖lagForm (I n) h B (fun t => Y n t ω) - Γ h ω‖ ∂μ) l (𝓝 0))
    {V : Ω → G} (hVi : Integrable V μ)
    (hV : Tendsto (fun M => ∫ ω, ‖bartlettSum Γ M ω - V ω‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖weightedForm (I n) (w n) B (fun t => Y n t ω) (fun t => Y n t ω) - V ω‖ ∂μ)
      l (𝓝 0) ∧ Tendsto (fun n => rowSumCovariance μ (I n) B (Y n)) l (𝓝 (∫ ω, V ω ∂μ)) := by
  have hi := integrable_bartlettSum hΓi
  have key : ∀ ε > 0, ∀ᶠ n in l,
      ∫ ω, ‖weightedForm (I n) (w n) B (fun t => Y n t ω) (fun t => Y n t ω) - V ω‖ ∂μ < ε ∧
        ‖rowSumCovariance μ (I n) B (Y n) - ∫ ω, V ω ∂μ‖ < ε := by
    intro ε hε
    obtain ⟨M₀, H⟩ := hY.exists_bartlettSum_approx B hC hw hΓi hΓ (ε := ε / 3) (by positivity)
    obtain ⟨M, hM, h1⟩ := ((eventually_ge_atTop M₀).and
      (hV.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity)))).exists
    filter_upwards [H M hM] with n hn
    have hm := hY.memLp n
    have i0 := integrable_weightedForm (w n) B hm hm
    constructor
    · have k := integral_norm_add_le (i0.sub (hi M)) ((hi M).sub hVi)
      simp only [Pi.sub_apply, sub_add_sub_cancel] at k
      linarith [hn.1]
    · have k1 := norm_integral_le_integral_norm (μ := μ) fun ω => bartlettSum Γ M ω - V ω
      rw [integral_sub (hi M) hVi] at k1
      have k2 := norm_sub_le_norm_sub_add_norm_sub (rowSumCovariance μ (I n) B (Y n)) (∫ ω, bartlettSum Γ M ω ∂μ)
        (∫ ω, V ω ∂μ)
      have k3 := hn.2
      rw [norm_sub_rev] at k3
      linarith
  refine ⟨Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n hn => ?_,
    Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun n hn => ?_⟩
  · rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]; exact hn.1
  · rw [dist_eq_norm]; exact hn.2

end L1

/-! ### Hannan's condition for a stationary sequence -/

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem exists_setIntegral_sq_le {f : Ω → E} (hf : MemLp f 2 μ) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∫ ω in {ω | (K : ℝ) < ‖f ω‖}, ‖f ω‖ ^ 2 ∂μ ≤ η := by
  have hm : ∀ K : ℕ, NullMeasurableSet {ω | (K : ℝ) < ‖f ω‖} μ := fun K =>
    nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
  have h : Tendsto (fun K : ℕ => ∫ ω, {ω | (K : ℝ) < ‖f ω‖}.indicator (fun ω => ‖f ω‖ ^ 2) ω ∂μ) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖f ω‖ ^ 2)
      (fun K => hf.norm.integrable_sq.aestronglyMeasurable.indicator₀ (hm K)) hf.norm.integrable_sq
      (fun K => .of_forall fun ω => ?_) (.of_forall fun ω => ?_)
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
    · obtain ⟨K₀, hK₀⟩ := exists_nat_ge ‖f ω‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop K₀] with K hK
      exact (Set.indicator_of_notMem (not_lt.2 (hK₀.trans (Nat.cast_le.2 hK))) _).symm
  rw [integral_zero] at h
  obtain ⟨K, hK⟩ := (h.eventually (ge_mem_nhds hη)).exists
  exact ⟨K, by rwa [integral_indicator₀ (hm K)] at hK⟩

theorem filtration_add_nat {ℱ : Filtration ℤ mΩ} (hℱ : ∀ t, ℱ (t + 1) = (ℱ t).comap T) (j : ℤ) (n : ℕ) :
    ℱ (n + j) = (ℱ j).comap T^[n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ) + j = (n + j) + 1 by push_cast; ring, hℱ, ih, MeasurableSpace.comap_comp,
      Function.iterate_succ]

theorem inv_sqrt_sq (n : ℕ) : ((√(n : ℝ))⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- **Hannan's condition for a stationary sequence** `X t = f ∘ T^[t]`. The filtration moves along with `T`,
the variable `f` is a limit in `L²` of its projections, with nothing left in the remote past, and the `L²` norms
of the increments of its projections are summable. -/
theorem exists_shortRange_of_stationary (hT : MeasurePreserving T μ μ) {X : ℤ → Ω → E} {f : Ω → E}
    (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ) {ℱ : Filtration ℤ mΩ}
    (hℱ : ∀ t, ℱ (t + 1) = (ℱ t).comap T)
    (hfut : Tendsto (fun m : ℕ => ∫ ω, ‖f ω - (μ[f | ℱ m]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hpast : Tendsto (fun m : ℕ => ∫ ω, ‖(μ[f | ℱ (-m)]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    {δ : ℤ → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hδ : Summable δ)
    (hproj : ∀ j, ∫ ω, ‖(μ[f | ℱ j]) ω - (μ[f | ℱ (j - 1)]) ω‖ ^ 2 ∂μ ≤ δ j ^ 2) :
    ∃ A, 1 ≤ A ∧ ShortRangeWith atTop (fun _ : ℕ => μ) (fun _ => ℱ) (fun n => Finset.Ico 0 (n : ℤ))
      (fun n _ => A * (√(n : ℝ))⁻¹) (normalizedRow X) := by
  have hfi : Integrable f μ := hf.integrable one_le_two
  have hXf : ∀ t : ℕ, X t = f ∘ T^[t] := fun t => funext (hX t)
  have hce : ∀ (t : ℕ) (j : ℤ), μ[X t | ℱ (t + j)] =ᵐ[μ] (μ[f | ℱ j]) ∘ T^[t] := fun t j => by
    rw [hXf, filtration_add_nat hℱ]
    exact condExp_comp_comap_vector (hT.iterate t) (ℱ.le j) hfi
  have hco : ∀ (t : ℕ) {g : Ω → ℝ}, AEStronglyMeasurable g μ → ∫ ω, g (T^[t] ω) ∂μ = ∫ ω, g ω ∂μ :=
    fun t g hg => integral_comp_measurePreserving (hT.iterate t) hg
  have hrow : ∀ (n : ℕ) (t : ℤ) (m : MeasurableSpace Ω), μ[normalizedRow X n t | m] =ᵐ[μ]
      fun ω => (√(n : ℝ))⁻¹ • (μ[X t | m]) ω := fun n t m => condExp_smul _ _ _
  have hm2 : ∀ j, AEStronglyMeasurable (μ[f | ℱ j]) μ := fun j => integrable_condExp.aestronglyMeasurable
  refine exists_shortRange_of_summable (ℱ := fun _ => ℱ) hδ0 hδ (S := 1) (fun n _ => by positivity) ?_ ?_ ?_
    ?_ ?_ ?_
  · intro n
    simp only [inv_sqrt_sq, Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
    exact mul_inv_le_one
  · intro n t ht
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 ht).1
    refine MemLp.const_smul ?_ (√(n : ℝ))⁻¹
    have := memLp_comp_iterate hT hf u
    rwa [← funext (hX u)] at this
  · intro η hη
    obtain ⟨K, hK⟩ := exists_setIntegral_sq_le hf hη
    refine ⟨K, (eventually_gt_atTop 0).mono fun n hn => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : 0 < (√(n : ℝ))⁻¹ := by positivity
    have h1 : ∀ t ∈ Finset.Ico 0 (n : ℤ), ∫ ω in {ω | K * (√(n : ℝ))⁻¹ < ‖normalizedRow X n t ω‖},
        ‖normalizedRow X n t ω‖ ^ 2 ∂μ ≤ (n : ℝ)⁻¹ * η := by
      intro t ht
      obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 ht).1
      have e1 : ∀ ω, ‖normalizedRow X n u ω‖ = (√(n : ℝ))⁻¹ * ‖f (T^[u] ω)‖ := fun ω => by
        rw [normalizedRow, hX, norm_smul, Real.norm_of_nonneg hs.le]
      simp_rw [e1, mul_pow, inv_sqrt_sq, mul_comm (K : ℝ), mul_lt_mul_iff_right₀ hs]
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hN : NullMeasurableSet {ω | (K : ℝ) < ‖f ω‖} μ :=
        nullMeasurableSet_lt aemeasurable_const hf.aestronglyMeasurable.norm.aemeasurable
      have e2 := hco u ((hf.norm.integrable_sq.aestronglyMeasurable).indicator₀ hN)
      rw [integral_indicator₀ hN] at e2
      have hN' : NullMeasurableSet {ω | (K : ℝ) < ‖f (T^[u] ω)‖} μ :=
        hN.preimage (hT.iterate u).quasiMeasurePreserving
      rw [← e2] at hK
      rw [← integral_indicator₀ hN']
      exact hK
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Int.card_Ico, sub_zero, Int.toNat_natCast, nsmul_eq_mul]
    rw [mul_inv_cancel_left₀ hn0.ne']
  · intro n t ht
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 ht).1
    have h := hfut.const_mul (n : ℝ)⁻¹
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    rw [← integral_const_mul, ← hco u (g := fun ω => (n : ℝ)⁻¹ * ‖f ω - (μ[f | ℱ m]) ω‖ ^ 2)
      (((hf.aestronglyMeasurable.sub (hm2 m)).norm.pow 2).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hrow n u (ℱ (u + m)), hce u m] with ω h1 h2
    rw [h1, h2]
    simp only [normalizedRow, hX, Function.comp, ← smul_sub, norm_smul, mul_pow, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_sqrt_sq]
  · intro n t ht
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 ht).1
    have h := hpast.const_mul (n : ℝ)⁻¹
    rw [mul_zero] at h
    refine h.congr fun m => ?_
    rw [← integral_const_mul, ← hco u (g := fun ω => (n : ℝ)⁻¹ * ‖(μ[f | ℱ (-m)]) ω‖ ^ 2)
      (((hm2 (-m)).norm.pow 2).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hrow n u (ℱ (u - m)), hce u (-m)] with ω h1 h2
    rw [h1, sub_eq_add_neg, h2]
    simp only [Function.comp, norm_smul, mul_pow, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_sqrt_sq]
  · intro n t ht j
    obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le (Finset.mem_Ico.1 ht).1
    rw [mul_pow, inv_sqrt_sq, mul_comm]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hproj j) (by positivity))
    rw [← integral_const_mul, ← hco u
      (g := fun ω => (n : ℝ)⁻¹ * ‖(μ[f | ℱ j]) ω - (μ[f | ℱ (j - 1)]) ω‖ ^ 2)
      ((((hm2 j).sub (hm2 (j - 1))).norm.pow 2).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [hrow n u (ℱ (u + j)), hrow n u (ℱ (u + j - 1)), hce u j, hce u (j - 1)]
      with ω h1 h2 h3 h4
    rw [← add_sub_assoc] at h4
    rw [innovationProj, h1, h2, h3, h4]
    simp only [Function.comp, ← smul_sub, norm_smul, mul_pow, norm_inv,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_sqrt_sq]

/-! ### The long-run variance of a stationary sequence -/

/-- `V` is the long-run variance of the stationary sequence `f ∘ T^[t]` given the invariant σ-algebra: the
limit in `L¹` of the Bartlett sums of the conditional autocovariances. -/
structure IsLongRunVariance (T : Ω → Ω) (μ : Measure Ω) (B : E →L[ℝ] E →L[ℝ] G) (f : Ω → E) (V : Ω → G) :
    Prop where
  stronglyMeasurable : StronglyMeasurable[invariants T] V
  integrable : Integrable V μ
  tendsto : Tendsto (fun M => ∫ ω, ‖bartlettSum (fun h => μ[lagProduct T B f h | invariants T]) M ω - V ω‖ ∂μ)
    atTop (𝓝 0)

section Main

variable [FiniteDimensional ℝ G] {X : ℤ → Ω → E} {f : Ω → E}

/-- The rows of a stationary sequence satisfy the conditions of the kernel theorems when `γ n / n → 0`. -/
theorem tendsto_bandwidth_inv {γ : ℕ → ℝ} (hγn : Tendsto (fun n => γ n / n) atTop (𝓝 0)) (A : ℝ) :
    Tendsto (fun n : ℕ => γ n * (A ^ 2 * (n : ℝ)⁻¹)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv, mul_left_comm] using hγn.const_mul (A ^ 2)

/-- **The long-run variance exists** under Hannan's condition, or under any other condition that gives
`ShortRange`. -/
theorem exists_isLongRunVariance (hT : MeasurePreserving T μ μ) (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω))
    (hf : MemLp f 2 μ) {A : ℝ} (hSR : ShortRange atTop (fun _ : ℕ => μ) (fun n => Finset.Ico 0 (n : ℤ))
      (fun n _ => A * (√(n : ℝ))⁻¹) (normalizedRow X)) (B : E →L[ℝ] E →L[ℝ] G) :
    ∃ V, IsLongRunVariance T μ B f V := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  obtain ⟨S, -, hS⟩ := hSR.exists_sum_le
  have hγ : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hγn : Tendsto (fun n : ℕ => √(n : ℝ) / n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hγ).congr fun n => ?_
    rw [Function.comp, Real.sqrt_div_self', one_div]
  have hw := isRegularLagWindow_bartlett.isLagWindow.admissibleWeights (I := fun n : ℕ => Finset.Ico 0 (n : ℤ))
    (l := atTop) hS (.of_forall fun n t _ => (by rw [mul_pow, inv_sqrt_sq])) hγ (tendsto_bandwidth_inv hγn A)
  have hΓi : ∀ h, Integrable (μ[lagProduct T B f h | invariants T]) μ := fun h => integrable_condExp
  obtain ⟨V, hVi, hV⟩ := hSR.exists_tendsto_bartlettSum B (integral_nonneg fun _ => abs_nonneg _) hw hΓi
    fun h => tendsto_integral_norm_lagForm_stationary hT hX hf h B
  have hle := MeasurableSpace.invariants_le T
  have hi := integrable_bartlettSum hΓi
  refine ⟨μ[V | invariants T], stronglyMeasurable_condExp, integrable_condExp, ?_⟩
  refine squeeze_zero (fun M => integral_nonneg fun _ => norm_nonneg _) (fun M => ?_) hV
  have hsm : StronglyMeasurable[invariants T] (bartlettSum (fun h => μ[lagProduct T B f h | invariants T]) M) :=
    Finset.stronglyMeasurable_fun_sum _ fun h _ => stronglyMeasurable_condExp.const_smul _
  have h1 := condExp_sub (m := invariants T) (hi M) hVi
  rw [condExp_of_stronglyMeasurable hle hsm (hi M)] at h1
  have h2 := integral_norm_condExp_le (m := invariants T)
    (bartlettSum (fun h => μ[lagProduct T B f h | invariants T]) M - V) (μ := μ)
  refine le_trans (le_of_eq (integral_congr_ae ?_)) h2
  filter_upwards [h1] with ω h3
  rw [h3]; rfl

variable {V : Ω → G} {k ψ : ℝ → ℝ} {γ : ℕ → ℝ} {A : ℝ}

/-- **Consistency for a stationary sequence, in `L¹`, without ergodicity**, and convergence of the variance of
the normalized sums to the mean of `V`. -/
theorem IsLongRunVariance.tendsto_integral_norm_sub {B : E →L[ℝ] E →L[ℝ] G}
    (hV : IsLongRunVariance T μ B f V)
    (hT : MeasurePreserving T μ μ) (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ)
    (hSR : ShortRange atTop (fun _ : ℕ => μ) (fun n => Finset.Ico 0 (n : ℤ))
      (fun n _ => A * (√(n : ℝ))⁻¹) (normalizedRow X)) (hk : IsLagWindow k ψ)
    (hγ : Tendsto γ atTop atTop) (hγn : Tendsto (fun n => γ n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ∫ ω, ‖kernelEstimator k (Finset.Ico 0 (n : ℤ)) B (γ n)
        (fun t => normalizedRow X n t ω) - V ω‖ ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => rowSumCovariance μ (Finset.Ico 0 (n : ℤ)) B (normalizedRow X n)) atTop
        (𝓝 (∫ ω, V ω ∂μ)) := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  obtain ⟨S, -, hS⟩ := hSR.exists_sum_le
  have hw := hk.admissibleWeights (I := fun n : ℕ => Finset.Ico 0 (n : ℤ))
    (l := atTop) hS (.of_forall fun n t _ => (by rw [mul_pow, inv_sqrt_sq])) hγ (tendsto_bandwidth_inv hγn A)
  exact hSR.tendsto_integral_norm_sub_limit B (integral_nonneg fun _ => abs_nonneg _) hw
    (fun h => integrable_condExp) (fun h => tendsto_integral_norm_lagForm_stationary hT hX hf h B)
    hV.integrable hV.tendsto

/-- **Consistency for a stationary sequence, without ergodicity**, with estimated scores and a data-dependent
bandwidth. The scores `X'` need only satisfy `∑ₜ ‖X' t - X t‖² = O_p(1)`, which holds for scores that are
Lipschitz in a parameter estimated at the rate `n ^ (-1/2)`. -/
theorem IsLongRunVariance.tendstoInProb_bandwidth_estimated_sub {B : E →L[ℝ] E →L[ℝ] G}
    (hV : IsLongRunVariance T μ B f V)
    (hT : MeasurePreserving T μ μ) (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ)
    (hSR : ShortRange atTop (fun _ : ℕ => μ) (fun n => Finset.Ico 0 (n : ℤ))
      (fun n _ => A * (√(n : ℝ))⁻¹) (normalizedRow X)) (hk : IsRegularLagWindow k ψ)
    (hγ : Tendsto γ atTop atTop) (hγn : Tendsto (fun n => γ n / n) atTop (𝓝 0))
    {X' : ℕ → ℤ → Ω → E} (hR : BoundedInProb (fun _ : ℕ => μ)
      (fun n ω => ∑ t ∈ Finset.Ico 0 (n : ℤ), ‖X' n t ω - X t ω‖ ^ 2) atTop)
    {α : ℕ → Ω → ℝ} (hα : BoundedRatioInProb (fun _ => μ) α atTop) :
    TendstoInProb (fun _ : ℕ => μ) (fun n ω => kernelEstimator k (Finset.Ico 0 (n : ℤ)) B (γ n * α n ω)
      (fun t => (√(n : ℝ))⁻¹ • X' n t ω) - V ω) atTop := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  have hm := hSR.memLp
  have h1 := hSR.tendstoInProb_bandwidth_estimated_sub (N := fun n : ℕ => (n : ℝ))
    (X' := fun (n : ℕ) t ω => (√(n : ℝ))⁻¹ • X' n t ω) hk B hγ (.of_forall fun n => by simp) hγn
    (hR.mono (.of_forall fun n => .of_forall fun ω => by
      have e : ∀ t, ‖(√(n : ℝ))⁻¹ • X' n t ω - normalizedRow X n t ω‖ ^ 2 =
          (n : ℝ)⁻¹ * ‖X' n t ω - X t ω‖ ^ 2 := fun t => by
        rw [normalizedRow, ← smul_sub, norm_smul, mul_pow, norm_inv,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_sqrt_sq]
      have h0 : 0 ≤ ∑ t ∈ Finset.Ico 0 (n : ℤ), ‖X' n t ω - X t ω‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp_rw [e]
      rw [← Finset.mul_sum, ← mul_assoc, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_inv_le_one)) hα
  have h2 := hSR.tendstoInProb_bandwidth_sub hk B
    (.of_forall fun n t _ => (by rw [mul_pow, inv_sqrt_sq])) hγ (tendsto_bandwidth_inv hγn A) hα
  have h3 := TendstoInProb.of_tendsto_integral_norm (fun n =>
    (integrable_weightedForm _ B (hm n) (hm n)).sub hV.integrable)
    (hV.tendsto_integral_norm_sub hT hX hf hSR hk.isLagWindow hγ hγn).1
  simpa [kernelEstimator] using (h1.add h2).add h3

/-- The mean of the long-run variance is the limit of the Bartlett sums of the autocovariances. -/
theorem IsLongRunVariance.tendsto_sum_integral {B : E →L[ℝ] E →L[ℝ] G} (hV : IsLongRunVariance T μ B f V) :
    Tendsto (fun M : ℕ => ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • ∫ ω, lagProduct T B f h ω ∂μ) atTop
      (𝓝 (∫ ω, V ω ∂μ)) := by
  have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
  have hi := integrable_bartlettSum (Γ := fun h => μ[lagProduct T B f h | invariants T])
    (μ := μ) fun h => integrable_condExp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun M => ?_) hV.tendsto
  refine le_trans (le_of_eq ?_) (norm_integral_le_integral_norm _)
  rw [integral_sub (hi M) hV.integrable]
  congr 2
  simp only [bartlettSum]
  rw [integral_finsetSum (f := fun h ω => bartlett M h • (μ[lagProduct T B f h | invariants T]) ω) _
    fun h _ => integrable_condExp.smul _]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [integral_smul, integral_condExp (MeasurableSpace.invariants_le T)]

/-- In the ergodic case the long-run variance is a constant. -/
theorem IsLongRunVariance.ae_eq_const {B : E →L[ℝ] E →L[ℝ] G} (hV : IsLongRunVariance T μ B f V)
    (hT : Ergodic T μ) : V =ᵐ[μ] fun _ => ∫ ω, V ω ∂μ := by
  borelize G
  have hcomp : V ∘ T = V :=
    MeasurableSpace.comp_eq_of_measurable_invariants hV.stronglyMeasurable.measurable
  obtain ⟨c, hc⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hV.integrable.aestronglyMeasurable hcomp.eventuallyEq
  have hci : ∫ ω, V ω ∂μ = c := by
    have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
    simpa using integral_congr_ae hc
  rw [hci]; exact hc

/-- **Consistency of every regular kernel estimator under Hannan's condition, without ergodicity**, with
estimated scores and a data-dependent bandwidth. -/
theorem exists_longRunVariance_of_hannan (hT : MeasurePreserving T μ μ)
    (hX : ∀ (t : ℕ) ω, X t ω = f (T^[t] ω)) (hf : MemLp f 2 μ) {ℱ : Filtration ℤ mΩ}
    (hℱ : ∀ t, ℱ (t + 1) = (ℱ t).comap T)
    (hfut : Tendsto (fun m : ℕ => ∫ ω, ‖f ω - (μ[f | ℱ m]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    (hpast : Tendsto (fun m : ℕ => ∫ ω, ‖(μ[f | ℱ (-m)]) ω‖ ^ 2 ∂μ) atTop (𝓝 0))
    {δ : ℤ → ℝ} (hδ0 : ∀ j, 0 ≤ δ j) (hδ : Summable δ)
    (hproj : ∀ j, ∫ ω, ‖(μ[f | ℱ j]) ω - (μ[f | ℱ (j - 1)]) ω‖ ^ 2 ∂μ ≤ δ j ^ 2) (B : E →L[ℝ] E →L[ℝ] G) :
    ∃ V, IsLongRunVariance T μ B f V ∧
      Tendsto (fun n : ℕ => rowSumCovariance μ (Finset.Ico 0 (n : ℤ)) B (normalizedRow X n)) atTop
        (𝓝 (∫ ω, V ω ∂μ)) ∧
      ∀ (k ψ : ℝ → ℝ) (γ : ℕ → ℝ) (X' : ℕ → ℤ → Ω → E) (α : ℕ → Ω → ℝ), IsRegularLagWindow k ψ →
        Tendsto γ atTop atTop → Tendsto (fun n => γ n / n) atTop (𝓝 0) →
        BoundedInProb (fun _ : ℕ => μ) (fun n ω => ∑ t ∈ Finset.Ico 0 (n : ℤ), ‖X' n t ω - X t ω‖ ^ 2) atTop →
        BoundedRatioInProb (fun _ => μ) α atTop →
        TendstoInProb (fun _ : ℕ => μ) (fun n ω => kernelEstimator k (Finset.Ico 0 (n : ℤ)) B (γ n * α n ω)
          (fun t => (√(n : ℝ))⁻¹ • X' n t ω) - V ω) atTop := by
  obtain ⟨A, -, hSR⟩ := exists_shortRange_of_stationary hT hX hf hℱ hfut hpast hδ0 hδ hproj
  obtain ⟨V, hV⟩ := exists_isLongRunVariance hT hX hf hSR.shortRange B
  have hγ : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hγn : Tendsto (fun n : ℕ => √(n : ℝ) / n) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hγ).congr fun n => ?_
    rw [Function.comp, Real.sqrt_div_self', one_div]
  exact ⟨V, hV, (hV.tendsto_integral_norm_sub hT hX hf hSR.shortRange isRegularLagWindow_bartlett.isLagWindow hγ hγn).2,
    fun k ψ γ X' α hk h1 h2 h3 h4 => hV.tendstoInProb_bandwidth_estimated_sub hT hX hf hSR.shortRange hk h1 h2 h3 h4⟩

end Main

end LongRunVariance
