/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.LocalLimit
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Local limit theorems for lattice laws

Let `P` be concentrated on a translate `x₀ + L` of the lattice `L` spanned by a basis `b`, and let it
be attracted to a full stable law `Q`. If `L` is the smallest such lattice, then the probabilities
of the points of `n • x₀ + L`, scaled by `(r n)^(-d)`, are uniformly close to the density of `Q` times
the volume of the unit cell of `L` (`AttractedTo.latticeLocalLimit`). The minimality of `L` is also
necessary (`AttractedTo.latticeLocalLimit_iff`). On the line this is the theorem of Gnedenko; see
Gnedenko and Kolmogorov (1968), §§49 and 50.
-/

open MeasureTheory Filter Set Module Bornology
open scoped Topology RealInnerProductSpace ENNReal

namespace InfinitelyDivisible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

/-- The lattice spanned by a basis. -/
noncomputable def basisLattice (b : Basis ι ℝ E) : AddSubgroup E := (Submodule.span ℤ (range b)).toAddSubgroup

/-- The volume of the unit cell of the lattice spanned by a basis. -/
noncomputable def latticeCellVolume (b : Basis ι ℝ E) : ℝ :=
  volume.real (ZSpan.fundamentalDomain b)

/-- The coordinates `⟪b i, t⟫`. -/
noncomputable def dualCoord (b : Basis ι ℝ E) (t : E) (i : ι) : ℝ := ⟪b i, t⟫

/-- The points `t` with `|⟪b i, t⟫| ≤ π` for all `i`: the unit cell of the lattice of periods of the
characteristic functions of laws on `basisLattice b`, centered at the origin. -/
def dualCell (b : Basis ι ℝ E) : Set E := {t | ∀ i, dualCoord b t i ∈ Icc (-Real.pi) Real.pi}

variable (b : Basis ι ℝ E)

theorem latticeCellVolume_pos : 0 < latticeCellVolume b :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
    (ZSpan.fundamentalDomain_isBounded b).measure_lt_top.ne

omit [FiniteDimensional ℝ E] in
theorem measurable_dualCoord : Measurable (dualCoord b) :=
  Continuous.measurable (by unfold dualCoord; fun_prop)

/-- The coordinates `⟪b i, t⟫` map the volume to Lebesgue measure divided by the volume of the unit
cell. -/
theorem map_dualCoord :
    (volume : Measure E).map (dualCoord b) = ENNReal.ofReal (latticeCellVolume b)⁻¹ • volume := by
  classical
  have hcard : Fintype.card (Fin (finrank ℝ E)) = Fintype.card ι := by
    rw [Fintype.card_fin, finrank_eq_card_basis b]
  set e : OrthonormalBasis ι ℝ E := (stdOrthonormalBasis ℝ E).reindex (Fintype.equivOfCardEq hcard)
  set Ψ : E →ₗ[ℝ] E := ∑ i, ((innerₛₗ ℝ (b i)).smulRight (e i))
  have hΨ : ∀ t i, e.repr (Ψ t) i = dualCoord b t i := fun t i => by
    simp only [Ψ, LinearMap.sum_apply, LinearMap.smulRight_apply, innerₛₗ_apply_apply,
      e.repr_apply_apply, inner_sum, inner_smul_right, e.inner_eq_ite, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, dualCoord]
  have hcell : volume (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume), OrthonormalBasis.coe_toBasis]
    exact e.volume_parallelepiped
  have hV : latticeCellVolume b = |e.toBasis.det b| := by
    rw [latticeCellVolume, ZSpan.measureReal_fundamentalDomain b volume e.toBasis, Measure.real, hcell]
    simp
  have hdet : LinearMap.det Ψ = e.toBasis.det b := by
    rw [← LinearMap.det_toMatrix e.toBasis, Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, hΨ, dualCoord,
      e.repr_apply_apply]
    exact real_inner_comm _ _
  have hV0 := latticeCellVolume_pos b
  have hdet0 : LinearMap.det Ψ ≠ 0 := fun h => by
    rw [hV, ← hdet, h, abs_zero] at hV0; exact lt_irrefl _ hV0
  have hcomp : dualCoord b = (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) ∘ e.repr ∘ Ψ := by
    funext t; funext i; exact (hΨ t i).symm
  rw [hcomp, ← Measure.map_map (PiLp.volume_preserving_ofLp ι).measurable
    (e.repr.continuous.comp Ψ.continuous_of_finiteDimensional).measurable, ← Measure.map_map e.repr.continuous.measurable
    Ψ.continuous_of_finiteDimensional.measurable,
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet0, Measure.map_smul, Measure.map_smul,
    e.measurePreserving_repr.map_eq, (PiLp.volume_preserving_ofLp ι).map_eq, hdet, abs_inv,
    ← hV]
  · exact (PiLp.volume_preserving_ofLp ι).measurable.aemeasurable
  · exact e.repr.continuous.measurable.aemeasurable

omit [FiniteDimensional ℝ E] in
theorem measurableSet_dualCell : MeasurableSet (dualCell b) := by
  have : dualCell b = dualCoord b ⁻¹' (univ.pi fun _ => Icc (-Real.pi) Real.pi) := by
    ext t; simp only [dualCell, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [this]
  exact measurable_dualCoord b (MeasurableSet.univ_pi fun _ => measurableSet_Icc)

theorem volume_dualCell :
    volume (dualCell b) = ENNReal.ofReal ((2 * Real.pi) ^ finrank ℝ E / latticeCellVolume b) := by
  have h1 : dualCell b = dualCoord b ⁻¹' (univ.pi fun _ => Icc (-Real.pi) Real.pi) := by
    ext t; simp only [dualCell, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  have hV := latticeCellVolume_pos b
  rw [h1, ← Measure.map_apply (measurable_dualCoord b) (MeasurableSet.univ_pi fun _ =>
    measurableSet_Icc), map_dualCoord, smul_apply, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, smul_eq_mul]
  rw [← ENNReal.ofReal_pow (by linarith [Real.pi_pos]), ← ENNReal.ofReal_mul (by positivity),
    finrank_eq_card_basis b]
  congr 1; ring

theorem setIntegral_dualCell (f : (ι → ℝ) → ℂ) (hf : Continuous f) :
    ∫ t in dualCell b, f (dualCoord b t) =
      (latticeCellVolume b)⁻¹ • ∫ θ in univ.pi fun _ => Icc (-Real.pi) Real.pi, f θ := by
  have h1 : dualCell b = dualCoord b ⁻¹' (univ.pi fun _ => Icc (-Real.pi) Real.pi) := by
    ext t; simp only [dualCell, mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [h1, ← setIntegral_map (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
    hf.aestronglyMeasurable (measurable_dualCoord b).aemeasurable, map_dualCoord,
    Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 (latticeCellVolume_pos b).le)]

theorem integral_Icc_exp (k : ℤ) :
    ∫ θ in Icc (-Real.pi) Real.pi, Complex.exp ((k * θ : ℝ) * Complex.I) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with h
  · simp [h]; ring
  · have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 h) Complex.I_ne_zero
    have h1 : ∀ θ : ℝ, Complex.exp ((k * θ : ℝ) * Complex.I) = Complex.exp ((k * Complex.I) * θ) :=
      fun θ => by push_cast; ring_nf
    simp only [h1]
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp (k * Complex.I * (Real.pi : ℝ)) =
        Complex.exp (k * Complex.I * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨k, by push_cast; ring⟩
    rw [h2, sub_self, zero_div]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_basisLattice {z : E} : z ∈ basisLattice b ↔ ∃ k : ι → ℤ, ∑ i, k i • b i = z :=
  Submodule.mem_span_range_iff_exists_fun ℤ

/-- Orthogonality of the characters `t ↦ exp(i⟪z, t⟫)`, `z ∈ basisLattice b`, on the dual cell. -/
theorem integral_dualCell_exp {z : E} (hz : z ∈ basisLattice b) :
    ∫ t in dualCell b, Complex.exp (⟪z, t⟫ * Complex.I) =
      ((2 * Real.pi) ^ finrank ℝ E / latticeCellVolume b : ℝ) * ({0} : Set E).indicator 1 z := by
  classical
  obtain ⟨k, rfl⟩ := (mem_basisLattice b).1 hz
  have h1 : ∀ t : E, Complex.exp (⟪∑ i, k i • b i, t⟫ * Complex.I) =
      ∏ i, Complex.exp ((k i * dualCoord b t i : ℝ) * Complex.I) := fun t => by
    rw [← Complex.exp_sum, sum_inner, Complex.ofReal_sum, Finset.sum_mul]
    simp only [← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, dualCoord]
  simp only [h1]
  rw [setIntegral_dualCell b (fun θ => ∏ i, Complex.exp ((k i * θ i : ℝ) * Complex.I)) (by fun_prop),
    volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (f := fun i θ => Complex.exp ((k i * θ : ℝ) * Complex.I))]
  simp only [integral_Icc_exp]
  by_cases h0 : ∀ i, k i = 0
  · simp [h0, finrank_eq_card_basis b]; ring
  · push Not at h0
    obtain ⟨i, hi⟩ := h0
    have hne : ∑ i, k i • b i ≠ 0 := fun h => hi (by
      have h2 := (Fintype.linearIndependent_iff.1 b.linearIndependent) (fun i => (k i : ℝ))
        (by simpa only [Int.cast_smul_eq_zsmul] using h) i
      exact_mod_cast h2)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), smul_zero,
      indicator_of_notMem (by simpa using hne), mul_zero]

/-- **Inversion formula** for laws on a translate of a lattice. -/
theorem integral_dualCell_charFun {μ : Measure E} [IsFiniteMeasure μ] {x : E}
    (hμ : ∀ᵐ y ∂μ, y - x ∈ basisLattice b) :
    ∫ t in dualCell b, Complex.exp (-(⟪x, t⟫ * Complex.I)) * charFun μ t =
      ((2 * Real.pi) ^ finrank ℝ E / latticeCellVolume b * μ.real {x} : ℝ) := by
  have hD := measurableSet_dualCell b
  have hfin : volume (dualCell b) ≠ ⊤ := by rw [volume_dualCell]; exact ENNReal.ofReal_ne_top
  have hg : Integrable ((dualCell b).indicator fun t => Complex.exp (-(⟪x, t⟫ * Complex.I))) := by
    refine (integrable_indicator_iff hD).2 (Measure.integrableOn_of_bounded (M := 1) hfin
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t => ?_))
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have h1 := integral_charFun_mul (μ := μ) hg
  have h2 : ∀ᵐ y ∂μ, ∫ t, Complex.exp (⟪y, t⟫ * Complex.I) * (dualCell b).indicator
      (fun t => Complex.exp (-(⟪x, t⟫ * Complex.I))) t =
      ((2 * Real.pi) ^ finrank ℝ E / latticeCellVolume b : ℝ) * ({x} : Set E).indicator 1 y := by
    filter_upwards [hμ] with y hy
    have h3 := integral_dualCell_exp b hy
    rw [← integral_indicator hD] at h3
    have h4 : ({0} : Set E).indicator (1 : E → ℂ) (y - x) = ({x} : Set E).indicator 1 y := by
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, sub_eq_zero]
    rw [← h4, ← h3]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ dualCell b
    · simp only [indicator_of_mem ht, ← Complex.exp_add, inner_sub_left]; push_cast; ring_nf
    · simp only [indicator_of_notMem ht, mul_zero]
  have h5 : ∫ y, ({x} : Set E).indicator (1 : E → ℂ) y ∂μ = μ.real {x} := by
    rw [integral_indicator (measurableSet_singleton x)]; simp [Measure.real]
  rw [integral_congr_ae h2, integral_const_mul, h5] at h1
  rw [← integral_indicator hD]
  push_cast at h1 ⊢
  rw [← h1]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : t ∈ dualCell b
  · simp only [indicator_of_mem ht]; ring
  · simp only [indicator_of_notMem ht, mul_zero]

/-! ### Laws on lattices -/

omit [FiniteDimensional ℝ E] in
theorem measurableSet_basisLattice : MeasurableSet {x : E | x ∈ basisLattice b} := by
  have : {x : E | x ∈ basisLattice b} = range fun k : ι → ℤ => ∑ i, k i • b i := by
    ext x; exact mem_basisLattice b
  rw [this]
  exact (countable_range _).measurableSet

variable {P Q : Measure E} [IsProbabilityMeasure P] {r : ℕ → ℝ} {c : ℕ → E}

omit [IsProbabilityMeasure P] in
theorem ae_convPow_mem {M : AddSubgroup E} (hM : MeasurableSet {x : E | x ∈ M}) {x₀ : E}
    (hP : ∀ᵐ x ∂P, x - x₀ ∈ M) (n : ℕ) :
    ∀ᵐ x ∂(convPow P n), x - (n : ℝ) • x₀ ∈ M := by
  have hm : ∀ y : E, MeasurableSet {x : E | x - y ∈ M} := fun y => (measurable_id.sub_const y) hM
  induction n with
  | zero =>
    rw [convPow, ae_dirac_iff (hm _)]
    simp
  | succ n ih =>
    rw [convPow, Measure.conv, ae_map_iff (by fun_prop) (hm _)]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ih,
      Measure.quasiMeasurePreserving_snd.ae hP] with z h1 h2
    convert M.add_mem h1 h2 using 1
    push_cast; module

/-- No proper subgroup of the lattice carries a translate of `P`. -/
def IsMinimalLattice (P : Measure E) (b : Basis ι ℝ E) : Prop :=
  ∀ (M : AddSubgroup E) (y : E), (∀ᵐ x ∂P, x - y ∈ M) → basisLattice b ≤ M

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem IsMinimalLattice.eq_zero (h : IsMinimalLattice P b) {t : E} (ht : t ∈ dualCell b)
    (h1 : ‖charFun P t‖ = 1) : t = 0 := by
  have hae := ae_exp_eq_of_norm_charFun_eq_one h1
  let M : AddSubgroup E :=
    { carrier := {z | Complex.exp (⟪z, t⟫ * Complex.I) = 1}
      add_mem' := fun {x y} hx hy => by
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_left, Complex.ofReal_add, add_mul, Complex.exp_add, hx, hy, one_mul]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by
        simp only [mem_ofPred_eq] at hx ⊢
        rw [inner_neg_left, Complex.ofReal_neg, neg_mul, Complex.exp_neg, hx, inv_one] }
  obtain ⟨y, hy⟩ := hae.exists
  have hM : basisLattice b ≤ M := h M y (by
    filter_upwards [hae] with x hx
    change Complex.exp (⟪x - y, t⟫ * Complex.I) = 1
    rw [inner_sub_left, Complex.ofReal_sub, sub_mul, Complex.exp_sub, hx, hy,
      div_self (by rw [← hy]; exact Complex.exp_ne_zero _)])
  refine InnerProductSpace.ext_inner_left_basis b fun i => ?_
  rw [inner_zero_right]
  have h2 : Complex.exp (⟪b i, t⟫ * Complex.I) = 1 :=
    hM (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h2
  have h3 : ⟪b i, t⟫ = k * (2 * Real.pi) := by
    have : ((⟪b i, t⟫ : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
      refine mul_right_cancel₀ Complex.I_ne_zero ?_
      rw [hk]; push_cast; ring
    exact Complex.ofReal_injective this
  have h4 : -Real.pi ≤ ⟪b i, t⟫ ∧ ⟪b i, t⟫ ≤ Real.pi := ht i
  have hpi := Real.pi_pos
  have h5 : k = 0 := by
    have h6 : (-1 : ℝ) < k := by
      by_contra! hc; rw [h3] at h4; nlinarith
    have h7 : (k : ℝ) < 1 := by
      by_contra! hc; rw [h3] at h4; nlinarith
    have h6' : (-1 : ℤ) < k := by exact_mod_cast h6
    have h7' : k < (1 : ℤ) := by exact_mod_cast h7
    omega
  change ⟪b i, t⟫ = 0
  rw [h3, h5]; simp

omit [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
theorem isCompact_dualCell : IsCompact (dualCell b) := by
  let Φ : E →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => innerₛₗ ℝ (b i)
  have hinj : LinearMap.ker Φ = ⊥ := by
    refine (LinearMap.ker_eq_bot').2 fun t ht => ?_
    refine InnerProductSpace.ext_inner_left_basis b fun i => ?_
    have : ⟪b i, t⟫ = 0 := congrFun ht i
    simpa using this
  have h1 : dualCell b = Φ ⁻¹' (univ.pi fun _ => Icc (-Real.pi) Real.pi) := by
    ext t; simp only [mem_preimage, mem_univ_pi]; rfl
  rw [h1]
  exact (LinearMap.isClosedEmbedding_of_injective hinj).isCompact_preimage
    (isCompact_univ_pi fun _ => isCompact_Icc)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_ball_subset_dualCell : ∃ δ > 0, ∀ t : E, ‖t‖ ≤ δ → t ∈ dualCell b := by
  have hS : 0 ≤ ∑ i, ‖b i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpi := Real.pi_pos
  refine ⟨Real.pi / (1 + ∑ i, ‖b i‖), by positivity, fun t ht i => abs_le.1 ?_⟩
  rw [le_div_iff₀ (by positivity)] at ht
  have h1 : ‖b i‖ ≤ ∑ i, ‖b i‖ :=
    Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  calc |⟪b i, t⟫| ≤ ‖b i‖ * ‖t‖ := abs_real_inner_le_norm _ _
    _ ≤ (1 + ∑ i, ‖b i‖) * ‖t‖ := by gcongr; linarith
    _ ≤ Real.pi := by rw [mul_comm]; exact ht

omit [Fintype ι] in
/-- Inside the dual cell and away from the origin the characteristic function is bounded away from
the unit circle. -/
theorem IsMinimalLattice.exists_bound (h : IsMinimalLattice P b) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ, 0 < κ ∧ κ < 1 ∧ ∀ t ∈ dualCell b, ε ≤ ‖t‖ → ‖charFun P t‖ ≤ κ := by
  have hK : IsCompact (dualCell b ∩ {t : E | ε ≤ ‖t‖}) :=
    (isCompact_dualCell b).inter_right (isClosed_le continuous_const continuous_norm)
  rcases (dualCell b ∩ {t : E | ε ≤ ‖t‖}).eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 2, by norm_num, by norm_num, fun t ht hεt => ?_⟩
    have : t ∈ dualCell b ∩ {t : E | ε ≤ ‖t‖} := ⟨ht, hεt⟩
    rw [he] at this; exact absurd this (notMem_empty _)
  · obtain ⟨t₀, ht₀, hmax⟩ := hK.exists_isMaxOn hne (continuous_charFun (μ := P)).norm.continuousOn
    have ht0 : t₀ ≠ 0 := norm_pos_iff.1 (hε.trans_le ht₀.2)
    have h1 : ‖charFun P t₀‖ < 1 :=
      lt_of_le_of_ne (norm_charFun_le_one _) fun h1 => ht0 (h.eq_zero b ht₀.1 h1)
    exact ⟨max (1 / 2) ‖charFun P t₀‖, by positivity, max_lt (by norm_num) h1,
      fun t ht hεt => le_max_of_le_right (hmax ⟨ht, hεt⟩)⟩

/-- The characteristic functions of the normalized sums, cut off at the dual cell, converge in
mean. -/
theorem AttractedTo.tendsto_integral_dualCell [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) (hmin : IsMinimalLattice P b) :
    Tendsto (fun n => ∫ u, ‖indicator {u : E | r n • u ∈ dualCell b}
      (charFun (affineLaw (convPow P n) (r n) (c n))) u - charFun Q u‖) atTop (𝓝 0) := by
  have := hQ.isProbabilityMeasure
  obtain ⟨ε₀, hε₀, hconv⟩ := h.exists_tendsto_integral_indicator hr hQ hf
  obtain ⟨δ, hδ, hball⟩ := exists_ball_subset_dualCell b
  set ε := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ hδ
  replace hconv := hconv ε hε (min_le_left _ _)
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := hmin.exists_bound b hε
  have hgeo := tendsto_inv_pow_mul_geometric hr (h.tendsto_ratio hf.isNondegenerate hr)
    (finrank ℝ E) hκ0.le hκ1
  have hup := hconv.add (hgeo.const_mul (volume.real (dualCell b)))
  rw [mul_zero, add_zero] at hup
  refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hup
  set B := {u : E | ‖r n • u‖ ≤ ε}
  set D := {u : E | r n • u ∈ dualCell b}
  have hBm : MeasurableSet B := (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hDm : MeasurableSet D := (measurable_const_smul (r n)) (measurableSet_dualCell b)
  have hBD : B ⊆ D := fun u hu => hball _ (le_trans hu (min_le_right _ _))
  have hDv : volume D = ENNReal.ofReal ((r n ^ finrank ℝ E)⁻¹) * volume (dualCell b) := by
    have h1 : D = (r n • ·) ⁻¹' dualCell b := rfl
    have := hr n
    rw [h1, Measure.addHaar_preimage_smul _ (hr n).ne', abs_of_nonneg (by positivity)]
  have hDf : volume D ≠ ⊤ := by
    rw [hDv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_dualCell b).measure_lt_top.ne
  have hDr : volume.real D = (r n ^ finrank ℝ E)⁻¹ * volume.real (dualCell b) := by
    have := hr n
    rw [Measure.real, hDv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
  set φ := charFun (affineLaw (convPow P n) (r n) (c n))
  have hQi := hQ.integrable_charFun hf
  have hφD : Integrable (D.indicator φ) :=
    (integrable_indicator_iff hDm).2 (Measure.integrableOn_of_bounded (M := 1) hDf
      continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u => norm_charFun_le_one u))
  have hφB : Integrable (B.indicator φ) := by
    have := hφD.indicator hBm
    rwa [indicator_indicator, inter_eq_left.2 hBD] at this
  have i1 : Integrable fun u => ‖B.indicator φ u - charFun Q u‖ := (hφB.sub hQi).norm
  have i2 : Integrable (D.indicator fun _ : E => κ ^ n) :=
    (integrable_indicator_iff hDm).2 (integrableOn_const hDf)
  calc ∫ u, ‖D.indicator φ u - charFun Q u‖
      ≤ ∫ u, (‖B.indicator φ u - charFun Q u‖ + D.indicator (fun _ => κ ^ n) u) := by
        refine integral_mono (hφD.sub hQi).norm (i1.add i2) fun u => ?_
        beta_reduce
        by_cases hB : u ∈ B
        · rw [indicator_of_mem hB, indicator_of_mem (hBD hB), indicator_of_mem (hBD hB)]
          exact le_add_of_nonneg_right (by positivity)
        · rw [indicator_of_notMem hB]
          by_cases hD : u ∈ D
          · rw [indicator_of_mem hD, indicator_of_mem hD, zero_sub, norm_neg, add_comm]
            refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
            rw [norm_charFun_normalized]
            gcongr
            exact hκ _ hD (not_le.1 hB).le
          · rw [indicator_of_notMem hD, indicator_of_notMem hD, add_zero]
    _ = _ := by
        rw [integral_add i1 i2, integral_indicator hDm, setIntegral_const, hDr, smul_eq_mul]
        ring

/-- The probabilities of the points of the lattice as inversion integrals. -/
theorem measureReal_singleton_eq {x₀ : E} (hP : ∀ᵐ x ∂P, x - x₀ ∈ basisLattice b) {ρ : ℝ} (hρ : 0 < ρ)
    (a : E) {n : ℕ} {x : E} (hx : x - (n : ℝ) • x₀ ∈ basisLattice b) :
    (((ρ ^ finrank ℝ E)⁻¹ * (convPow P n).real {x} : ℝ) : ℂ) =
      latticeCellVolume b * fourierInversionIntegral (indicator {u : E | ρ • u ∈ dualCell b}
        (charFun (affineLaw (convPow P n) ρ a))) (ρ • x + a) := by
  have hV := latticeCellVolume_pos b
  have h1 : ∀ᵐ y ∂(convPow P n), y - x ∈ basisLattice b := by
    filter_upwards [ae_convPow_mem (measurableSet_basisLattice b) hP n] with y hy
    convert (basisLattice b).sub_mem hy hx using 1
    abel
  have h2 := integral_dualCell_charFun b h1
  rw [← integral_indicator (measurableSet_dualCell b)] at h2
  have h3 := Measure.integral_comp_smul_of_nonneg volume ((dualCell b).indicator fun t =>
    Complex.exp (-(⟪x, t⟫ * Complex.I)) * charFun (convPow P n) t) ρ (hR := hρ.le)
  rw [h2] at h3
  have h4 : ∀ u : E, Complex.exp (-(⟪ρ • x + a, u⟫ * Complex.I)) *
      indicator {u : E | ρ • u ∈ dualCell b} (charFun (affineLaw (convPow P n) ρ a)) u =
      (dualCell b).indicator (fun t => Complex.exp (-(⟪x, t⟫ * Complex.I)) *
        charFun (convPow P n) t) (ρ • u) := fun u => by
    by_cases hu : ρ • u ∈ dualCell b
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ {u : E | ρ • u ∈ dualCell b} from hu),
        charFun_affineLaw, ← mul_assoc, ← Complex.exp_add]
      congr 2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_right]; push_cast; ring
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ {u : E | ρ • u ∈ dualCell b} from hu),
        mul_zero]
  have hVc : (latticeCellVolume b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hV.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [fourierInversionIntegral, h4]
  rw [h3]
  simp only [Complex.real_smul]
  push_cast
  field_simp

/-- **Local limit theorem for lattice laws**: if `P` lives on a translate of the lattice spanned by
`b` and on no translate of a smaller subgroup, the probabilities of the points of the lattice are
uniformly close to the density of the stable limit. -/
theorem AttractedTo.latticeLocalLimit [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) {x₀ : E}
    (hP : ∀ᵐ x ∂P, x - x₀ ∈ basisLattice b) (hmin : IsMinimalLattice P b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : E, x - (n : ℝ) • x₀ ∈ basisLattice b →
      |(r n ^ finrank ℝ E)⁻¹ * (convPow P n).real {x} -
        latticeCellVolume b * charFunDensity Q (r n • x + c n)| < ε := by
  have := hQ.isProbabilityMeasure
  have hV := latticeCellVolume_pos b
  have h1 := (h.tendsto_integral_dualCell b hr hQ hf hmin).const_mul
    (latticeCellVolume b * ((2 * Real.pi) ^ finrank ℝ E)⁻¹)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const hε] with n hn x hx
  refine lt_of_le_of_lt ?_ hn
  have hDm : MeasurableSet {u : E | r n • u ∈ dualCell b} :=
    (measurable_const_smul (r n)) (measurableSet_dualCell b)
  have hDf : volume {u : E | r n • u ∈ dualCell b} ≠ ⊤ := by
    have h1 : {u : E | r n • u ∈ dualCell b} = (r n • ·) ⁻¹' dualCell b := rfl
    rw [h1, Measure.addHaar_preimage_smul _ (hr n).ne']
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (isCompact_dualCell b).measure_lt_top.ne
  have hi : Integrable (indicator {u : E | r n • u ∈ dualCell b}
      (charFun (affineLaw (convPow P n) (r n) (c n)))) :=
    (integrable_indicator_iff hDm).2 (Measure.integrableOn_of_bounded (M := 1) hDf
      continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u => norm_charFun_le_one u))
  have h2 := measureReal_singleton_eq b hP (hr n) (c n) hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h2, Complex.ofReal_mul, ← fourierInversionIntegral_charFun,
    ← mul_sub, fourierInversionIntegral_sub hi (hQ.integrable_charFun hf), norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hV.le, mul_assoc]
  gcongr
  exact norm_fourierInversionIntegral_le _ _

/-- **Local limit theorem for lattice laws**, with Gnedenko's necessary and sufficient condition: the
probabilities of the points of the lattice are uniformly close to the density of the limit if and
only if the lattice is minimal. -/
theorem AttractedTo.latticeLocalLimit_iff [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) {x₀ : E}
    (hP : ∀ᵐ x ∂P, x - x₀ ∈ basisLattice b) :
    (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : E, x - (n : ℝ) • x₀ ∈ basisLattice b →
      |(r n ^ finrank ℝ E)⁻¹ * (convPow P n).real {x} -
        latticeCellVolume b * charFunDensity Q (r n • x + c n)| < ε) ↔ IsMinimalLattice P b := by
  refine ⟨fun hlim => ?_, fun hmin ε hε => h.latticeLocalLimit b hr hQ hf hP hmin hε⟩
  intro M y hy
  by_contra hle
  obtain ⟨l, hl, hlM⟩ := not_le_iff_exists_mem_notMem.1 hle
  have := hQ.isProbabilityMeasure
  have hV := latticeCellVolume_pos b
  have hQi := hQ.integrable_charFun hf
  obtain ⟨x₁, hx₀, hx₁⟩ := (hP.and hy).exists
  set N := basisLattice b ⊓ M
  have hNm : MeasurableSet {x : E | x ∈ N} := by
    have h1 : {x : E | x ∈ basisLattice b}.Countable := by
      have : {x : E | x ∈ basisLattice b} = range fun k : ι → ℤ => ∑ i, k i • b i := by
        ext x; exact mem_basisLattice b
      rw [this]; exact countable_range _
    exact (h1.mono fun x (hx : x ∈ N) => hx.1).measurableSet
  have hN : ∀ᵐ x ∂P, x - x₁ ∈ N := by
    filter_upwards [hP, hy] with x h1 h2
    have e1 : x - x₁ ∈ basisLattice b := by convert (basisLattice b).sub_mem h1 hx₀ using 1; abel
    have e2 : x - x₁ ∈ M := by convert M.sub_mem h2 hx₁ using 1; abel
    exact ⟨e1, e2⟩
  -- a point of positive density
  obtain ⟨z, hz⟩ : ∃ z, 0 < charFunDensity Q z := by
    by_contra! hle
    have h1 := eq_withDensity_charFunDensity hQi
    have h2 : (fun x => ENNReal.ofReal (charFunDensity Q x)) = 0 :=
      funext fun x => ENNReal.ofReal_eq_zero.2 (hle x)
    rw [h2, withDensity_zero] at h1
    exact IsProbabilityMeasure.ne_zero Q h1
  -- points of the lattice without mass whose images converge to `z`
  have hpt : ∀ n : ℕ, ∃ p : E, p - (n : ℝ) • x₀ ∈ basisLattice b ∧ (convPow P n).real {p} = 0 ∧
      ‖r n • p + c n - z‖ ≤ r n * (∑ i, ‖b i‖ + ‖l‖) := fun n => by
    set w := (r n)⁻¹ • (z - c n) - (n : ℝ) • x₀
    set p := (n : ℝ) • x₀ + (ZSpan.floor b w : E)
    have hp : p - (n : ℝ) • x₀ ∈ basisLattice b := by
      simp only [p, add_sub_cancel_left]; exact (ZSpan.floor b w).2
    have hrn := hr n
    have hd : ‖r n • p + c n - z‖ ≤ r n * ∑ i, ‖b i‖ := by
      have h1 : r n • p + c n - z = -(r n • ZSpan.fract b w) := by
        rw [ZSpan.fract_apply]
        simp only [p, w, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hrn.ne', one_smul]
        abel
      rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg hrn.le]
      gcongr
      exact ZSpan.norm_fract_le b w
    have hzero : ∀ q : E, q - (n : ℝ) • x₁ ∉ N → (convPow P n).real {q} = 0 := fun q hq => by
      have h1 : convPow P n {q} = 0 := by
        refine measure_mono_null ?_ (ae_convPow_mem hNm hN n)
        rintro _ rfl; exact hq
      rw [Measure.real, h1]; rfl
    by_cases hpN : p - (n : ℝ) • x₁ ∈ N
    · refine ⟨p + l, ?_, hzero _ fun h1 => hlM ?_, ?_⟩
      · convert (basisLattice b).add_mem hp hl using 1; abel
      · have := N.sub_mem h1 hpN
        have h2 : p + l - (n : ℝ) • x₁ - (p - (n : ℝ) • x₁) = l := by abel
        rw [h2] at this
        exact this.2
      · have h1 : r n • (p + l) + c n - z = (r n • p + c n - z) + r n • l := by
          rw [smul_add]; abel
        rw [h1, mul_add]
        refine (norm_add_le _ _).trans (add_le_add hd ?_)
        rw [norm_smul, Real.norm_of_nonneg hrn.le]
    · exact ⟨p, hp, hzero p hpN, hd.trans (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _))⟩
  choose p hp hp0 hpz using hpt
  have hlimz : Tendsto (fun n => r n • p n + c n) atTop (𝓝 z) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hpz ?_
    simpa using (h.tendsto_zero hf.isNondegenerate hr).mul_const (∑ i, ‖b i‖ + ‖l‖)
  have h1 := ((continuous_charFunDensity hQi).tendsto z).comp hlimz
  have h2 := h1.eventually_const_lt (half_lt_self hz)
  obtain ⟨n, hn, hn'⟩ := ((hlim (latticeCellVolume b * (charFunDensity Q z / 2)) (by positivity)).and h2).exists
  have h3 := hn (p n) (hp n)
  rw [hp0, mul_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hV.le (charFunDensity_nonneg hQi _))] at h3
  exact absurd (lt_of_mul_lt_mul_left h3 hV.le) (not_lt.2 hn'.le)

end InfinitelyDivisible
