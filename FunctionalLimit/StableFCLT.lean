/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.Bracket
import MartingaleLimit.FunctionalCLT

/-!
# Functional central limit theorem for short-range dependent arrays, stable form

Let `X n t`, `t ∈ I n`, be a short-range dependent array of random vectors whose sizes `c n t` tend to
zero uniformly, and let `T n t` be a clock that increases with `t ∈ [0, 1]`. If the Bartlett estimators
of the long-run variance with a fixed number `M` of lags, computed from the observations up to `T n t`,
converge to a variance process `Q t`, first in `n` and then in `M`, then the partial sum process
converges in `C([0, 1], E)` to the Gaussian martingale with variance process `Q`, stably relative to
the limit σ-field of the filtrations. The variance process can be random.

The hypothesis on the variance is the one under which the estimators of `LongRunVariance` are
consistent, so the same conditions give the limit of the partial sums and of the studentizing statistic.

## Main definitions

* `HasLongRunLimit l μ I X B V`: the Bartlett sums with `M` lags approach `V n`, first in `n`, then in `M`.
* `directionForm v`: the bilinear form `(x, y) ↦ ⟪v, x⟫ * ⟪v, y⟫`.
* `precedingFiltration ℱ`: the filtration `k ↦ ℱ (k - 1)` on `ℕ`.

## Main results

* `hasLongRunLimit_of_admissibleWeights`: the hypothesis follows from the consistency of any admissible
  estimator, and `tendstoInProb_of_hasLongRunLimit` is the converse.
* `hasLongRunLimit_of_lag`: it follows from laws of large numbers at fixed lags.
* `hasLongRunLimit_of_rowSumCovariance`: with a deterministic limit, the convergence of the variances suffices
  besides.
* `IsShortRangeDecomp.stableTendsto`: the functional central limit theorem.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal

namespace FunctionalLimit

/-! ### The condition on the variance -/

section Variance

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
  {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {X : ∀ n, ℤ → Ω n → E}

/-- The Bartlett sums of the sample autocovariances with `M` lags are close to `V n` in probability,
first in `n` and then in `M`. -/
def HasLongRunLimit (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (I : ι → Finset ℤ) (X : ∀ n, ℤ → Ω n → E)
    (B : E →L[ℝ] E →L[ℝ] G) (V : ∀ n, Ω n → G) : Prop :=
  ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ᶠ n in l,
    μ n {ω | ε ≤ ‖weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
      (fun t => X n t ω) - V n ω‖} ≤ δ

private theorem exists_real_le {δ : ℝ≥0∞} (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
  obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
  exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩

/-- Laws of large numbers at fixed lags, with limits `Γ n h` whose Bartlett sums approach `V n`, give
the condition on the variance. -/
theorem hasLongRunLimit_of_lag {B : E →L[ℝ] E →L[ℝ] G} {Γ : ∀ n, ℤ → Ω n → G} {V : ∀ n, Ω n → G}
    (hΓ : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) - Γ n h ω) l)
    (hV : ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ᶠ n in l,
      μ n {ω | ε ≤ ‖∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • Γ n h ω - V n ω‖} ≤ δ) :
    HasLongRunLimit l μ I X B V := by
  intro ε hε δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  filter_upwards [hV (ε / 2) (half_pos hε) (δ / 2) hδ2, eventually_gt_atTop 0] with M hM hMpos
  have hsum : TendstoInProb μ (fun n ω => ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h •
      (lagForm (I n) h B (fun t => X n t ω) - Γ n h ω)) l :=
    TendstoInProb.finsetSum _ fun h _ => (hΓ h).const_smul _
  filter_upwards [hM, (hsum _ (half_pos hε)).eventually (gt_mem_nhds hδ2)] with n h1 h2
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add h2.le h1).trans (ENNReal.add_halves δ).le))
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc hω
  rw [weightedForm_eq_sum_lagForm (I n) (fun h hh => bartlett_eq_zero hMpos hh) B] at hω
  have e : ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • lagForm (I n) h B (fun t => X n t ω) - V n ω =
      ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • (lagForm (I n) h B (fun t => X n t ω) - Γ n h ω) +
      (∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • Γ n h ω - V n ω) := by
    simp only [smul_sub, Finset.sum_sub_distrib]; abel
  rw [e] at hω
  linarith [norm_add_le (∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h •
    (lagForm (I n) h B (fun t => X n t ω) - Γ n h ω))
    (∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • Γ n h ω - V n ω)]

/-- Under the condition on the variance, every admissible weighting scheme gives a consistent
estimator. -/
theorem tendstoInProb_of_hasLongRunLimit (hX : ShortRange l μ I c X) {B : E →L[ℝ] E →L[ℝ] G}
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C) {V : ∀ n, Ω n → G}
    (hV : HasLongRunLimit l μ I X B V) :
    TendstoInProb μ (fun n ω => weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
      V n ω) l := by
  refine hX.tendstoInProb_sub_of_lag B hC hw
    (Γ := fun n h ω => lagForm (I n) h B fun t => X n t ω) (fun h => ?_) fun ε hε δ hδ => ?_
  · simpa using tendstoInProb_const (μ := μ) (l := l) (a := fun _ => (0 : G)) tendsto_const_nhds
  · filter_upwards [hV ε hε δ hδ, eventually_gt_atTop 0] with M hM hMpos
    filter_upwards [hM] with n hn
    simpa only [weightedForm_eq_sum_lagForm (I n) (fun h hh => bartlett_eq_zero hMpos hh) B] using hn

/-- The consistency of one admissible estimator implies the condition on the variance. -/
theorem hasLongRunLimit_of_admissibleWeights (hX : ShortRange l μ I c X) {B : E →L[ℝ] E →L[ℝ] G}
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C) {V : ∀ n, Ω n → G}
    (hV : TendstoInProb μ (fun n ω => weightedForm (I n) (w n) B (fun t => X n t ω)
      (fun t => X n t ω) - V n ω) l) : HasLongRunLimit l μ I X B V := by
  intro ε hε δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨r, hr0, hr⟩ := exists_real_le hδ2
  obtain ⟨M₀, -, H⟩ := hX.exists_bartlett_approx B hC hw (ε := r * (ε / 2)) (by positivity)
  filter_upwards [eventually_ge_atTop M₀] with M hM
  filter_upwards [H M hM, (hV _ (half_pos hε)).eventually (gt_mem_nhds hδ2)] with n h1 h2
  have hm := hX.memLp n
  have i1 := (integrable_weightedForm (w n) B hm hm).sub
    (integrable_weightedForm (fun t s => bartlett M (s - t)) B hm hm)
  have m1 := (meas_ge_le_ofReal_integral_div i1 (half_pos hε)).trans ((ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (half_pos hε)).2 h1.1)).trans hr)
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add m1 h2.le).trans (ENNReal.add_halves δ).le))
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Pi.sub_apply] at hc hω
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => X n t ω) fun t => X n t ω)
    (weightedForm (I n) (w n) B (fun t => X n t ω) fun t => X n t ω) (V n ω)
  rw [norm_sub_rev (weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
    fun t => X n t ω) (weightedForm (I n) (w n) B (fun t => X n t ω) fun t => X n t ω)] at h3
  linarith [hc.1, hc.2]

/-- If the sample autocovariances satisfy a weak law of large numbers and the variances
`∑ₜ ∑ₛ E B (X t) (X s)` converge to `v`, the condition on the variance holds with the constant `v`. -/
theorem hasLongRunLimit_of_rowSumCovariance (hX : ShortRange l μ I c X)
    {B : E →L[ℝ] E →L[ℝ] G}
    (hlag : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) l) {v : G}
    (hv : Tendsto (fun n => rowSumCovariance (μ n) (I n) B (X n)) l (𝓝 v)) :
    HasLongRunLimit l μ I X B fun _ _ => v := by
  refine hasLongRunLimit_of_lag hlag fun ε hε δ hδ => ?_
  obtain ⟨h, δ', hδ', H⟩ := hX.exists_forall_integral_norm_le B
    (add_nonneg (zero_le_one (α := ℝ)) zero_le_one) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (h / δ')
  filter_upwards [eventually_ge_atTop (M₀ + 1)] with M hM
  have hMpos : 0 < M := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast hMpos
  have h1 : (h : ℝ) / M ≤ δ' := by
    have h2 : (h : ℝ) / δ' ≤ M := hM₀.trans (by exact_mod_cast (by omega : M₀ ≤ M))
    rw [div_le_iff₀ hδ'] at h2
    rw [div_le_iff₀ hMr]; linarith
  filter_upwards [H, hv.eventually (Metric.ball_mem_nhds v (half_pos hε))] with n hn hvn
  have hm := hX.memLp n
  have h3 := (hn _ ((schurBound_bartlett (I n) hMpos).sub (SchurBound.const (I n)))
    fun t _ s _ hts => ?_).1
  · simp only [weightedForm_sub] at h3
    rw [integral_sub (integrable_weightedForm _ B hm hm) (integrable_weightedForm _ B hm hm),
      integral_weightedForm (fun _ _ => 1) B hm hm, hX.integral_bartlett_eq B hMpos n] at h3
    simp only [one_smul] at h3
    have : {ω : Ω n | ε ≤ ‖∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h •
        ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n - v‖} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      have h4 := norm_sub_le_norm_sub_add_norm_sub (∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h •
        ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) (rowSumCovariance (μ n) (I n) B (X n)) v
      have h5 : ‖rowSumCovariance (μ n) (I n) B (X n) - v‖ < ε / 2 := by
        rw [← dist_eq_norm]; exact hvn
      have h6 : ε ≤ _ := hω
      change ‖_ - rowSumCovariance (μ n) (I n) B (X n)‖ ≤ ε / 2 at h3
      linarith
    rw [this, measure_empty]
    exact zero_le
  · refine (abs_bartlett_sub_one_le M _).trans (le_trans ?_ h1)
    gcongr
    rw [abs_sub_comm] at hts
    exact_mod_cast hts

end Variance

/-- The bilinear form `(x, y) ↦ ⟪v, x⟫ * ⟪v, y⟫`, whose long-run variance is that of `⟪v, X⟫`. -/
noncomputable def directionForm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (innerSL ℝ v) (innerSL ℝ v)

@[simp]
theorem directionForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v x y : E) :
    directionForm v x y = ⟪v, x⟫_ℝ * ⟪v, y⟫_ℝ := rfl

/-- For real variables, the condition for the product gives the condition in every direction. -/
theorem HasLongRunLimit.directionForm {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {μ : ∀ n, Measure (Ω n)} {I : ι → Finset ℤ}
    {X : ∀ n, ℤ → Ω n → ℝ} {V : ∀ n, Ω n → ℝ}
    (hV : HasLongRunLimit l μ I X (ContinuousLinearMap.mul ℝ ℝ) V) (v : ℝ) :
    HasLongRunLimit l μ I X (directionForm v) fun n ω => v ^ 2 * V n ω := by
  intro ε hε δ hδ
  filter_upwards [hV (ε / (v ^ 2 + 1)) (by positivity) δ hδ] with M hM
  filter_upwards [hM] with n hn
  refine (measure_mono fun ω hω => ?_).trans hn
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have e : weightedForm (I n) (fun t s => bartlett M (s - t)) (FunctionalLimit.directionForm v)
        (fun t => X n t ω) (fun t => X n t ω) - v ^ 2 * V n ω =
      v ^ 2 * (weightedForm (I n) (fun t s => bartlett M (s - t))
        (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) - V n ω) := by
    simp only [weightedForm, directionForm_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
      RCLike.inner_apply, conj_trivial, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e, norm_mul, Real.norm_of_nonneg (sq_nonneg v)] at hω
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (weightedForm (I n) (fun t s => bartlett M (s - t))
    (ContinuousLinearMap.mul ℝ ℝ) (fun t => X n t ω) (fun t => X n t ω) - V n ω)]

/-! ### The functional central limit theorem -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The filtration on `ℕ` whose value at `k` is `ℱ (k - 1)`: the information before time `k`. -/
def precedingFiltration (ℱ : Filtration ℤ mΩ) : Filtration ℕ mΩ where
  seq k := ℱ (k - 1)
  mono' _ _ h := ℱ.mono (by omega)
  le' _ := ℱ.le _

@[simp]
theorem precedingFiltration_apply (ℱ : Filtration ℤ mΩ) (k : ℕ) : precedingFiltration ℱ k = ℱ (k - 1) := rfl

/-- The limit σ-field does not change when the rows are repeated along a map of filters. -/
theorem limitSigmaAlgebra_comp {ι ι' : Type*} {l : Filter ι} {l' : Filter ι'} {φ : ι' → ι} (h : map φ l' = l)
    (ℱ : ι → Filtration ℕ mΩ) : limitSigmaAlgebra (fun p => ℱ (φ p)) l' = limitSigmaAlgebra ℱ l := by
  have h : limitSigmaAlgebraSets (fun p => ℱ (φ p)) l' = limitSigmaAlgebraSets ℱ l := by
    ext A
    refine and_congr_right fun _ => exists_congr fun k => ?_
    rw [← h, eventually_map]
  rw [limitSigmaAlgebra, limitSigmaAlgebra, h]

theorem limitSigmaAlgebra_comp_snd {ι : Type*} {l : Filter ι} (ℱ : ι → Filtration ℕ mΩ) :
    limitSigmaAlgebra (fun p : ℕ × ι => ℱ p.2) (atTop ×ˢ l) = limitSigmaAlgebra ℱ l :=
  limitSigmaAlgebra_comp (map_snd_prod _ _) ℱ

variable {ι : Type*} {l : Filter ι} {ℱ : ι → Filtration ℤ mΩ}
  {I : ι → Finset ℤ} {b : ℤ → ℝ} {S : ℝ} {c : ι → ℤ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {X : ι → ℤ → Ω → E} {D : ι → ℤ → ℤ → Ω → E}

theorem sum_range_eq_sum_Ico (f : ℤ → E) (k : ℕ) :
    ∑ j ∈ Finset.range k, f j = ∑ s ∈ Finset.Ico (0 : ℤ) k, f s := by
  rw [← Finset.sum_image (f := f) (g := fun j : ℕ => (j : ℤ)) fun _ _ _ _ h => by simpa using h]
  congr 1
  ext s
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨s.toNat, by omega, by omega⟩

/-- **The quadratic variation of the martingale approximation.** If the Bartlett sums of the variables up
to `m n` converge in probability to `V`, first in `n` and then in the number of lags, then so does the
quadratic variation of the regrouped array up to `m n`, as the number of lags in the approximation and `n`
tend to infinity together. -/
theorem IsShortRangeDecomp.tendstoInMeasure_quadraticVariation {E G : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {X : ι → ℤ → Ω → E} {D : ι → ℤ → ℤ → Ω → E}
    (hX : IsShortRangeDecomp l (fun _ => μ) ℱ I b S c X D) (hc : UniformlyNegligible l I c)
    (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t) {B : E →L[ℝ] E →L[ℝ] G} {m : ι → ℕ} {V : Ω → G}
    (hV : HasLongRunLimit l (fun _ => μ) (fun n => (I n).filter (· < (m n : ℤ))) X B fun _ => V) :
    TendstoInMeasure μ (fun (p : ℕ × ι) ω => ∑ s ∈ Finset.Ico (0 : ℤ) (m p.2),
      B (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s)
        (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s)) (atTop ×ˢ l) V := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨r, hr0, hr⟩ := exists_real_le hδ2
  obtain ⟨M₀, -, H⟩ := hX.exists_bartlett_bracket hc hI B (ε := r * (ε / 2)) (by positivity)
  obtain ⟨L, hL, hL'⟩ := ((eventually_ge_atTop M₀).and
    (hV (ε / 2) (half_pos hε) (δ / 2) hδ2)).exists
  filter_upwards [H L hL, hL'.prod_inr atTop] with p h1 h2
  have hd := (hX.decomp p.2).subset (Finset.filter_subset (· < (m p.2 : ℤ)) (I p.2))
  have hMd := fun s => memLp_antidiagonalSum (hX.decomp p.2) (lagRange p.1) s
  have i1 := (integrable_finsetSum (Finset.Ico (0 : ℤ) (m p.2)) fun s _ =>
    integrable_bilin B (hMd s) (hMd s)).sub
    (integrable_weightedForm (fun t s => bartlett L (s - t)) B hd.memLp hd.memLp)
  have m1 := (meas_ge_le_ofReal_integral_div i1 (half_pos hε)).trans ((ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ (half_pos hε)).2 (h1 _ (Int.natCast_nonneg _)))).trans hr)
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add m1 h2).trans (ENNReal.add_halves δ).le))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Pi.sub_apply] at hcon hω
  have h3 := norm_sub_le_norm_sub_add_norm_sub (∑ s ∈ Finset.Ico (0 : ℤ) (m p.2),
      B (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s)
        (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s))
    (weightedForm ((I p.2).filter (· < (m p.2 : ℤ))) (fun t s => bartlett L (s - t))
      B (fun t => X p.2 t ω) fun t => X p.2 t ω) (V ω)
  linarith [hcon.1, hcon.2]

/-- **Functional central limit theorem for short-range dependent arrays, stable form.** Let `X n t`,
`t ∈ I n ⊆ [0, ∞)`, satisfy the short-range dependence condition with sizes `c n t` that tend to zero
uniformly in `t`, and let `T n` be clocks that increase with `t ∈ [0, 1]`. Suppose that, for every `t`
and `v`, the Bartlett estimators of the long-run variance of `⟪v, X n s⟫`, `s < T n t`, converge in
probability to `Q t v`, first in `n` and then in the number of lags. The variance process `Q` can be
random; it is measurable for the limit σ-field and has continuous paths. Then every continuous process
that is uniformly close in probability to `t ↦ ∑_{s < T n t} X n s` converges in `C([0, 1], E)`, stably
relative to the limit σ-field, to the Gaussian martingale with variance process `Q`. -/
theorem IsShortRangeDecomp.stableTendsto [l.IsCountablyGenerated]
    (hX : IsShortRangeDecomp l (fun _ => μ) ℱ I b S c X D) (hc : UniformlyNegligible l I c)
    (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t) {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n))
    {Q : unitInterval → E → Ω → ℝ}
    (hQm : ∀ t v, StronglyMeasurable[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l] (Q t v))
    (hQc : ∀ v, ∀ᵐ ω ∂μ, Continuous fun t => Q t v ω)
    (hQ : ∀ t v, HasLongRunLimit l (fun _ => μ) (fun n => (I n).filter (· < (T n t : ℤ))) X
      (directionForm v) fun _ => Q t v)
    {κ : Kernel[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l, ContinuousMap.measurableSpace] Ω
      C(unitInterval, E)} [IsMarkovKernel κ] (hκ : IsGaussianMartingaleKernel μ κ Q)
    {Z : ι → Ω → C(unitInterval, E)} (hZm : ∀ n, AEMeasurable (Z n) μ)
    (hZ : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (I n) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    StableTendsto μ Z l κ := by
  -- the limit is taken along `atTop ×ˢ l`
  suffices h : StableTendsto μ (fun p : ℕ × ι => Z p.2) (atTop ×ˢ l) κ by
    intro f Y hY hYm
    have := h f Y hY hYm
    have h1 := (tendsto_map'_iff (f := fun n => ∫ ω, Y ω * f (Z n ω) ∂μ) (g := Prod.snd)).2 this
    rwa [map_snd_prod] at h1
  have hlim := limitSigmaAlgebra_comp_snd (l := l) fun n => precedingFiltration (ℱ n)
  generalize limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l = m₀ at hQm κ hlim
  subst hlim
  let M : ℕ × ι → ℕ → Ω → E := fun p r ω => antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) r
  have hMm : ∀ (p : ℕ × ι) r, StronglyMeasurable[precedingFiltration (ℱ p.2) (r + 1)] (M p r) := fun p r => by
    have h := stronglyMeasurable_antidiagonalSum (hX.decomp p.2) (lagRange p.1) r
    rw [precedingFiltration_apply, show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring]
    exact h
  have hM2 : ∀ (p : ℕ × ι) r, MemLp (M p r) 2 μ := fun p r => memLp_antidiagonalSum (hX.decomp p.2) _ r
  have hMs : ∀ (p : ℕ × ι) ω t, ∑ r ∈ Finset.range (T p.2 t), M p r ω = ∑ s ∈ Finset.Ico (0 : ℤ) (T p.2 t),
      antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s := fun p ω t =>
    sum_range_eq_sum_Ico (fun s => antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s) _
  refine stableTendsto_of_stopping (X := M) (K := fun p => T p.2 1) (T := fun p t _ => T p.2 t) hMm
    (fun p r => (hM2 p r).integrable one_le_two) (fun p r => condExp_antidiagonalSum (hX.decomp p.2) _ r) ?_
    (fun p t j => MeasurableSet.const _) (fun p _ => hT p.2) (fun p _ => le_rfl) hQm hQc ?_ hκ
    (fun p => hZm p.2) ?_
  · -- the Lindeberg condition
    intro ε hε
    rw [← tendstoInProb_iff_tendstoInMeasure]
    have hi : ∀ (p : ℕ × ι) r, Integrable ({ω | ε < ‖M p r ω‖}.indicator fun ω => ‖M p r ω‖) μ :=
      fun p r => integrable_indicator_norm ((hM2 p r).integrable one_le_two) ε
    refine TendstoInProb.of_tendsto_integral_norm (fun p => integrable_finsetSum _ fun r _ =>
      integrable_condExp) ?_
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hX.eventually_sum_setIntegral_antidiagonalSum_le hc hε (η := ε * η / 2) (by positivity)]
      with p hp
    have h1 : ∫ ω, ‖compensator (fun r => {ω | ε < ‖M p r ω‖}.indicator fun ω => ‖M p r ω‖)
        (precedingFiltration (ℱ p.2)) μ (T p.2 1) ω‖ ∂μ ≤
        ∑ r ∈ Finset.range (T p.2 1), ε⁻¹ * ∫ ω in {ω | ε < ‖M p r ω‖}, ‖M p r ω‖ ^ 2 ∂μ := by
      refine (integral_norm_sum_le _ fun r _ => integrable_condExp).trans (Finset.sum_le_sum fun r _ => ?_)
      refine (integral_norm_condExp_le _).trans ?_
      obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite (hM2 p r) ε
      rw [e1, ← integral_const_mul]
      refine integral_mono (hi p r).norm (i1.const_mul _) fun ω => ?_
      by_cases h : ε < ‖M p r ω‖
      · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ite_true, norm_norm]
        rw [le_inv_mul_iff₀ hε]
        nlinarith [norm_nonneg (M p r ω)]
      · simp [h]
    have h2 := hp (Finset.Ico (0 : ℤ) (T p.2 1))
    rw [← sum_range_eq_sum_Ico (fun s => ∫ ω in {ω | ε < ‖antidiagonalSum (I p.2) (lagRange p.1)
      (fun t j => D p.2 t j ω) s‖}, ‖antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s‖ ^ 2 ∂μ)]
      at h2
    rw [← Finset.mul_sum] at h1
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (inv_pos.2 hε).le)
    have h4 : ε⁻¹ * (ε * η / 2) = η / 2 := by field_simp
    linarith
  · -- the quadratic variation
    intro t v
    refine (hX.tendstoInMeasure_quadraticVariation hc hI (hQ t v)).congr_left fun p =>
      ae_of_all _ fun ω => ?_
    rw [← sum_range_eq_sum_Ico (fun s => directionForm v
      (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s)
      (antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [directionForm_apply, real_inner_comm, sq]
  · -- the partial sums
    intro ε hε
    have h1 := hX.tendsto_measure_sum_antidiagonalSum hc hI (half_pos hε)
    have h2 := (hZ (ε / 2) (half_pos hε)).comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := l))
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le)
      fun p => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
    obtain ⟨t, ht⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    have h4 := hcon.1 (T p.2 t) (Int.natCast_nonneg _)
    have h5 := hcon.2 t
    rw [hMs] at ht
    rw [← dist_eq_norm, dist_comm] at h4
    linarith [dist_triangle (Z p.2 ω t) (prefixSum (I p.2) (fun s => X p.2 s ω) (T p.2 t))
      (∑ s ∈ Finset.Ico (0 : ℤ) (T p.2 t), antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s)]

end FunctionalLimit
