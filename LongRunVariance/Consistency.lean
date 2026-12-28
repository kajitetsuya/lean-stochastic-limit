/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Comparison
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Consistency of estimators of the long-run variance

The estimator `∑ₜ ∑ₛ w n t s • B (X n t) (X n s)` is consistent for `∑ₜ ∑ₛ E B (X n t) (X n s)`, for
every admissible weighting scheme, as soon as the sample autocovariances at each fixed lag satisfy a law
of large numbers. The target need not converge, and the condition on the bandwidth enters only through
the Hilbert-Schmidt norm of the weights. With `B x y = x ⊗ y` (the outer product) this is the estimator
of the covariance matrix of `∑ₜ X n t`; with an inner product it is the trace.

## Main definitions

* `lagForm I h B x = ∑_{t, t + h ∈ I} B (x t) (x (t + h))`.
* `TendstoInProb μ Z l`: `Z n → 0` in probability, for rows on different probability spaces.

## Main results

* `ShortRange.tendsto_integral_norm_sub_rowSumCovariance`: consistency in `L¹`.
* `ShortRange.tendstoInProb_sub_rowSumCovariance`: consistency in probability.
* `ShortRange.tendstoInProb_sub_of_lag`: if the sample autocovariances are close to variables `Γ n h`,
  possibly random, and the Bartlett sums of these are close to `V n`, the estimator is close to `V n`.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

/-! ### Convergence in probability to zero -/

section InProb

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} {G G' : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G']

/-- `Z n → 0` in probability along `l`; the variables `Z n` can live on different spaces. -/
def TendstoInProb (μ : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → G) (l : Filter ι) : Prop :=
  ∀ ε > 0, Tendsto (fun n => μ n {ω | ε ≤ ‖Z n ω‖}) l (𝓝 0)

/-- On one space, `TendstoInProb` is convergence in measure to zero. -/
theorem tendstoInProb_iff_tendstoInMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Z : ι → Ω → G} : TendstoInProb (fun _ => μ) Z l ↔ TendstoInMeasure μ Z l 0 := by
  rw [tendstoInMeasure_iff_norm]
  simp [TendstoInProb]

theorem TendstoInProb.of_forall_exists_le {Z : ∀ n, Ω n → G}
    (h : ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ n in l, μ n {ω | ε ≤ ‖Z n ω‖} ≤ δ) : TendstoInProb μ Z l :=
  fun ε hε => ENNReal.tendsto_nhds_zero.2 fun δ hδ => h ε hε δ hδ

theorem TendstoInProb.mono {Z : ∀ n, Ω n → G} {Z' : ∀ n, Ω n → G'} (hZ : TendstoInProb μ Z l)
    (h : ∀ᶠ n in l, ∀ᵐ ω ∂μ n, ‖Z' n ω‖ ≤ ‖Z n ω‖) : TendstoInProb μ Z' l := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hZ ε hε)
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono_ae ?_
  filter_upwards [hn] with ω h1 h2
  exact le_trans h2 h1

theorem TendstoInProb.add {Z Z' : ∀ n, Ω n → G} (hZ : TendstoInProb μ Z l)
    (hZ' : TendstoInProb μ Z' l) : TendstoInProb μ (fun n ω => Z n ω + Z' n ω) l := by
  intro ε hε
  have h := (hZ (ε / 2) (half_pos hε)).add (hZ' (ε / 2) (half_pos hε))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc hω
  linarith [norm_add_le (Z n ω) (Z' n ω)]

theorem TendstoInProb.neg {Z : ∀ n, Ω n → G} (hZ : TendstoInProb μ Z l) :
    TendstoInProb μ (fun n ω => -Z n ω) l := by
  simpa [TendstoInProb] using hZ

theorem TendstoInProb.sub {Z Z' : ∀ n, Ω n → G} (hZ : TendstoInProb μ Z l)
    (hZ' : TendstoInProb μ Z' l) : TendstoInProb μ (fun n ω => Z n ω - Z' n ω) l := by
  simpa only [sub_eq_add_neg] using hZ.add hZ'.neg

theorem tendstoInProb_const {a : ι → G} (ha : Tendsto a l (𝓝 0)) :
    TendstoInProb μ (fun n _ => a n) l := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 ha).eventually (gt_mem_nhds hε)] with n hn
  simp [not_le.2 hn]

theorem TendstoInProb.finsetSum {β : Type*} (J : Finset β) {Z : β → ∀ n, Ω n → G}
    (h : ∀ j ∈ J, TendstoInProb μ (Z j) l) : TendstoInProb μ (fun n ω => ∑ j ∈ J, Z j n ω) l := by
  classical
  induction J using Finset.induction_on with
  | empty => simpa using tendstoInProb_const (μ := μ) (l := l) (a := fun _ => (0 : G)) tendsto_const_nhds
  | insert j J hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem TendstoInProb.const_smul [NormedSpace ℝ G] {Z : ∀ n, Ω n → G} (hZ : TendstoInProb μ Z l)
    (a : ℝ) : TendstoInProb μ (fun n ω => a • Z n ω) l := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hZ (ε / (|a| + 1)) (by positivity)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs] at hω ⊢
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (Z n ω)]

/-- Markov's inequality: `L¹` convergence implies convergence in probability. -/
theorem meas_ge_le_ofReal_integral_div {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {Z : Ω → G}
    (hZ : Integrable Z μ) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ε ≤ ‖Z ω‖} ≤ ENNReal.ofReal ((∫ ω, ‖Z ω‖ ∂μ) / ε) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := μ) hZ.norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (ENNReal.ofReal ε)
  have h2 : {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal ‖Z ω‖} = {ω | ε ≤ ‖Z ω‖} := by
    ext ω; exact ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hZ.norm (.of_forall fun _ => norm_nonneg _)] at h1
  rw [ENNReal.ofReal_div_of_pos hε, ENNReal.le_div_iff_mul_le (.inl (by simpa using hε)) (.inl (by simp)),
    mul_comm]
  exact h1

theorem TendstoInProb.of_tendsto_integral_norm {Z : ∀ n, Ω n → G} (hZ : ∀ n, Integrable (Z n) (μ n))
    (h : Tendsto (fun n => ∫ ω, ‖Z n ω‖ ∂μ n) l (𝓝 0)) : TendstoInProb μ Z l := by
  intro ε hε
  have h1 : Tendsto (fun n => ENNReal.ofReal ((∫ ω, ‖Z n ω‖ ∂μ n) / ε)) l (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h.div_const ε)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => meas_ge_le_ofReal_integral_div (hZ n) hε

end InProb

/-! ### Sample autocovariances -/

section Lag

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The sum of `B (x t) (x (t + h))` over `t` with `t ∈ I` and `t + h ∈ I`. -/
def lagForm (I : Finset ℤ) (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G) (x : ℤ → E) : G :=
  ∑ t ∈ I, if t + h ∈ I then B (x t) (x (t + h)) else 0

/-- A form with weights `a (s - t)` that vanish for `|s - t| ≥ M` is a combination of the sample
autocovariances. -/
theorem weightedForm_eq_sum_lagForm (I : Finset ℤ) {a : ℤ → ℝ} {M : ℕ}
    (ha : ∀ h : ℤ, (M : ℤ) ≤ |h| → a h = 0) (B : E →L[ℝ] E →L[ℝ] G) (x : ℤ → E) :
    weightedForm I (fun t s => a (s - t)) B x x =
      ∑ h ∈ Finset.Ioo (-M : ℤ) M, a h • lagForm I h B x := by
  classical
  simp only [lagForm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  symm
  simp only [smul_ite, smul_zero]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter_ne_zero (s := I)]
  refine Finset.sum_bij_ne_zero (fun h _ _ => t + h) ?_ ?_ ?_ ?_
  · intro h h1 h2
    simp only [Finset.mem_filter] at h1 ⊢
    exact ⟨h1.2, by simpa using h2⟩
  · intro h _ _ h' _ _ e; simpa using e
  · intro s h1 h2
    rw [Finset.mem_filter] at h1
    refine ⟨s - t, ?_, by simpa using h2, by ring⟩
    rw [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨?_, by simpa using h1.1⟩
    by_contra hc
    have : a (s - t) = 0 := ha _ (by rw [le_abs]; omega)
    exact h2 (by simp [this])
  · intro h _ _; simp

end Lag

/-! ### Consistency -/

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The long-run covariance `∑ₜ ∑ₛ E B (X t) (X s)` of a row: the covariance form of `∑ₜ X t` when the
variables have mean zero, as they do under `ShortRange`. -/
noncomputable def rowSumCovariance {Ω : Type*} {mΩ : MeasurableSpace Ω} (μ : Measure Ω) (I : Finset ℤ)
    (B : E →L[ℝ] E →L[ℝ] G) (X : ℤ → Ω → E) : G :=
  ∑ t ∈ I, ∑ s ∈ I, ∫ ω, B (X t ω) (X s ω) ∂μ

omit [CompleteSpace E] in
/-- The target is the mean of `B (∑ₜ X t) (∑ₜ X t)`. -/
theorem rowSumCovariance_eq_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {I : Finset ℤ}
    (B : E →L[ℝ] E →L[ℝ] G) {X : ℤ → Ω → E} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) :
    rowSumCovariance μ I B X = ∫ ω, B (∑ t ∈ I, X t ω) (∑ t ∈ I, X t ω) ∂μ := by
  have h := integral_weightedForm (fun _ _ => 1) B hX hX
  simp only [one_smul] at h
  rw [rowSumCovariance, ← h]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp [weightedForm, map_sum, _root_.sum_apply]
  exact Finset.sum_comm

theorem integrable_lagForm {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {I : Finset ℤ}
    (h : ℤ) (B : E →L[ℝ] E →L[ℝ] G) {X : ℤ → Ω → E} (hX : ∀ t ∈ I, MemLp (X t) 2 μ) :
    Integrable (fun ω => lagForm I h B fun t => X t ω) μ := by
  refine integrable_finsetSum _ fun t ht => ?_
  by_cases hh : t + h ∈ I
  · simpa only [hh, ite_true] using
      memLp_one_iff_integrable.1 (B.memLp_of_bilin 1 (hX t ht) (hX _ hh))
  · simp [hh]

namespace ShortRange

variable {X : ∀ n, ℤ → Ω n → E}

/-- **Consistency through fixed lags.** Suppose that the sample autocovariances are close in
probability to variables `Γ n h`, possibly random, and that the Bartlett sums of the `Γ n h` with `M`
lags approach `V n`, first in `n` and then in `M`. Then the estimator is close to `V n` in probability,
for every admissible weighting scheme. This form applies when the long-run variance is random, for
example for stationary processes that are not ergodic. -/
theorem tendstoInProb_sub_of_lag (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G)
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C)
    {Γ : ∀ n, ℤ → Ω n → G} {V : ∀ n, Ω n → G}
    (hΓ : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) - Γ n h ω) l)
    (hV : ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ M : ℕ in atTop, ∀ᶠ n in l,
      μ n {ω | ε ≤ ‖∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • Γ n h ω - V n ω‖} ≤ δ) :
    TendstoInProb μ (fun n ω => weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
      V n ω) l := by
  refine TendstoInProb.of_forall_exists_le fun ε hε δ hδ => ?_
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ', hδ', hδδ⟩ : ∃ δ' : ℝ≥0∞, 0 < δ' ∧ δ' + δ' + δ' ≤ δ :=
    ⟨δ / 3, ENNReal.div_pos hδ.ne' (by simp), (ENNReal.add_thirds δ).le⟩
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ' := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ'
    exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  obtain ⟨M₀, hM₀, H⟩ := hX.exists_bartlett_approx B hC hw (ε := r * (ε / 3)) (by positivity)
  obtain ⟨M, hM1, hM2⟩ := ((eventually_ge_atTop M₀).and (hV _ hε3 δ' hδ')).exists
  have hMpos : 0 < M := hM₀.trans_le hM1
  have hsum : TendstoInProb μ (fun n ω => ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h •
      (lagForm (I n) h B (fun t => X n t ω) - Γ n h ω)) l :=
    TendstoInProb.finsetSum _ fun h _ => (hΓ h).const_smul _
  filter_upwards [H M hM1, hM2, (hsum _ hε3).eventually (gt_mem_nhds hδ')] with n h1 h2 h3
  have hm := hX.memLp n
  have i1 := (integrable_weightedForm (w n) B hm hm).sub
    (integrable_weightedForm (fun t s => bartlett M (s - t)) B hm hm)
  have m1 := (meas_ge_le_ofReal_integral_div i1 hε3).trans ((ENNReal.ofReal_le_ofReal
    ((div_le_iff₀ hε3).2 h1.1)).trans hr)
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add m1 h3.le)) h2).trans hδδ))
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Pi.sub_apply] at hc hω
  rw [weightedForm_eq_sum_lagForm (I n) (fun h hh => bartlett_eq_zero hMpos hh) B] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have e : weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) - V n ω =
      (weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
        ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • lagForm (I n) h B fun t => X n t ω) +
      ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • (lagForm (I n) h B (fun t => X n t ω) - Γ n h ω) +
      (∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • Γ n h ω - V n ω) := by
    simp only [smul_sub, Finset.sum_sub_distrib]; abel
  rw [e] at hω
  have := norm_add₃_le (a := weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
      ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • lagForm (I n) h B fun t => X n t ω)
    (b := ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h •
      (lagForm (I n) h B (fun t => X n t ω) - Γ n h ω))
    (c := ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • Γ n h ω - V n ω)
  linarith

theorem integral_bartlett_eq (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G) {M : ℕ} (hM : 0 < M)
    (n : ι) : ∫ ω, weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
        (fun t => X n t ω) ∂μ n =
      ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n := by
  simp_rw [weightedForm_eq_sum_lagForm (I n) (fun h hh => bartlett_eq_zero hM hh) B]
  rw [integral_finsetSum (f := fun h ω => bartlett M h • lagForm (I n) h B fun t => X n t ω) _
    fun h _ => (integrable_lagForm h B (hX.memLp n)).smul _]
  exact Finset.sum_congr rfl fun h _ => integral_smul _ _

/-- **Consistency in probability.** If the sample autocovariances at each fixed lag satisfy a weak law
of large numbers, every admissible weighting scheme gives a consistent estimator of
`∑ₜ ∑ₛ E B (X t) (X s)`. The target need not converge. -/
theorem tendstoInProb_sub_rowSumCovariance (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G)
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C)
    (hlag : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) l) :
    TendstoInProb μ (fun n ω => weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
      rowSumCovariance (μ n) (I n) B (X n)) l := by
  refine hX.tendstoInProb_sub_of_lag B hC hw hlag fun ε hε δ hδ => ?_
  obtain ⟨M₀, hM₀, H⟩ := hX.exists_bartlett_approx B hC hw (half_pos hε)
  filter_upwards [eventually_ge_atTop M₀] with M hM
  filter_upwards [H M hM] with n hn
  have h1 := hn.2
  rw [hX.integral_bartlett_eq B (hM₀.trans_le hM) n] at h1
  have : {ω : Ω n | ε ≤ ‖∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h •
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n - rowSumCovariance (μ n) (I n) B (X n)‖} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    have h2 : ε ≤ ε / 2 := le_trans hω h1
    linarith
  rw [this, measure_empty]
  exact zero_le

/-- **Consistency in `L¹`.** -/
theorem tendsto_integral_norm_sub_rowSumCovariance (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G)
    {w : ι → ℤ → ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw : AdmissibleWeights l I c w C)
    (hlag : ∀ h, Tendsto (fun n => ∫ ω, ‖lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n‖ ∂μ n) l (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
      rowSumCovariance (μ n) (I n) B (X n)‖ ∂μ n) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨M, hM, H⟩ := hX.exists_bartlett_approx B hC hw hε4
  have hsum : Tendsto (fun n => ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h *
      ∫ ω, ‖lagForm (I n) h B (fun t => X n t ω) - ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n‖ ∂μ n)
      l (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Ioo (-M : ℤ) M) fun h _ => (hlag h).const_mul (bartlett M h)
  filter_upwards [H M le_rfl, hsum.eventually (gt_mem_nhds hε4)] with n h1 h2
  have hm := hX.memLp n
  have i0 := integrable_weightedForm (w n) B hm hm
  have iM := integrable_weightedForm (fun t s => bartlett M (s - t)) B hm hm
  have iL : ∀ h, Integrable (fun ω => bartlett M h • (lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n)) (μ n) := fun h =>
    ((integrable_lagForm h B hm).sub (integrable_const _)).smul _
  have h3 := h1.2
  rw [hX.integral_bartlett_eq B hM n] at h3
  set T := rowSumCovariance (μ n) (I n) B (X n) with hT
  set A := ∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n
  have e : ∀ ω, weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) - T =
      (weightedForm (I n) (w n) B (fun t => X n t ω) (fun t => X n t ω) -
        weightedForm (I n) (fun t s => bartlett M (s - t)) B (fun t => X n t ω) (fun t => X n t ω)) +
      (∑ h ∈ Finset.Ioo (-M : ℤ) M, bartlett M h • (lagForm (I n) h B (fun t => X n t ω) -
        ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) + (A - T)) := by
    intro ω
    rw [weightedForm_eq_sum_lagForm (I n) (fun h hh => bartlett_eq_zero hM hh) B]
    simp only [smul_sub, Finset.sum_sub_distrib, A]; abel
  simp_rw [e]
  have k1 := integral_norm_add_le (i0.sub iM) ((integrable_finsetSum (Finset.Ioo (-M : ℤ) M)
    fun h _ => iL h).add (integrable_const (A - T)))
  have k2 := integral_norm_add_le (integrable_finsetSum (Finset.Ioo (-M : ℤ) M) fun h _ => iL h)
    (integrable_const (A - T))
  have k3 := integral_norm_sum_le (Finset.Ioo (-M : ℤ) M) fun h _ => iL h
  simp only [norm_smul, integral_const_mul, Real.norm_of_nonneg (bartlett_nonneg _ _)] at k3
  simp only [Pi.sub_apply, Pi.add_apply, integral_const, probReal_univ, one_smul] at k1 k2
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have h4 : ‖A - T‖ ≤ ε / 4 := h3
  linarith [h1.1]

end ShortRange

end LongRunVariance
