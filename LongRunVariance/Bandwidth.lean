/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Plugin
import LongRunVariance.Windows

/-!
# Data-dependent bandwidths

The bandwidth is `γ n * α n ω`, where `γ n` is not random and `α n ω` is bounded and bounded away from zero
in probability. Nothing else is assumed about `α`: it can depend on the data in any way, it need not
converge, and it need not be measurable. This covers the plug-in rules of Andrews (1991) and of Newey and
West (1994) when the estimated constant stays in a compact subset of `(0, ∞)` with probability close to one.

## Main results

* `IsRegularLagWindow.exists_modulus`: the spectral densities at two nearby bandwidths differ by at most an
  integrable function with a small integral.
* `ShortRange.tendstoInProb_bandwidth_sub`: the estimator with a data-dependent bandwidth is equivalent to
  the one with bandwidth `γ n`, also with estimated scores.
* `IsRegularLagWindow.tendstoInProb_bandwidth_sub_rowSumCovariance`: **consistency with estimated scores and a
  data-dependent bandwidth**.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace LongRunVariance

namespace IsRegularLagWindow

variable {k ψ : ℝ → ℝ}

/-- One integrable envelope for the spectral densities at all the bandwidths in `[a, a⁻¹]`. -/
theorem exists_envelope (hk : IsRegularLagWindow k ψ) {a : ℝ} (ha : 0 < a) :
    ∃ e : ℝ → ℝ, Integrable e ∧ (∀ ξ, 0 ≤ e ξ) ∧ ∀ α ∈ Icc a a⁻¹, ∀ ξ, |α * ψ (α * ξ)| ≤ e ξ := by
  obtain ⟨e, hei, he⟩ := hk.envelope a ha
  refine ⟨fun ξ => a⁻¹ * |e ξ|, hei.abs.const_mul _, fun ξ => by positivity, fun α hα ξ => ?_⟩
  rw [abs_mul, abs_of_pos (ha.trans_le hα.1)]
  exact mul_le_mul hα.2 ((he α hα ξ).trans (le_abs_self _)) (abs_nonneg _) (by positivity)

theorem exists_modulus (hk : IsRegularLagWindow k ψ) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ → ℝ, Integrable m ∧ (∀ ξ, 0 ≤ m ξ) ∧ ∫ ξ, m ξ ≤ ε ∧ ∃ η > 0, ∀ α ∈ Icc a a⁻¹,
      ∀ β ∈ Icc a a⁻¹, |α - β| < η → ∀ ξ, |α * ψ (α * ξ) - β * ψ (β * ξ)| ≤ m ξ := by
  obtain ⟨e, hei, he0, he⟩ := hk.exists_envelope ha
  have hI : ∀ j : ℕ, MeasurableSet (Icc (-(j : ℝ)) j) := fun j => measurableSet_Icc
  have h1 : Tendsto (fun j : ℕ => ∫ ξ, (Icc (-(j : ℝ)) j)ᶜ.indicator (fun ξ => 2 * e ξ) ξ) atTop (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_of_dominated_convergence (fun ξ => 2 * e ξ)
      (fun j => ((hei.const_mul 2).indicator (hI j).compl).aestronglyMeasurable) (hei.const_mul 2)
      (fun j => .of_forall fun ξ => ?_) (.of_forall fun ξ => ?_)
    · refine (norm_indicator_le_norm_self _ _).trans (le_of_eq ?_)
      rw [Real.norm_of_nonneg (by linarith [he0 ξ])]
    · obtain ⟨j₀, hj₀⟩ := exists_nat_ge |ξ|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop j₀] with j hj
      have : ξ ∈ Icc (-(j : ℝ)) j := abs_le.1 (hj₀.trans (Nat.cast_le.2 hj))
      rw [indicator_of_notMem (notMem_compl_iff.2 this)]
  obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds (half_pos hε))).exists
  set κ : ℝ := ε / (4 * (j + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  have i1 : Integrable ((Icc (-(j : ℝ)) j).indicator fun _ => κ) :=
    (integrable_indicator_iff (hI j)).2 (integrableOn_const (by simp))
  have i2 : Integrable ((Icc (-(j : ℝ)) j)ᶜ.indicator fun ξ => 2 * e ξ) :=
    (hei.const_mul 2).indicator (hI j).compl
  refine ⟨fun ξ => (Icc (-(j : ℝ)) j).indicator (fun _ => κ) ξ +
    (Icc (-(j : ℝ)) j)ᶜ.indicator (fun ξ => 2 * e ξ) ξ, i1.add i2, fun ξ => ?_, ?_, ?_⟩
  · exact add_nonneg (indicator_nonneg (fun _ _ => hκ0.le) _)
      (indicator_nonneg (fun ξ _ => by linarith [he0 ξ]) _)
  · rw [integral_add i1 i2, integral_indicator_const _ (hI j)]
    have h2 : volume.real (Icc (-(j : ℝ)) j) • κ ≤ ε / 2 := by
      rw [Real.volume_real_Icc_of_le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]), smul_eq_mul, hκ,
        mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith
  have hF : Continuous fun p : ℝ × ℝ => p.1 * ψ (p.1 * p.2) := by
    have := hk.continuous
    fun_prop
  have hu := (isCompact_Icc (a := a) (b := a⁻¹)).prod (isCompact_Icc (a := -(j : ℝ)) (b := j))
    |>.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨η, hη0, hη⟩ := Metric.uniformContinuousOn_iff.1 hu κ hκ0
  refine ⟨η, hη0, fun α hα β hβ hαβ ξ => ?_⟩
  by_cases hξ : ξ ∈ Icc (-(j : ℝ)) j
  · have := hη (α, ξ) ⟨hα, hξ⟩ (β, ξ) ⟨hβ, hξ⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hαβ)
    beta_reduce
    rw [indicator_of_mem hξ, indicator_of_notMem (notMem_compl_iff.2 hξ), add_zero]
    exact this.le
  · beta_reduce
    rw [indicator_of_notMem hξ, indicator_of_mem (show ξ ∈ (Icc (-(j : ℝ)) j)ᶜ from hξ), zero_add]
    exact (abs_sub _ _).trans (by linarith [he α hα ξ, he β hβ ξ])

end IsRegularLagWindow

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)}

theorem TendstoInProb.of_approx {G : Type*} [NormedAddCommGroup G] {Z : ∀ n, Ω n → G}
    (h : ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ → ∃ Y : ∀ n, Ω n → ℝ, TendstoInProb μ Y l ∧
      ∀ᶠ n in l, μ n {ω | ‖Y n ω‖ + ε < ‖Z n ω‖} ≤ δ) : TendstoInProb μ Z l := by
  refine .of_forall_exists_le fun ε hε δ hδ => ?_
  have hδ2 := ENNReal.half_pos hδ.ne'
  obtain ⟨Y, hY, hYZ⟩ := h (ε / 3) (by positivity) (δ / 2) hδ2
  filter_upwards [hYZ, (hY (ε / 3) (by positivity)).eventually (ge_mem_nhds hδ2)] with n h1 h2
  refine le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
  intro ω (hω : ε ≤ ‖Z n ω‖)
  by_contra hc
  have hc' : ¬ (‖Y n ω‖ + ε / 3 < ‖Z n ω‖ ∨ ε / 3 ≤ ‖Y n ω‖) := hc
  rw [not_or, not_lt, not_le] at hc'
  linarith

theorem TendstoInProb.norm {G : Type*} [NormedAddCommGroup G] {Z : ∀ n, Ω n → G}
    (h : TendstoInProb μ Z l) : TendstoInProb μ (fun n ω => ‖Z n ω‖) l :=
  h.mono (.of_forall fun _ => .of_forall fun _ => (norm_norm _).le)

variable [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {X X' : ∀ n, ℤ → Ω n → E}
  {k ψ : ℝ → ℝ} {γ r N : ι → ℝ}

/-- `α n` is bounded and bounded away from zero in probability. -/
def BoundedRatioInProb (μ : ∀ n, Measure (Ω n)) (α : ∀ n, Ω n → ℝ) (l : Filter ι) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in l, μ n {ω | α n ω ∉ Icc a a⁻¹} ≤ δ

/-- The kernel estimator at the bandwidth `γ`. -/
noncomputable def kernelEstimator (k : ℝ → ℝ) (I : Finset ℤ) (B : E →L[ℝ] E →L[ℝ] G) (γ : ℝ)
    (x : ℤ → E) : G :=
  weightedForm I (fun t s => k (((t : ℝ) - s) / γ)) B x x

theorem kernelEstimator_scale (hk : IsLagWindow k ψ) (I : Finset ℤ) (B : E →L[ℝ] E →L[ℝ] G) (γ : ℝ)
    {α : ℝ} (hα : 0 < α) (x : ℤ → E) :
    kernelEstimator k I B (γ * α) x = weightedForm I (fun t s : ℤ =>
      cosTransform (fun ξ => α * ψ (α * ξ)) ((t : ℝ) / γ - s / γ)) B x x := by
  rw [kernelEstimator]
  congr 1; ext t s
  rw [← (hk.scale hα).eq_cosTransform, ← sub_div, div_div]

/-- **A data-dependent bandwidth is as good as a fixed one**, with the true scores. -/
theorem ShortRange.tendstoInProb_bandwidth_sub (hX : ShortRange l μ I c X) (hk : IsRegularLagWindow k ψ)
    (B : E →L[ℝ] E →L[ℝ] G) (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0)) {α : ∀ n, Ω n → ℝ} (hα : BoundedRatioInProb μ α l) :
    TendstoInProb μ (fun n ω => kernelEstimator k (I n) B (γ n * α n ω) (fun t => X n t ω) -
      kernelEstimator k (I n) B (γ n) fun t => X n t ω) l := by
  obtain ⟨T, hT0, hT⟩ := hX.exists_integral_spectralGramSum_le
  obtain ⟨S, -, hS⟩ := hX.exists_sum_le
  have hkw := hk.isLagWindow
  -- each fixed bandwidth
  have hfix : ∀ β : ℝ, 0 < β → TendstoInProb μ (fun n ω =>
      kernelEstimator k (I n) B (γ n * β) (fun t => X n t ω) -
      kernelEstimator k (I n) B (γ n) fun t => X n t ω) l := by
    intro β hβ
    have h1 := hkw.admissibleWeights (I := I) (l := l) hS hr hγ hγr
    have h2 := (hkw.scale hβ).admissibleWeights (I := I) (l := l) hS hr hγ hγr
    have h3 := hX.tendsto_integral_norm_sub B (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _) h2.schur h1.schur h2.weightedHilbertSchmidtSq h1.weightedHilbertSchmidtSq
      (fun h ε hε => by
        filter_upwards [h1.nearDiagonal h _ (half_pos hε), h2.nearDiagonal h _ (half_pos hε)]
          with n h4 h5 t ht s hs hts
        have e1 := abs_le.1 (h4 t ht s hs hts)
        have e2 := abs_le.1 (h5 t ht s hs hts)
        rw [sub_zero, abs_le]
        constructor <;> linarith [e1.1, e1.2, e2.1, e2.2])
    have h4 := TendstoInProb.of_tendsto_integral_norm (fun n =>
      (integrable_weightedForm _ B (hX.memLp n) (hX.memLp n)).sub
        (integrable_weightedForm _ B (hX.memLp n) (hX.memLp n))) h3
    simp only [div_div] at h4
    exact h4
  refine .of_approx fun ε hε δ hδ => ?_
  have hδ2 := ENNReal.half_pos hδ.ne'
  obtain ⟨a, ha, hαa⟩ := hα (δ / 2) hδ2
  -- the modulus of continuity in the bandwidth
  obtain ⟨ρ, hρ0, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ENNReal.ofReal (ρ * T / (ε / (‖B‖ + 1))) ≤ δ / 2 := by
    have h1 : Tendsto (fun ρ : ℝ => ENNReal.ofReal (ρ * T / (ε / (‖B‖ + 1)))) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ρ : ℝ => ρ * T / (ε / (‖B‖ + 1))) (𝓝 0) (𝓝 (0 * T / (ε / (‖B‖ + 1)))) :=
        (tendsto_id.mul_const T).div_const _
      simpa using ENNReal.tendsto_ofReal (this.mono_left nhdsWithin_le_nhds)
    obtain ⟨ρ, h2, h3⟩ := ((h1.eventually (ge_mem_nhds hδ2)).and self_mem_nhdsWithin).exists
    exact ⟨ρ, h3, h2⟩
  obtain ⟨m, hm, hm0, hmρ, η, hη0, hη⟩ := hk.exists_modulus ha hρ0
  obtain ⟨J, hJs, hJ⟩ := (isCompact_Icc (a := a) (b := a⁻¹)).elim_finite_subcover_image
    (b := Icc a a⁻¹) (c := fun β => Metric.ball β η) (fun _ _ => Metric.isOpen_ball)
    fun β hβ => mem_iUnion₂.2 ⟨β, hβ, Metric.mem_ball_self hη0⟩
  obtain ⟨hJf, hJc⟩ := hJ
  refine ⟨fun n ω => ∑ β ∈ hJf.toFinset, ‖kernelEstimator k (I n) B (γ n * β) (fun t => X n t ω) -
      kernelEstimator k (I n) B (γ n) fun t => X n t ω‖, .finsetSum _ fun β hβ =>
      (hfix β (ha.trans_le (hJs (hJf.mem_toFinset.1 hβ)).1)).norm, ?_⟩
  filter_upwards [hαa] with n h1
  obtain ⟨hi, hle⟩ := hT m hm hm0 n fun t : ℤ => (t : ℝ) / γ n
  have h2 : μ n {ω | ε / (‖B‖ + 1) ≤ ‖spectralGramSum (I n) (fun t : ℤ => (t : ℝ) / γ n) m
      fun t => X n t ω‖} ≤ δ / 2 := by
    refine (meas_ge_le_ofReal_integral_div hi (by positivity)).trans
      ((ENNReal.ofReal_le_ofReal ?_).trans hρ)
    gcongr
    exact hle.trans (mul_le_mul_of_nonneg_right hmρ hT0)
  refine le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
  intro ω hω
  rw [mem_ofPred_eq] at hω
  by_contra hc
  have hc' : ¬ (α n ω ∉ Icc a a⁻¹ ∨ ε / (‖B‖ + 1) ≤ ‖spectralGramSum (I n) (fun t : ℤ => (t : ℝ) / γ n) m
      fun t => X n t ω‖) := hc
  rw [not_or, not_not, not_le, Real.norm_of_nonneg (spectralGramSum_nonneg hm hm0 _ _ _)] at hc'
  obtain ⟨h3, h4⟩ := hc'
  obtain ⟨β, hβJ, hβ⟩ := mem_iUnion₂.1 (hJc h3)
  have hβa := hJs hβJ
  have hα0 : 0 < α n ω := ha.trans_le h3.1
  have hβ0 : 0 < β := ha.trans_le hβa.1
  have h5 : ‖kernelEstimator k (I n) B (γ n * α n ω) (fun t => X n t ω) -
      kernelEstimator k (I n) B (γ n * β) fun t => X n t ω‖ ≤ ε := by
    have hgα := (hkw.scale hα0).integrable
    have hgβ := (hkw.scale hβ0).integrable
    have h6 := norm_weightedForm_cosTransform_le (hgα.sub hgβ) hm (hη _ h3 _ hβa hβ) (I n)
      (fun t : ℤ => (t : ℝ) / γ n) B (fun t => X n t ω) fun t => X n t ω
    rw [← Real.mul_self_sqrt (spectralGramSum_nonneg hm hm0 _ _ _)] at h4
    rw [kernelEstimator_scale hkw _ _ _ hα0, kernelEstimator_scale hkw _ _ _ hβ0, ← weightedForm_sub]
    have e : ∀ x : ℝ, cosTransform (fun ξ => α n ω * ψ (α n ω * ξ)) x -
        cosTransform (fun ξ => β * ψ (β * ξ)) x =
        cosTransform ((fun ξ => α n ω * ψ (α n ω * ξ)) - fun ξ => β * ψ (β * ξ)) x := fun x => by
      rw [cosTransform, cosTransform, cosTransform, ← integral_sub (integrable_cos_mul hgα x)
        (integrable_cos_mul hgβ x)]
      simp only [Pi.sub_apply, mul_sub]
    simp only [e]
    refine h6.trans ?_
    rw [lt_div_iff₀ (by positivity)] at h4
    nlinarith [B.opNorm_nonneg, mul_nonneg (Real.sqrt_nonneg (spectralGramSum (I n)
      (fun t : ℤ => (t : ℝ) / γ n) m fun t => X n t ω)) (Real.sqrt_nonneg (spectralGramSum (I n)
      (fun t : ℤ => (t : ℝ) / γ n) m fun t => X n t ω))]
  have h7 := Finset.single_le_sum (f := fun β => ‖kernelEstimator k (I n) B (γ n * β) (fun t => X n t ω) -
      kernelEstimator k (I n) B (γ n) fun t => X n t ω‖) (fun _ _ => norm_nonneg _)
      (hJf.mem_toFinset.2 hβJ)
  have h8 := norm_sub_le_norm_sub_add_norm_sub (kernelEstimator k (I n) B (γ n * α n ω) fun t => X n t ω)
    (kernelEstimator k (I n) B (γ n * β) fun t => X n t ω) (kernelEstimator k (I n) B (γ n) fun t => X n t ω)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hω
  linarith

/-- The effect of estimated scores is negligible also at a data-dependent bandwidth. -/
theorem ShortRange.tendstoInProb_bandwidth_estimated_sub (hX : ShortRange l μ I c X)
    (hk : IsRegularLagWindow k ψ) (B : E →L[ℝ] E →L[ℝ] G) (hγ : Tendsto γ l atTop)
    (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n) (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l)
    {α : ∀ n, Ω n → ℝ} (hα : BoundedRatioInProb μ α l) :
    TendstoInProb μ (fun n ω => kernelEstimator k (I n) B (γ n * α n ω) (fun t => X' n t ω) -
      kernelEstimator k (I n) B (γ n * α n ω) fun t => X n t ω) l := by
  refine .of_approx fun ε hε δ hδ => ?_
  obtain ⟨a, ha, hαa⟩ := hα δ hδ
  obtain ⟨e, hei, he0, he⟩ := hk.exists_envelope ha
  refine ⟨_, hX.tendstoInProb_estimated_bound hei he0 hN hγ hγN hR ‖B‖, ?_⟩
  filter_upwards [hαa] with n h1
  refine le_trans (measure_mono ?_) h1
  intro ω hω
  rw [mem_ofPred_eq] at hω
  by_contra hc
  have h3 : α n ω ∈ Icc a a⁻¹ := not_not.1 hc
  have hα0 : 0 < α n ω := ha.trans_le h3.1
  have h4 := norm_weightedForm_sub_le_spectralGramSum (hk.isLagWindow.scale hα0).integrable hei (he _ h3) (I n)
    (fun t : ℤ => (t : ℝ) / γ n) B (fun t => X n t ω) fun t => X' n t ω
  rw [kernelEstimator_scale hk.isLagWindow _ _ _ hα0, kernelEstimator_scale hk.isLagWindow _ _ _ hα0] at hω
  exact absurd (h4.trans (le_abs_self _)) (not_le.2 ((lt_add_of_pos_right _ hε).trans hω))

/-- **Consistency with estimated scores and a data-dependent bandwidth.** -/
theorem IsRegularLagWindow.tendstoInProb_bandwidth_sub_rowSumCovariance (hk : IsRegularLagWindow k ψ)
    (hX : ShortRange l μ I c X) (B : E →L[ℝ] E →L[ℝ] G) (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n)
    (hγ : Tendsto γ l atTop) (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0))
    (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n) (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l)
    {α : ∀ n, Ω n → ℝ} (hα : BoundedRatioInProb μ α l)
    (hlag : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) l) :
    TendstoInProb μ (fun n ω => kernelEstimator k (I n) B (γ n * α n ω) (fun t => X' n t ω) -
      rowSumCovariance (μ n) (I n) B (X n)) l := by
  have h := ((hX.tendstoInProb_bandwidth_estimated_sub hk B hγ hN hγN hR hα).add
    (hX.tendstoInProb_bandwidth_sub hk B hr hγ hγr hα)).add
    (hk.isLagWindow.tendstoInProb_sub_rowSumCovariance hX B hr hγ hγr hlag)
  simpa [kernelEstimator] using h

end LongRunVariance
