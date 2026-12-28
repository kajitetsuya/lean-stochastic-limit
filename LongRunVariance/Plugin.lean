/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Kernel

/-!
# Estimated scores

The scores `X n t` are replaced by `X' n t`, computed from estimated parameters. The effect on a kernel
estimator is bounded pathwise by the same quadratic forms in the errors `X' n t - X n t` and in the scores.

## Main results

* `BoundedInProb`: boundedness in probability for rows on different spaces.
* `norm_weightedForm_sub_le_spectralGramSum`: the pathwise bound, uniform over the kernels whose spectral densities
  have a common integrable envelope.
* `IsLagWindow.tendstoInProb_estimated_sub`: the effect of the estimation is negligible if
  `N n * ∑ₜ ‖X' n t - X n t‖ ^ 2` is bounded in probability, where `N n` bounds the number of observations,
  and `γ n / N n → 0`. No differentiability, moments of derivatives, or `γ n / √(N n) → 0` is needed.
* `boundedInProb_of_lipschitz`: this condition for scores that are Lipschitz in the parameter with
  square-summable constants, at a `√N`-consistent estimator.
* `IsLagWindow.tendstoInProb_estimated_sub_rowSumCovariance`: consistency with estimated scores.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)}

section Bounded

variable {G G' : Type*} [NormedAddCommGroup G] [NormedAddCommGroup G']

/-- `Z n` is bounded in probability along `l`. The rows can live on different spaces, and no measurability
is asked for: the probabilities are outer measures. -/
def BoundedInProb (μ : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → G) (l : Filter ι) : Prop :=
  ∀ δ : ℝ≥0∞, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in l, μ n {ω | K ≤ ‖Z n ω‖} ≤ δ

theorem BoundedInProb.of_integral_norm_le {Z : ∀ n, Ω n → G} (hZ : ∀ n, Integrable (Z n) (μ n)) {T : ℝ}
    (h : ∀ᶠ n in l, ∫ ω, ‖Z n ω‖ ∂μ n ≤ T) : BoundedInProb μ Z l := by
  intro δ hδ
  have h1 : Tendsto (fun K : ℝ => ENNReal.ofReal (T / K)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun K : ℝ => T / K) atTop (𝓝 0))
  obtain ⟨K, hK, hK0⟩ := ((h1.eventually (ge_mem_nhds hδ)).and (eventually_gt_atTop 0)).exists
  refine ⟨K, hK0, ?_⟩
  filter_upwards [h] with n hn
  exact (meas_ge_le_ofReal_integral_div (hZ n) hK0).trans
    ((ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hn hK0.le)).trans hK)

theorem BoundedInProb.mono {Z : ∀ n, Ω n → G} {Z' : ∀ n, Ω n → G'} (hZ : BoundedInProb μ Z l)
    (h : ∀ᶠ n in l, ∀ᵐ ω ∂μ n, ‖Z' n ω‖ ≤ ‖Z n ω‖) : BoundedInProb μ Z' l := by
  intro δ hδ
  obtain ⟨K, hK0, hK⟩ := hZ δ hδ
  refine ⟨K, hK0, ?_⟩
  filter_upwards [h, hK] with n h1 h2
  refine (measure_mono_ae ?_).trans h2
  filter_upwards [h1] with ω h3 h4
  exact le_trans h4 h3

theorem TendstoInProb.boundedInProb {Z : ∀ n, Ω n → G} (hZ : TendstoInProb μ Z l) :
    BoundedInProb μ Z l := fun _ hδ =>
  ⟨1, one_pos, (hZ 1 one_pos).eventually (ge_mem_nhds hδ)⟩

/-- A product of a term that tends to zero and a term that is bounded, in probability. -/
theorem TendstoInProb.of_norm_le_mul {Z : ∀ n, Ω n → G} {Y V : ∀ n, Ω n → ℝ} (hY : TendstoInProb μ Y l)
    (hV : BoundedInProb μ V l) (h : ∀ᶠ n in l, ∀ᵐ ω ∂μ n, ‖Z n ω‖ ≤ ‖Y n ω‖ * ‖V n ω‖) :
    TendstoInProb μ Z l := by
  refine .of_forall_exists_le fun ε hε δ hδ => ?_
  obtain ⟨K, hK0, hK⟩ := hV (δ / 2) (ENNReal.half_pos hδ.ne')
  filter_upwards [hK, h, (hY (ε / K) (by positivity)).eventually (ge_mem_nhds (ENNReal.half_pos hδ.ne'))]
    with n h1 h2 h3
  calc μ n {ω | ε ≤ ‖Z n ω‖} ≤ μ n ({ω | ε / K ≤ ‖Y n ω‖} ∪ {ω | K ≤ ‖V n ω‖}) := by
        refine measure_mono_ae ?_
        filter_upwards [h2] with ω h4 (h5 : ε ≤ ‖Z n ω‖)
        by_contra hc
        have hc' : ¬ (ε / K ≤ ‖Y n ω‖ ∨ K ≤ ‖V n ω‖) := hc
        rw [not_or, not_le, not_le, lt_div_iff₀ hK0] at hc'
        have := mul_le_mul_of_nonneg_left hc'.2.le (norm_nonneg (Y n ω))
        linarith [hc'.1]
    _ ≤ δ / 2 + δ / 2 := (measure_union_le _ _).trans (add_le_add h3 h1)
    _ = δ := ENNReal.add_halves δ

theorem BoundedInProb.mul {Y V : ∀ n, Ω n → ℝ} (hY : BoundedInProb μ Y l) (hV : BoundedInProb μ V l) :
    BoundedInProb μ (fun n ω => Y n ω * V n ω) l := by
  intro δ hδ
  obtain ⟨K, hK0, hK⟩ := hY (δ / 2) (ENNReal.half_pos hδ.ne')
  obtain ⟨M, hM0, hM⟩ := hV (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨K * M, by positivity, ?_⟩
  filter_upwards [hK, hM] with n h1 h2
  refine le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
  intro ω (h : K * M ≤ ‖Y n ω * V n ω‖)
  by_contra hc
  have hc' : ¬ (K ≤ ‖Y n ω‖ ∨ M ≤ ‖V n ω‖) := hc
  rw [not_or, not_le, not_le] at hc'
  rw [norm_mul] at h
  exact absurd (mul_lt_mul'' hc'.1 hc'.2 (norm_nonneg _) (norm_nonneg _)) (not_lt.2 h)

theorem TendstoInProb.sqrt {Y : ∀ n, Ω n → ℝ} (hY : TendstoInProb μ Y l) :
    TendstoInProb μ (fun n ω => √(Y n ω)) l := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY (ε ^ 2) (by positivity))
    (fun _ => zero_le) fun n => measure_mono fun ω (hω : ε ≤ ‖√(Y n ω)‖) => ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hω
  exact ((Real.le_sqrt' hε).1 hω).trans (le_abs_self _)

theorem BoundedInProb.sqrt {Y : ∀ n, Ω n → ℝ} (hY : BoundedInProb μ Y l) :
    BoundedInProb μ (fun n ω => √(Y n ω)) l := by
  intro δ hδ
  obtain ⟨K, hK0, hK⟩ := hY δ hδ
  refine ⟨√K, Real.sqrt_pos.2 hK0, ?_⟩
  filter_upwards [hK] with n hn
  refine le_trans (measure_mono ?_) hn
  intro ω (hω : √K ≤ ‖√(Y n ω)‖)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_sqrt_iff' hK0] at hω
  exact hω.trans (le_abs_self _)

end Bounded

section Bilinear

variable {α E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G]

theorem weightedForm_sub_eq (I : Finset α) (w : α → α → ℝ) (B : E →L[ℝ] E →L[ℝ] G) (x y : α → E) :
    weightedForm I w B y y - weightedForm I w B x x =
      weightedForm I w B (fun t => y t - x t) (fun t => y t - x t) +
        weightedForm I w B (fun t => y t - x t) x + weightedForm I w B x fun t => y t - x t := by
  simp only [weightedForm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [map_sub, _root_.sub_apply, smul_sub]
  abel

/-- The effect of replacing `x` by `y`, for every kernel whose spectral density is bounded by `m`. -/
theorem norm_weightedForm_sub_le_spectralGramSum {g m : ℝ → ℝ} (hg : Integrable g) (hm : Integrable m)
    (h : ∀ ξ, |g ξ| ≤ m ξ) (I : Finset α) (p : α → ℝ) (B : E →L[ℝ] E →L[ℝ] G) (x y : α → E) :
    ‖weightedForm I (fun t s => cosTransform g (p t - p s)) B y y -
      weightedForm I (fun t s => cosTransform g (p t - p s)) B x x‖ ≤
      ‖B‖ * (√(spectralGramSum I p m fun t => y t - x t) *
        (√(spectralGramSum I p m fun t => y t - x t) + 2 * √(spectralGramSum I p m x))) := by
  rw [weightedForm_sub_eq]
  have h1 := norm_weightedForm_cosTransform_le hg hm h I p B (fun t => y t - x t) fun t => y t - x t
  have h2 := norm_weightedForm_cosTransform_le hg hm h I p B (fun t => y t - x t) x
  have h3 := norm_weightedForm_cosTransform_le hg hm h I p B x fun t => y t - x t
  refine (norm_add₃_le).trans ((add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_))
  ring

end Bilinear

variable [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {X X' : ∀ n, ℤ → Ω n → E}
  {k ψ : ℝ → ℝ} {γ r N : ι → ℝ}

/-- The mean of the quadratic form with spectral density `m` in the scores is at most `T * ∫ m`. -/
theorem ShortRange.exists_integral_spectralGramSum_le (hX : ShortRange l μ I c X) :
    ∃ T, 0 ≤ T ∧ ∀ (m : ℝ → ℝ), Integrable m → (∀ ξ, 0 ≤ m ξ) → ∀ n (p : ℤ → ℝ),
      Integrable (fun ω => spectralGramSum (I n) p m fun t => X n t ω) (μ n) ∧
      ∫ ω, ‖spectralGramSum (I n) p m fun t => X n t ω‖ ∂μ n ≤ (∫ ξ, m ξ) * T := by
  obtain ⟨T, hT0, hT⟩ := hX.exists_integral_gramSum_le
  refine ⟨T, hT0, fun m hm h0 n p => ?_⟩
  obtain ⟨u, hu, hgram⟩ := exists_gramSum_eq_spectralGramSum hm h0 p
  have e : ∀ ω, spectralGramSum (I n) p m (fun t => X n t ω) = gramSum (I n) u fun t => X n t ω := fun ω => hgram _ _
  simp_rw [Real.norm_of_nonneg (spectralGramSum_nonneg hm h0 _ _ _), e]
  exact ⟨integrable_gramSum u (hX.memLp n), hT n u _ (fun t _ => (hu t).le) (integral_nonneg h0)⟩

/-- The quadratic form in the estimation errors tends to zero. -/
theorem tendstoInProb_spectralGramSum_error {m : ℝ → ℝ} (hm : Integrable m) (h0 : ∀ ξ, 0 ≤ m ξ)
    (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n) (hγ : Tendsto γ l atTop)
    (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l) :
    TendstoInProb μ (fun n ω => spectralGramSum (I n) (fun t : ℤ => (t : ℝ) / γ n) m
      fun t => X' n t ω - X n t ω) l := by
  refine .of_forall_exists_le fun ε hε δ hδ => ?_
  obtain ⟨K, hK0, hK⟩ := hR δ hδ
  filter_upwards [hK, eventually_sum_abs_cosTransform_le hm hN hγ hγN (show 0 < ε / K by positivity)]
    with n h1 h2
  refine le_trans (measure_mono ?_) h1
  intro ω (hω : ε ≤ ‖_‖)
  rw [Real.norm_of_nonneg (spectralGramSum_nonneg hm h0 _ _ _)] at hω
  have h3 := spectralGramSum_le_mul_sum_sq (I n) (fun t : ℤ => (t : ℝ) / γ n) h2 fun t => X' n t ω - X n t ω
  have h4 := hω.trans h3
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hK0] at h4
  exact (le_of_mul_le_mul_left h4 hε).trans (le_abs_self _)

/-- The bound in `norm_weightedForm_sub_le_spectralGramSum` tends to zero in probability. -/
theorem ShortRange.tendstoInProb_estimated_bound (hX : ShortRange l μ I c X) {m : ℝ → ℝ}
    (hm : Integrable m) (h0 : ∀ ξ, 0 ≤ m ξ) (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n)
    (hγ : Tendsto γ l atTop) (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l) (b : ℝ) :
    TendstoInProb μ (fun n ω =>
      b * (√(spectralGramSum (I n) (fun t : ℤ => (t : ℝ) / γ n) m fun t => X' n t ω - X n t ω) *
        (√(spectralGramSum (I n) (fun t : ℤ => (t : ℝ) / γ n) m fun t => X' n t ω - X n t ω) +
          2 * √(spectralGramSum (I n) (fun t : ℤ => (t : ℝ) / γ n) m fun t => X n t ω)))) l := by
  obtain ⟨T, hT0, hT⟩ := hX.exists_integral_spectralGramSum_le
  have h1 := (tendstoInProb_spectralGramSum_error hm h0 hN hγ hγN hR).sqrt
  have h2 : BoundedInProb μ (fun n ω => spectralGramSum (I n) (fun t : ℤ => (t : ℝ) / γ n) m
      fun t => X n t ω) l :=
    .of_integral_norm_le (fun n => (hT m hm h0 n _).1) (.of_forall fun n => (hT m hm h0 n _).2)
  have h3 := h1.of_norm_le_mul h1.boundedInProb (.of_forall fun n => .of_forall fun ω => (norm_mul _ _).le)
  have h4 := h1.of_norm_le_mul h2.sqrt (.of_forall fun n => .of_forall fun ω => (norm_mul _ _).le)
  refine ((h3.add (h4.const_smul 2)).const_smul b).mono (.of_forall fun n => .of_forall fun ω => le_of_eq ?_)
  simp only [smul_eq_mul]
  congr 1; ring

/-- **The effect of estimated scores is negligible.** -/
theorem IsLagWindow.tendstoInProb_estimated_sub (hk : IsLagWindow k ψ) (hX : ShortRange l μ I c X)
    (B : E →L[ℝ] E →L[ℝ] G) (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n)
    (hγ : Tendsto γ l atTop) (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l) :
    TendstoInProb μ (fun n ω =>
      weightedForm (I n) (fun t s => k (((t : ℝ) - s) / γ n)) B (fun t => X' n t ω) (fun t => X' n t ω) -
      weightedForm (I n) (fun t s => k (((t : ℝ) - s) / γ n)) B (fun t => X n t ω) (fun t => X n t ω)) l := by
  refine (hX.tendstoInProb_estimated_bound hk.integrable.abs (fun _ => abs_nonneg _) hN hγ hγN hR ‖B‖).mono
    (.of_forall fun n => .of_forall fun ω => ?_)
  simp only [hk.eq_cosTransform, sub_div]
  exact (norm_weightedForm_sub_le_spectralGramSum hk.integrable hk.integrable.abs (fun _ => le_rfl) (I n)
    (fun t : ℤ => (t : ℝ) / γ n) B _ _).trans (le_abs_self _)

/-- **Consistency with estimated scores.** -/
theorem IsLagWindow.tendstoInProb_estimated_sub_rowSumCovariance (hk : IsLagWindow k ψ) (hX : ShortRange l μ I c X)
    (B : E →L[ℝ] E →L[ℝ] G) (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0)) (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n)
    (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l)
    (hlag : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) l) :
    TendstoInProb μ (fun n ω => weightedForm (I n) (fun t s => k (((t : ℝ) - s) / γ n)) B
      (fun t => X' n t ω) (fun t => X' n t ω) - rowSumCovariance (μ n) (I n) B (X n)) l := by
  simpa using (hk.tendstoInProb_estimated_sub hX B hN hγ hγN hR).add
    (hk.tendstoInProb_sub_rowSumCovariance hX B hr hγ hγr hlag)

/-- The condition on the estimated scores when these are Lipschitz in the parameter. `d n ω` is the
estimation error of the parameter, with `√(N n) * d n` bounded in probability; `L n t` are the Lipschitz
constants, with `∑ₜ L n t ^ 2` bounded in probability; and the Lipschitz bound can fail with probability
tending to zero, for example outside a neighborhood of the true parameter. In the scale of the score sums,
`X n t = a n • s t` with `a n = N n ^ (-1/2)`, `L n t` is `a n` times the Lipschitz constant of `s t`. -/
theorem boundedInProb_of_lipschitz {L : ∀ n, ℤ → Ω n → ℝ} {d : ∀ n, Ω n → ℝ} (hN0 : ∀ᶠ n in l, 0 ≤ N n)
    (hL : BoundedInProb μ (fun n ω => ∑ t ∈ I n, L n t ω ^ 2) l)
    (hd : BoundedInProb μ (fun n ω => √(N n) * d n ω) l)
    (h : Tendsto (fun n => μ n {ω | ¬ ∀ t ∈ I n, ‖X' n t ω - X n t ω‖ ≤ L n t ω * d n ω}) l (𝓝 0)) :
    BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l := by
  intro δ hδ
  obtain ⟨K, hK0, hK⟩ := (hL.mul (hd.mul hd)) (δ / 2) (ENNReal.half_pos hδ.ne')
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hK, h.eventually (ge_mem_nhds (ENNReal.half_pos hδ.ne')), hN0] with n h1 h2 h3
  refine le_trans (measure_mono ?_)
    ((measure_union_le _ _).trans ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
  intro ω (hω : K ≤ ‖_‖)
  by_cases hc : ∀ t ∈ I n, ‖X' n t ω - X n t ω‖ ≤ L n t ω * d n ω
  · refine Or.inl (hω.trans ?_)
    rw [Real.norm_of_nonneg (mul_nonneg h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    refine le_trans ?_ (le_abs_self _)
    calc N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2 ≤ N n * ∑ t ∈ I n, (L n t ω * d n ω) ^ 2 := by
          gcongr with t ht; exact hc t ht
      _ = (∑ t ∈ I n, L n t ω ^ 2) * ((√(N n) * √(N n)) * (d n ω * d n ω)) := by
          rw [Real.mul_self_sqrt h3, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = _ := by ring
  · exact Or.inr hc

end LongRunVariance
