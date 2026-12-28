/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.NearEpoch

/-!
# Kernels with discontinuities

The kernel class of de Jong and Davidson (2000), Assumption 1, allows finitely many discontinuities away from zero.
Such a kernel is not a cosine transform at every point, so it is not an `IsLagWindow`. It differs from one at finitely
many points, and each of these points involves the sample autocovariance at one lag, which is negligible. So the
consistency theorems hold for the whole class.

## Main results

* `IsLagKernel`: the class. `IsLagKernel.isLagWindow`: its continuous members are windows.
* `IsLagKernel.admissibleWeights`: **every kernel of the class gives admissible weights**.
* `IsLagKernel.tendstoInProb_estimated_sub_rowSumCovariance`: consistency with estimated scores.
* `IsLagKernel.tendstoInProb_nearEpoch`: the same under near-epoch dependence on a strong mixing array.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace

namespace LongRunVariance

theorem integral_exp_mul_even {g : ℝ → ℝ} (hg : Integrable g) (he : ∀ x, g (-x) = g x) (a : ℝ) :
    ∫ x : ℝ, Complex.exp (((a * x : ℝ) : ℂ) * Complex.I) * (g x : ℂ) = (cosTransform g a : ℂ) := by
  have h1 : Integrable fun x : ℝ => ((Real.cos (a * x) * g x : ℝ) : ℂ) :=
    (integrable_cos_mul hg a).ofReal
  have h2' : Integrable fun x : ℝ => Real.sin (a * x) * g x :=
    hg.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun x => by simpa using Real.abs_sin_le_one _)
  have h2 : Integrable fun x : ℝ => ((Real.sin (a * x) * g x : ℝ) : ℂ) * Complex.I :=
    h2'.ofReal.mul_const _
  have h3 : ∫ x, Real.sin (a * x) * g x = 0 := by
    have := integral_neg_eq_self (fun x => Real.sin (a * x) * g x) volume
    simp only [mul_neg, Real.sin_neg, he, neg_mul, integral_neg] at this
    linarith
  calc _ = ∫ x, (((Real.cos (a * x) * g x : ℝ) : ℂ) + ((Real.sin (a * x) * g x : ℝ) : ℂ) * Complex.I) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        beta_reduce
        rw [Complex.exp_mul_I]; push_cast; ring
    _ = _ := by
        rw [integral_add h1 h2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, h3]
        simp [cosTransform]

/-- The kernel class of de Jong and Davidson (2000), Assumption 1, without the bound `|k| ≤ 1`. Finitely many
discontinuities away from zero are allowed. -/
structure IsLagKernel (k : ℝ → ℝ) : Prop where
  map_zero : k 0 = 1
  even : ∀ x, k (-x) = k x
  integrable : Integrable k
  integrable_density : Integrable fun ξ => (2 * Real.pi)⁻¹ * cosTransform k ξ
  continuousAt_zero : ContinuousAt k 0
  finite : {x | ¬ ContinuousAt k x}.Finite

/-- The spectral density of `k`. -/
noncomputable def spectralWindow (k : ℝ → ℝ) (ξ : ℝ) : ℝ := (2 * Real.pi)⁻¹ * cosTransform k ξ

/-- The inversion formula at a point of continuity. -/
theorem eq_cosTransform_spectralWindow {k : ℝ → ℝ} (hki : Integrable k) (hke : ∀ x, k (-x) = k x)
    (hd : Integrable (spectralWindow k)) {x : ℝ} (hx : ContinuousAt k x) :
    k x = cosTransform (spectralWindow k) x := by
  have hF : ∀ v : ℝ, 𝓕 (fun x : ℝ => (k x : ℂ)) v = (cosTransform k (2 * Real.pi * v) : ℂ) := by
    intro v
    rw [Real.fourier_real_eq_integral_exp_smul, ← cosTransform_neg,
      ← integral_exp_mul_even hki hke]
    refine integral_congr_ae (.of_forall fun y => ?_)
    beta_reduce
    rw [smul_eq_mul]; congr 4; ring
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hF' : Integrable (𝓕 (fun x : ℝ => (k x : ℂ))) := by
    rw [show 𝓕 (fun x : ℝ => (k x : ℂ)) = fun v : ℝ => (cosTransform k (2 * Real.pi * v) : ℂ) from funext hF]
    refine Integrable.ofReal ?_
    have := (hd.const_mul (2 * Real.pi)).comp_mul_left' hpi
    refine this.congr (.of_forall fun v => ?_)
    exact mul_inv_cancel_left₀ hpi _
  have h := hki.ofReal (𝕜 := ℂ) |>.fourierInv_fourier_eq hF'
    (v := x) (Complex.continuous_ofReal.continuousAt.comp hx)
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  have e : ∀ v : ℝ, Complex.exp (((-2 * Real.pi * v * -x : ℝ) : ℂ) * Complex.I) •
      𝓕 (fun x : ℝ => (k x : ℂ)) v = (fun ξ : ℝ => (2 * Real.pi : ℂ) *
        (Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I) * (spectralWindow k ξ : ℂ))) (2 * Real.pi * v) := by
    intro v
    rw [hF, smul_eq_mul]
    simp only [spectralWindow]
    rw [show -2 * Real.pi * v * -x = x * (2 * Real.pi * v) by ring]
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast; field_simp
  replace h := (integral_congr_ae (.of_forall fun v => (e v).symm)).trans h
  rw [Measure.integral_comp_mul_left (fun ξ : ℝ => (2 * Real.pi : ℂ) *
        (Complex.exp (((x * ξ : ℝ) : ℂ) * Complex.I) * (spectralWindow k ξ : ℂ))), integral_const_mul,
    integral_exp_mul_even hd (fun ξ => by simp only [spectralWindow, cosTransform_neg])] at h
  rw [abs_of_pos (by positivity)] at h
  have h' : (2 * Real.pi)⁻¹ * ((2 * Real.pi) * cosTransform (spectralWindow k) x) = k x := by
    have := h
    rw [Complex.real_smul] at this
    refine Complex.ofReal_injective ?_
    push_cast at this ⊢
    exact this
  rw [← h', inv_mul_cancel_left₀ hpi]

theorem IsLagKernel.eq_of_continuousAt {k : ℝ → ℝ} (hk : IsLagKernel k) {x : ℝ}
    (hx : ContinuousAt k x) : k x = cosTransform (spectralWindow k) x :=
  eq_cosTransform_spectralWindow hk.integrable hk.even hk.integrable_density hx

/-- A continuous kernel of the class is a window in the sense of the library. -/
theorem IsLagKernel.isLagWindow {k : ℝ → ℝ} (hk : IsLagKernel k) (hc : Continuous k) :
    IsLagWindow k (spectralWindow k) :=
  ⟨hk.integrable_density, fun _ => hk.eq_of_continuousAt hc.continuousAt, hk.map_zero⟩

/-- `IsLagWindow` forces continuity, so a kernel with a discontinuity is outside it. -/
theorem IsLagWindow.continuous' {k ψ : ℝ → ℝ} (hk : IsLagWindow k ψ) : Continuous k := by
  rw [show k = cosTransform ψ from funext hk.eq_cosTransform]
  exact continuous_cosTransform hk.integrable

/-- A kernel of the class differs from its continuous part at finitely many points. -/
theorem IsLagKernel.exists_eq_add_sum {k : ℝ → ℝ} (hk : IsLagKernel k) : ∃ F : Finset ℝ, ∀ x,
    k x = cosTransform (spectralWindow k) x + ∑ y ∈ F, if x = y then k y - cosTransform (spectralWindow k) y else 0 := by
  classical
  refine ⟨hk.finite.toFinset, fun x => ?_⟩
  by_cases hx : x ∈ hk.finite.toFinset
  · simp [Finset.sum_ite_eq, hx]
  · have := hk.eq_of_continuousAt (x := x) (by simpa using hx)
    simp [Finset.sum_ite_eq, hx, ← this]

theorem IsLagKernel.isLagWindow_continuousPart {k : ℝ → ℝ} (hk : IsLagKernel k) :
    IsLagWindow (cosTransform (spectralWindow k)) (spectralWindow k) :=
  ⟨hk.integrable_density, fun _ => rfl, by rw [← hk.eq_of_continuousAt hk.continuousAt_zero, hk.map_zero]⟩

section
variable {ι : Type*} {l : Filter ι} {I : ι → Finset ℤ} {c : ι → ℤ → ℝ} {γ : ι → ℝ}

theorem schurBound_point (I : Finset ℤ) {γ : ℝ} (hγ : 0 < γ) (a x : ℝ) :
    SchurBound I (fun t s => if ((t : ℝ) - s) / γ = x then a else 0) |a| := by
  classical
  by_cases h : ∃ d : ℤ, (d : ℝ) = γ * x
  · obtain ⟨d, hd⟩ := h
    refine (SchurBound.diagonal (I := I) (w := fun _ _ => a) 0 d (fun _ _ _ _ _ => le_rfl)
      (abs_nonneg a)).congr fun t _ s _ => ?_
    have : ((t : ℝ) - s) / γ = x ↔ t + 0 = s + d := by
      rw [div_eq_iff hγ.ne', mul_comm x, ← hd, sub_eq_iff_eq_add]
      constructor
      · intro h; have : t = d + s := by exact_mod_cast h
        omega
      · intro h; have : t = d + s := by omega
        exact_mod_cast this
    simp only [this]
  · refine (SchurBound.diagonal (I := I) (w := fun _ _ => 0) 0 0 (ρ := |a|) (fun _ _ _ _ _ => by simp)
      (abs_nonneg a)).congr fun t _ s _ => ?_
    have : ¬ ((t : ℝ) - s) / γ = x := fun e => h ⟨t - s, by
      rw [div_eq_iff hγ.ne'] at e; push_cast; rw [e, mul_comm]⟩
    simp [this]

theorem schurBound_points (I : Finset ℤ) {γ : ℝ} (hγ : 0 < γ) (a : ℝ → ℝ) (F : Finset ℝ) :
    SchurBound I (fun t s => ∑ x ∈ F, if ((t : ℝ) - s) / γ = x then a x else 0) (∑ x ∈ F, |a x|) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using (SchurBound.const I).smul 0
  | insert x F hx ih => simp_rw [Finset.sum_insert hx]; exact (schurBound_point I hγ _ x).add ih

/-- **Every kernel of the class gives admissible weights**, also with discontinuities. -/
theorem IsLagKernel.admissibleWeights {k : ℝ → ℝ} (hk : IsLagKernel k) {S : ℝ}
    (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) {r : ι → ℝ}
    (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0)) :
    ∃ C, 0 ≤ C ∧ AdmissibleWeights l I c (fun n t s => k (((t : ℝ) - s) / γ n)) C := by
  classical
  set F := hk.finite.toFinset with hF
  have hd : Integrable (spectralWindow k) := hk.integrable_density
  set k' := cosTransform (spectralWindow k) with hk'
  have hFe : ∀ x, x ∉ F → k x = k' x := fun x hx =>
    hk.eq_of_continuousAt (by simpa [hF] using hx)
  have hdec : ∀ x, k x = k' x + ∑ y ∈ F, if x = y then k y - k' y else 0 := by
    intro x
    by_cases hx : x ∈ F
    · simp [Finset.sum_ite_eq, hx]
    · simp [Finset.sum_ite_eq, hx, hFe x hx]
  have hlim : Tendsto k (cocompact ℝ) (𝓝 0) := by
    refine (tendsto_cosTransform_cocompact hd).congr' ?_
    filter_upwards [(F.finite_toSet.isCompact).compl_mem_cocompact] with x hx
    exact (hFe x (by simpa using hx)).symm
  have hbd : ∀ x, |k x| ≤ (∫ ξ, |spectralWindow k ξ|) + ∑ y ∈ F, |k y - k' y| := by
    intro x
    rw [hdec x]
    refine (abs_add_le _ _).trans (add_le_add (abs_cosTransform_le hd x)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)))
    split_ifs <;> simp
  refine ⟨(∫ ξ, |spectralWindow k ξ|) + ∑ y ∈ F, |k y - k' y|, (abs_nonneg _).trans (hbd 0), ?_, ?_, ?_⟩
  · filter_upwards [hγ.eventually_gt_atTop 0] with n hn
    refine ((schurBound_cosTransform hd (I n) fun t : ℤ => (t : ℝ) / γ n).add
      (schurBound_points (I n) hn (fun y => k y - k' y) F)).congr fun t _ s _ => ?_
    rw [hdec, sub_div]
  · intro h ε hε
    obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hk.continuousAt_zero ε hε
    filter_upwards [hγ.eventually_gt_atTop (h / δ), hγ.eventually_gt_atTop 0] with n h1 h2 t _ s _ hts
    have h3 : dist (((t : ℝ) - s) / γ n) 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
      rw [div_lt_iff₀ hδ] at h1
      have : |(t : ℝ) - s| ≤ h := by exact_mod_cast hts
      linarith
    have := H h3
    rw [hk.map_zero, Real.dist_eq] at this
    exact this.le
  · refine (tendsto_weightedHilbertSchmidtSq_kernel hlim hbd hS hr hγ hγr).congr fun n => ?_
    simp only [sub_div]

end

/-! ### Weights at one lag -/

section Point

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A form that involves each index at most once on each side is bounded by the sums of squares. -/
theorem norm_weightedForm_matching_le (I : Finset ℤ) {w : ℤ → ℤ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hw : ∀ t s, |w t s| ≤ a) (h1 : ∀ t s s', w t s ≠ 0 → w t s' ≠ 0 → s = s')
    (h2 : ∀ t t' s, w t s ≠ 0 → w t' s ≠ 0 → t = t') (B : E →L[ℝ] E →L[ℝ] G) (x y : ℤ → E) :
    ‖weightedForm I w B x y‖ ≤ a * ‖B‖ * (√(∑ t ∈ I, ‖x t‖ ^ 2) * √(∑ t ∈ I, ‖y t‖ ^ 2)) := by
  classical
  set P := (I ×ˢ I).filter fun p => w p.1 p.2 ≠ 0 with hP
  have hmem : ∀ p ∈ P, p.1 ∈ I ∧ p.2 ∈ I ∧ w p.1 p.2 ≠ 0 := fun p hp => by
    simpa [hP, and_assoc] using hp
  have e : weightedForm I w B x y = ∑ p ∈ P, w p.1 p.2 • B (x p.1) (y p.2) := by
    rw [weightedForm, ← Finset.sum_product', hP, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : w p.1 p.2 = 0 <;> simp [h]
  have i1 : ∑ p ∈ P, ‖x p.1‖ ^ 2 ≤ ∑ t ∈ I, ‖x t‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun t => ‖x t‖ ^ 2) (g := Prod.fst) (s := P) fun p hp q hq hpq => by
      have hp' := hmem p hp
      have hq' := hmem q hq
      have h : p.1 = q.1 := hpq
      exact Prod.ext h (h1 p.1 _ _ hp'.2.2 (h ▸ hq'.2.2))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.2 fun p hp => (hmem p hp).1) fun _ _ _ => sq_nonneg _
  have i2 : ∑ p ∈ P, ‖y p.2‖ ^ 2 ≤ ∑ t ∈ I, ‖y t‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun t => ‖y t‖ ^ 2) (g := Prod.snd) (s := P) fun p hp q hq hpq => by
      have hp' := hmem p hp
      have hq' := hmem q hq
      have h : p.2 = q.2 := hpq
      exact Prod.ext (h2 _ _ p.2 hp'.2.2 (h ▸ hq'.2.2)) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.image_subset_iff.2 fun p hp => (hmem p hp).2.1) fun _ _ _ => sq_nonneg _
  rw [e]
  calc _ ≤ ∑ p ∈ P, a * ‖B‖ * (‖x p.1‖ * ‖y p.2‖) := by
        refine norm_sum_le_of_le _ fun p _ => ?_
        rw [norm_smul, mul_assoc]
        refine mul_le_mul (hw _ _) ((B.le_opNorm₂ _ _).trans (le_of_eq (mul_assoc _ _ _)))
          (norm_nonneg _) ha
    _ = a * ‖B‖ * ∑ p ∈ P, ‖x p.1‖ * ‖y p.2‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (Real.sum_mul_le_sqrt_mul_sqrt P (fun p => ‖x p.1‖) fun p => ‖y p.2‖).trans
          (mul_le_mul (Real.sqrt_le_sqrt i1) (Real.sqrt_le_sqrt i2) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _))

theorem norm_weightedForm_point_le (I : Finset ℤ) {γ : ℝ} (hγ : 0 < γ) (a u : ℝ)
    (B : E →L[ℝ] E →L[ℝ] G) (x y : ℤ → E) :
    ‖weightedForm I (fun t s : ℤ => if ((t : ℝ) - s) / γ = u then a else 0) B x y‖ ≤
      |a| * ‖B‖ * (√(∑ t ∈ I, ‖x t‖ ^ 2) * √(∑ t ∈ I, ‖y t‖ ^ 2)) := by
  have key : ∀ t s : ℤ, (if ((t : ℝ) - s) / γ = u then a else 0) ≠ 0 → (t : ℝ) - s = u * γ :=
    fun t s h => by
      by_contra hc
      exact h (ite_eq_right fun h' => hc ((div_eq_iff hγ.ne').1 h'))
  refine norm_weightedForm_matching_le I (abs_nonneg a) (fun t s => ?_) (fun t s s' h h' => ?_)
    (fun t t' s h h' => ?_) B x y
  · split_ifs <;> simp
  · have : (s : ℝ) = s' := by linarith [key t s h, key t s' h']
    exact_mod_cast this
  · have : (t : ℝ) = t' := by linarith [key t s h, key t' s h']
    exact_mod_cast this

/-- The effect of a perturbation of the vectors on a form at one lag. -/
theorem norm_weightedForm_point_sub_le (I : Finset ℤ) {γ : ℝ} (hγ : 0 < γ) (a u : ℝ)
    (B : E →L[ℝ] E →L[ℝ] G) (x x' : ℤ → E) :
    ‖weightedForm I (fun t s : ℤ => if ((t : ℝ) - s) / γ = u then a else 0) B x' x' -
      weightedForm I (fun t s : ℤ => if ((t : ℝ) - s) / γ = u then a else 0) B x x‖ ≤
      |a| * ‖B‖ * (√(∑ t ∈ I, ‖x' t - x t‖ ^ 2) *
        (√(∑ t ∈ I, ‖x' t - x t‖ ^ 2) + 2 * √(∑ t ∈ I, ‖x t‖ ^ 2))) := by
  set w : ℤ → ℤ → ℝ := fun t s => if ((t : ℝ) - s) / γ = u then a else 0
  have e : weightedForm I w B x' x' - weightedForm I w B x x =
      weightedForm I w B (fun t => x' t - x t) (fun t => x' t - x t) +
        weightedForm I w B (fun t => x' t - x t) x + weightedForm I w B x fun t => x' t - x t := by
    simp only [weightedForm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← smul_sub, ← smul_add]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    simp only [map_sub, _root_.sub_apply]; abel
  rw [e]
  refine (norm_add₃_le).trans ((add_le_add_three (norm_weightedForm_point_le I hγ a u B _ _)
    (norm_weightedForm_point_le I hγ a u B _ _) (norm_weightedForm_point_le I hγ a u B _ _)).trans
    (le_of_eq ?_))
  ring

end Point

/-! ### Estimated scores -/

section Estimated

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {X X' : ∀ n, ℤ → Ω n → E} {k : ℝ → ℝ} {γ r N : ι → ℝ}

/-- Under `ShortRange` the sums of squares are bounded in probability. -/
theorem ShortRange.boundedInProb_sum_sq (hX : ShortRange l μ I c X) :
    BoundedInProb μ (fun n ω => ∑ t ∈ I n, ‖X n t ω‖ ^ 2) l := by
  classical
  obtain ⟨T, hT0, hT⟩ := hX.exists_integral_gramSum_le
  let u : ∀ n, ℤ → EuclideanSpace ℝ (I n) := fun n t =>
    if h : t ∈ I n then EuclideanSpace.single ⟨t, h⟩ (1 : ℝ) else 0
  have hu : ∀ n, ∀ t ∈ I n, ∀ s ∈ I n, ⟪u n t, u n s⟫_ℝ = if t = s then 1 else 0 := fun n t ht s hs => by
    simp [u, ht, hs, EuclideanSpace.inner_single_left]
  have e : ∀ n ω, gramSum (I n) (u n) (fun t => X n t ω) = ∑ t ∈ I n, ‖X n t ω‖ ^ 2 := fun n ω => by
    rw [gramSum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_congr rfl fun s hs => by rw [hu n t ht s hs]]
    simp [ht]
  refine .of_integral_norm_le (fun n => ?_) (T := 1 * T) (.of_forall fun n => ?_)
  · simp_rw [← e]; exact integrable_gramSum _ (hX.memLp n)
  · simp_rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← e]
    refine hT n (u n) 1 (fun t ht => ?_) zero_le_one
    rw [← real_inner_self_eq_norm_sq, hu n t ht t ht]; simp

/-- **The effect of estimated scores is negligible for every kernel of the class**, also with
discontinuities. -/
theorem IsLagKernel.tendstoInProb_estimated_sub (hk : IsLagKernel k) (hX : ShortRange l μ I c X)
    (B : E →L[ℝ] E →L[ℝ] G) (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n)
    (hγ : Tendsto γ l atTop) (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l) :
    TendstoInProb μ (fun n ω => kernelEstimator k (I n) B (γ n) (fun t => X' n t ω) -
      kernelEstimator k (I n) B (γ n) fun t => X n t ω) l := by
  classical
  obtain ⟨F, hdec⟩ := hk.exists_eq_add_sum
  have hw := hk.isLagWindow_continuousPart
  set k' := cosTransform (spectralWindow k)
  -- the sum of squared errors tends to zero
  have hD : TendstoInProb μ (fun n ω => ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l := by
    have h1 : Tendsto (fun n => (γ n / N n) * (γ n)⁻¹) l (𝓝 0) := by
      simpa using hγN.mul (tendsto_inv_atTop_zero.comp hγ)
    refine (tendstoInProb_const (μ := μ) h1).of_norm_le_mul hR ?_
    filter_upwards [hN, hγ.eventually_gt_atTop 0] with n h2 h3
    refine .of_forall fun ω => ?_
    rw [← norm_mul]
    refine le_of_eq (congrArg _ ?_)
    rcases ((Nat.cast_nonneg _).trans h2).eq_or_lt with h4 | h4
    · have : I n = ∅ := by
        rw [← h4] at h2
        exact Finset.card_eq_zero.1 (by exact_mod_cast h2.antisymm (Nat.cast_nonneg _))
      simp [this]
    · field_simp
  have hM := hX.boundedInProb_sum_sq
  have h1 := hD.sqrt
  have h3 := h1.of_norm_le_mul h1.boundedInProb (.of_forall fun n => .of_forall fun ω => (norm_mul _ _).le)
  have h4 := h1.of_norm_le_mul hM.sqrt (.of_forall fun n => .of_forall fun ω => (norm_mul _ _).le)
  have hpt : ∀ y ∈ F, TendstoInProb μ (fun n ω =>
      weightedForm (I n) (fun t s : ℤ => if ((t : ℝ) - s) / γ n = y then k y - k' y else 0) B
        (fun t => X' n t ω) (fun t => X' n t ω) -
      weightedForm (I n) (fun t s : ℤ => if ((t : ℝ) - s) / γ n = y then k y - k' y else 0) B
        (fun t => X n t ω) fun t => X n t ω) l := fun y _ => by
    refine ((h3.add (h4.const_smul 2)).const_smul (|k y - k' y| * ‖B‖)).mono ?_
    filter_upwards [hγ.eventually_gt_atTop 0] with n hn
    refine .of_forall fun ω => ?_
    refine (norm_weightedForm_point_sub_le (I n) hn _ y B (fun t => X n t ω) fun t => X' n t ω).trans
      ((le_of_eq ?_).trans (le_abs_self _))
    simp only [smul_eq_mul]; ring
  refine ((hw.tendstoInProb_estimated_sub hX B hN hγ hγN hR).add (.finsetSum F hpt)).mono
    (.of_forall fun n => .of_forall fun ω => le_of_eq (congrArg _ ?_))
  have e : ∀ x : ℤ → E, kernelEstimator k (I n) B (γ n) x =
      weightedForm (I n) (fun t s : ℤ => k' (((t : ℝ) - s) / γ n)) B x x +
      ∑ y ∈ F, weightedForm (I n) (fun t s : ℤ =>
        if ((t : ℝ) - s) / γ n = y then k y - k' y else 0) B x x := fun x => by
    simp only [kernelEstimator, weightedForm]
    rw [Finset.sum_comm (s := F), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm (s := F), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul, ← add_smul, ← hdec]
  rw [e, e, Finset.sum_sub_distrib]; abel

/-- **Consistency with estimated scores for every kernel of the class.** -/
theorem IsLagKernel.tendstoInProb_estimated_sub_rowSumCovariance (hk : IsLagKernel k) (hX : ShortRange l μ I c X)
    (B : E →L[ℝ] E →L[ℝ] G) (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0)) (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n)
    (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l)
    (hlag : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) l) :
    TendstoInProb μ (fun n ω => kernelEstimator k (I n) B (γ n) (fun t => X' n t ω) -
      rowSumCovariance (μ n) (I n) B (X n)) l := by
  obtain ⟨S, -, hS⟩ := hX.exists_sum_le
  obtain ⟨C, hC, hw⟩ := hk.admissibleWeights hS hr hγ hγr
  simpa [kernelEstimator] using (hk.tendstoInProb_estimated_sub hX B hN hγ hγN hR).add
    (hX.tendstoInProb_sub_rowSumCovariance B hC hw hlag)

/-! ### Near-epoch dependence -/

variable {𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n)} {α : ℕ → ℝ}

/-- **Consistency of kernel estimators under near-epoch dependence**, for every kernel of
the class, with estimated scores. This contains Theorem 2.1 of de Jong and Davidson (2000) under strong mixing. -/
theorem IsLagKernel.tendstoInProb_nearEpoch [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    (hk : IsLagKernel k) (h𝒜 : ∀ n s, 𝒜 n s ≤ mΩ n)
    (hmix : ∀ n t (m : ℕ), StrongMixing.AlphaMixingLE (μ n) (pastSigmaAlgebra (𝒜 n) t) (futureSigmaAlgebra (𝒜 n) (t + m)) (α m))
    {p ε Cα Cν : ℝ} (hp : 2 < p) (hε : 0 < ε) (hCα : 0 < Cα)
    (hα : ∀ m : ℕ, α m ≤ Cα * ((m : ℝ) + 1) ^ (-((1 + 2 * ε) / (1 - 2 / p))))
    (hc : ∀ n t, 0 ≤ c n t) {S : ℝ} (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S)
    (hX : ∀ n, ∀ t ∈ I n, MemLp (X n t) (ENNReal.ofReal p) (μ n))
    (hle : ∀ n, ∀ t ∈ I n, ∫ ω, ‖X n t ω‖ ^ p ∂μ n ≤ c n t ^ p)
    (hmean : ∀ n, ∀ t ∈ I n, ∫ ω, X n t ω ∂μ n = 0)
    (hNED : ∀ n, ∀ t ∈ I n, ∀ m : ℕ,
      ∫ ω, ‖X n t ω - (μ n)[X n t | windowSigmaAlgebra (𝒜 n) (t - m) (t + m)] ω‖ ^ 2 ∂μ n ≤
        (c n t * (Cν * ((m : ℝ) + 1) ^ (-(1 / 2 + ε)))) ^ 2)
    (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hr0 : Tendsto r l (𝓝 0))
    (hγ : Tendsto γ l atTop) (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0))
    (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n) (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0))
    (hR : BoundedInProb μ (fun n ω => N n * ∑ t ∈ I n, ‖X' n t ω - X n t ω‖ ^ 2) l)
    (B : E →L[ℝ] E →L[ℝ] G) :
    TendstoInProb μ (fun n ω => kernelEstimator k (I n) B (γ n) (fun t => X' n t ω) -
      rowSumCovariance (μ n) (I n) B (X n)) l := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · intro _ _
    rw [filter_eq_bot_of_isEmpty l]
    exact tendsto_bot
  have hp0 : 0 < p := by linarith
  have hX2 : ∀ n, ∀ t ∈ I n, MemLp (X n t) 2 (μ n) := fun n t ht =>
    (hX n t ht).mono_exponent (by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp.le)
  have hXp : ∀ n, ∀ t ∈ I n, Integrable (fun ω => ‖X n t ω‖ ^ p) (μ n) := fun n t ht => by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (hX n t ht).integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
  obtain ⟨A, hA1, hA⟩ := exists_shortRange_of_nearEpoch (l := l) h𝒜 hmix hp hε hCα hα hc hS hX hle hmean hNED
  have hθ : 0 < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; exact hp
  have hcast : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hα0 : Tendsto α atTop (𝓝 0) := by
    exact squeeze_zero (fun m => (hmix n₀ 0 m).nonneg) hα (by
      simpa using ((tendsto_rpow_neg_atTop (show 0 < (1 + 2 * ε) / (1 - 2 / p) by positivity)).comp
        hcast).const_mul Cα)
  have hν0 : Tendsto (fun m : ℕ => (Cν * ((m : ℝ) + 1) ^ (-(1 / 2 + ε))) ^ 2 * |S|) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (show 0 < 1 / 2 + ε by positivity)).comp hcast).const_mul Cν
    simpa using (h1.pow 2).mul_const |S|
  have hlag := fun h => tendsto_integral_norm_lagForm_of_nearEpoch h𝒜 hmix hα0 hc hS hr hr0 hX2
    (aggregateUniformIntegrable_of_rpow hp hc hS hX2 hXp hle) (fun η hη => by
      obtain ⟨m, hm⟩ := (hν0.eventually (ge_mem_nhds hη)).exists
      refine ⟨m, .of_forall fun n => ((Finset.sum_le_sum fun t ht => hNED n t ht m).trans ?_).trans hm⟩
      simp_rw [mul_pow (c n _), mul_comm (c n _ ^ 2)]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hS n).trans (le_abs_self S)) (sq_nonneg _)) h B
  refine hk.tendstoInProb_estimated_sub_rowSumCovariance hA.shortRange B (r := fun n => A ^ 2 * r n) ?_ hγ ?_ hN hγN hR
    fun h => .of_tendsto_integral_norm
      (fun n => (integrable_lagForm h B (hX2 n)).sub (integrable_const _)) (hlag h)
  · filter_upwards [hr] with n hn t ht
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hn t ht) (sq_nonneg A)
  · simpa [mul_left_comm] using hγr.const_mul (A ^ 2)

end Estimated

end LongRunVariance
