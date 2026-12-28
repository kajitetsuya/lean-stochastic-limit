/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance

/-!
# Sums over lags are not controlled by integrals of the kernel

The proof of consistency in de Jong and Davidson (2000) replaces sums `γ⁻¹ ∑ₗ k (l / γ) ^ 2` and
`γ⁻¹ ∑ₗ k (l / γ)` over lags by integrals of the kernel, in (A-17) and in the limit `ψₙ → ψ` before (A-13). This does
not follow from their Assumption 1: `gap` gives a kernel of their class for which these sums diverge. The kernel is a
series of combs of narrow triangles. The conclusion of their theorem holds for this kernel too, by
`IsLagKernel.tendstoInProb_nearEpoch`.
-/

open MeasureTheory Filter Topology

namespace LongRunVarianceExamples.KernelGap
open LongRunVariance

/-- The triangle. -/
noncomputable def tri (x : ℝ) : ℝ := max (1 - |x|) 0

theorem tri_nonneg (x : ℝ) : 0 ≤ tri x := le_max_right _ _
theorem tri_le_one (x : ℝ) : tri x ≤ 1 := max_le (by linarith [abs_nonneg x]) zero_le_one
theorem tri_neg (x : ℝ) : tri (-x) = tri x := by simp [tri]
theorem tri_zero : tri 0 = 1 := by simp [tri]
theorem tri_eq_zero {x : ℝ} (h : 1 ≤ |x|) : tri x = 0 := max_eq_right (by linarith)
theorem continuous_tri : Continuous tri := by unfold tri; fun_prop

theorem integrable_tri : Integrable tri := by
  refine continuous_tri.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => tri_eq_zero ?_)
  by_contra h
  exact hx (abs_le.1 (not_le.1 h).le)

theorem integral_tri_pos : 0 < ∫ x, tri x := by
  refine (integral_pos_iff_support_of_nonneg tri_nonneg integrable_tri).2 ?_
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ioo (-1 : ℝ) 1) fun x hx => ?_)
  · simp
  · have : |x| < 1 := abs_lt.2 hx
    rw [Function.mem_support, tri, max_eq_left (by linarith)]; linarith

theorem integrable_sum₂ {F : ℕ → ℕ → ℝ → ℝ} (hF : ∀ a b, Integrable (F a b)) (s : Finset ℕ) :
    Integrable fun x => ∑ a ∈ s, ∑ b ∈ s, F a b x :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hF a b

theorem integral_sum₂ {F : ℕ → ℕ → ℝ → ℝ} (hF : ∀ a b, Integrable (F a b)) (s : Finset ℕ) :
    ∫ x, ∑ a ∈ s, ∑ b ∈ s, F a b x = ∑ a ∈ s, ∑ b ∈ s, ∫ x, F a b x := by
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hF a b]
  exact Finset.sum_congr rfl fun a _ => integral_finsetSum _ fun b _ => hF a b

/-- The comb with `M` teeth on each side at the multiples of `1 / q`, with teeth of width `1 / M`. -/
noncomputable def comb (M q : ℕ) (x : ℝ) : ℝ :=
  (2 * (M : ℝ))⁻¹ * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
    (tri (M * (x - ((a : ℝ) - b) / q)) + tri (M * (x + ((a : ℝ) - b) / q)))

/-- Its spectral density. -/
noncomputable def combDensity (M q : ℕ) (ξ : ℝ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
    Real.cos (((a : ℝ) - b) / q * ξ) * ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ))

variable {M q : ℕ}

theorem comb_nonneg (M q : ℕ) (x : ℝ) : 0 ≤ comb M q x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (tri_nonneg _) (tri_nonneg _))

theorem continuous_comb (M q : ℕ) : Continuous (comb M q) := by
  have := continuous_tri; unfold comb; fun_prop

theorem comb_neg (M q : ℕ) (x : ℝ) : comb M q (-x) = comb M q x := by
  unfold comb
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm, ← tri_neg, ← tri_neg (M * (-x - _))]
  congr 2 <;> ring

theorem integrable_tooth (hM : 0 < M) (s : ℝ) : Integrable fun x => tri (M * (x - s)) :=
  (integrable_tri.comp_mul_left' (by positivity : (M : ℝ) ≠ 0)).comp_sub_right s

theorem integral_tooth (hM : 0 < M) (s : ℝ) : ∫ x, tri (M * (x - s)) = (M : ℝ)⁻¹ * ∫ x, tri x := by
  rw [integral_sub_right_eq_self (fun x => tri (M * x)), Measure.integral_comp_mul_left,
    abs_of_pos (by positivity), smul_eq_mul]

theorem integrable_pair (hM : 0 < M) (t : ℝ) :
    Integrable fun x => tri (M * (x - t)) + tri (M * (x + t)) := by
  have := integrable_tooth hM (-t)
  simp only [sub_neg_eq_add] at this
  exact (integrable_tooth hM t).add this

theorem integral_pair (hM : 0 < M) (t : ℝ) :
    ∫ x, (tri (M * (x - t)) + tri (M * (x + t))) = 2 * ((M : ℝ)⁻¹ * ∫ x, tri x) := by
  have h1 := integrable_tooth hM (-t)
  have h2 := integral_tooth hM (-t)
  simp only [sub_neg_eq_add] at h1 h2
  rw [integral_add (integrable_tooth hM t) h1, h2, integral_tooth hM]; ring

theorem integrable_comb (hM : 0 < M) (q : ℕ) : Integrable (comb M q) :=
  (integrable_sum₂ (F := fun a b x => tri (M * (x - ((a : ℝ) - b) / q)) + tri (M * (x + ((a : ℝ) - b) / q)))
    (fun _ _ => integrable_pair hM _) (Finset.range M)).const_mul _

theorem integral_comb (hM : 0 < M) (q : ℕ) : ∫ x, comb M q x = ∫ x, tri x := by
  have hM' : (M : ℝ) ≠ 0 := by positivity
  unfold comb
  rw [integral_const_mul, integral_sum₂ (F := fun a b x => tri (M * (x - ((a : ℝ) - b) / q)) +
    tri (M * (x + ((a : ℝ) - b) / q))) (fun _ _ => integrable_pair hM _) (Finset.range M)]
  simp_rw [integral_pair hM]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem fejer_integrable : Integrable fejerDensity := isRegularLagWindow_bartlett.isLagWindow.integrable

theorem integrable_scaled (hM : 0 < M) : Integrable fun ξ => (M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ) :=
  (fejer_integrable.comp_mul_left' (by positivity)).const_mul _

theorem cosTransform_scaled (hM : 0 < M) (x : ℝ) :
    cosTransform (fun ξ => (M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ)) x = tri (M * x) := by
  have := (isRegularLagWindow_bartlett.isLagWindow.scale (a := (M : ℝ)⁻¹) (by positivity)).eq_cosTransform x
  rw [← this, div_inv_eq_mul, mul_comm x, tri]

theorem integrable_cos_scaled (hM : 0 < M) (s : ℝ) :
    Integrable fun ξ => Real.cos (s * ξ) * ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ)) :=
  integrable_cos_mul (integrable_scaled hM) s

theorem cosTransform_cos_scaled (hM : 0 < M) (s x : ℝ) :
    cosTransform (fun ξ => Real.cos (s * ξ) * ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ))) x =
      2⁻¹ * (tri (M * (x - s)) + tri (M * (x + s))) := by
  rw [← cosTransform_scaled hM, ← cosTransform_scaled hM, cosTransform, cosTransform, cosTransform,
    ← integral_add (integrable_cos_scaled hM _) (integrable_cos_scaled hM _), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  beta_reduce
  rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring

theorem integrable_combDensity (hM : 0 < M) (q : ℕ) : Integrable (combDensity M q) :=
  (integrable_sum₂ (F := fun a b ξ => Real.cos (((a : ℝ) - b) / q * ξ) *
    ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ)))
    (fun _ _ => integrable_cos_scaled hM _) (Finset.range M)).const_mul _

theorem cosTransform_combDensity (hM : 0 < M) (q : ℕ) (x : ℝ) :
    cosTransform (combDensity M q) x = comb M q x := by
  have h1 : cosTransform (combDensity M q) x = (M : ℝ)⁻¹ * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      cosTransform (fun ξ => Real.cos (((a : ℝ) - b) / q * ξ) *
        ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ))) x := by
    simp only [cosTransform, combDensity]
    rw [← integral_sum₂ (F := fun a b ξ => Real.cos (x * ξ) * (Real.cos (((a : ℝ) - b) / q * ξ) *
      ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ))))
      (fun _ _ => integrable_cos_mul (integrable_cos_scaled hM _) x) (Finset.range M), ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    beta_reduce
    simp_rw [← Finset.mul_sum]; ring
  rw [h1, comb]
  simp_rw [cosTransform_cos_scaled hM, ← Finset.mul_sum]
  rw [mul_inv]; ring

theorem combDensity_nonneg (M q : ℕ) (ξ : ℝ) : 0 ≤ combDensity M q ξ := by
  have : combDensity M q ξ = (M : ℝ)⁻¹ * ((∑ a ∈ Finset.range M, Real.cos (a / q * ξ)) ^ 2 +
      (∑ a ∈ Finset.range M, Real.sin (a / q * ξ)) ^ 2) *
      ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ)) := by
    unfold combDensity
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, mul_assoc,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sub_div, sub_mul, Real.cos_sub]
  rw [this]
  have := fejerDensity_nonneg ((M : ℝ)⁻¹ * ξ)
  positivity

theorem comb_zero (hq : 0 < q) (hqM : q ≤ M) : comb M q 0 = 1 := by
  have hM : 0 < M := hq.trans_le hqM
  have h : ∀ a ∈ Finset.range M, ∀ b ∈ Finset.range M,
      tri (M * (0 - ((a : ℝ) - b) / q)) + tri (M * (0 + ((a : ℝ) - b) / q)) = if a = b then 2 else 0 := by
    intro a _ b _
    split_ifs with h
    · subst h; simp [tri_zero]; norm_num
    · have h1 : (1 : ℝ) ≤ |(a : ℝ) - b| := by
        have : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (by omega)
        exact_mod_cast this
      have h2 : (1 : ℝ) ≤ |M * (((a : ℝ) - b) / q)| := by
        rw [abs_mul, abs_div, Nat.abs_cast, Nat.abs_cast, ← mul_div_assoc, one_le_div (by positivity)]
        have : (q : ℝ) ≤ M := by exact_mod_cast hqM
        nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      rw [zero_sub, zero_add, mul_neg, tri_neg, tri_eq_zero h2, add_zero]
  unfold comb
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => h a ha b hb]
  simp only [Finset.sum_ite_eq, Finset.mem_range]
  rw [Finset.sum_congr rfl fun a ha => ite_eq_left (Finset.mem_range.1 ha)]
  have : (M : ℝ) ≠ 0 := by positivity
  simp; field_simp

theorem comb_le_one (hq : 0 < q) (hqM : q ≤ M) (x : ℝ) : comb M q x ≤ 1 := by
  have hM : 0 < M := hq.trans_le hqM
  have h1 := abs_cosTransform_le (integrable_combDensity hM q) x
  rw [cosTransform_combDensity hM] at h1
  refine (le_abs_self _).trans (h1.trans (le_of_eq ?_))
  rw [← comb_zero hq hqM, ← cosTransform_combDensity hM]
  simp [cosTransform, abs_of_nonneg (combDensity_nonneg M q _)]

/-- At the multiples of `1 / q`, the comb is at least its triangular envelope. -/
theorem le_comb (hM : 0 < M) {q j : ℕ} (hj : j ≤ M) :
    (1 / 2) * (1 - (j : ℝ) / M) ≤ comb M q (j / q) := by
  unfold comb
  have hM' : (0 : ℝ) < M := by positivity
  have h1 : ((M - j : ℕ) : ℝ) ≤ ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      (tri (M * ((j : ℝ) / q - ((a : ℝ) - b) / q)) + tri (M * ((j : ℝ) / q + ((a : ℝ) - b) / q))) := by
    rw [Finset.sum_comm]
    calc ((M - j : ℕ) : ℝ) = ∑ b ∈ Finset.range (M - j), (1 : ℝ) := by simp
      _ ≤ ∑ b ∈ Finset.range (M - j), ∑ a ∈ Finset.range M,
          (tri (M * ((j : ℝ) / q - ((a : ℝ) - b) / q)) + tri (M * ((j : ℝ) / q + ((a : ℝ) - b) / q))) := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hb' := Finset.mem_range.1 hb
          refine le_trans ?_ (Finset.single_le_sum (f := fun a : ℕ =>
            (tri (M * ((j : ℝ) / q - ((a : ℝ) - b) / q)) + tri (M * ((j : ℝ) / q + ((a : ℝ) - b) / q))))
            (fun a _ => add_nonneg (tri_nonneg _) (tri_nonneg _))
            (Finset.mem_range.2 (show b + j < M by omega)))
          have : (M : ℝ) * ((j : ℝ) / q - (((b + j : ℕ) : ℝ) - b) / q) = 0 := by push_cast; ring
          rw [this, tri_zero]
          linarith [tri_nonneg (M * ((j : ℝ) / q + (((b + j : ℕ) : ℝ) - b) / q))]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun b _ _ => Finset.sum_nonneg fun a _ => add_nonneg (tri_nonneg _) (tri_nonneg _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [Nat.cast_sub hj]; field_simp

theorem continuous_combDensity (M q : ℕ) : Continuous (combDensity M q) := by
  have := continuous_fejerDensity; unfold combDensity; fun_prop

theorem combDensity_le (hM : 0 < M) (q : ℕ) (ξ : ℝ) : combDensity M q ξ ≤ 1 := by
  have h0 := fejerDensity_nonneg ((M : ℝ)⁻¹ * ξ)
  have h1 : fejerDensity ((M : ℝ)⁻¹ * ξ) ≤ 1 := (fejerDensity_le _).trans
    (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((M : ℝ)⁻¹ * ξ)]))
  unfold combDensity
  calc _ ≤ (M : ℝ)⁻¹ * ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, (M : ℝ)⁻¹ := by
        gcongr with a _ b _
        calc _ ≤ 1 * ((M : ℝ)⁻¹ * fejerDensity ((M : ℝ)⁻¹ * ξ)) := by
              gcongr; exact Real.cos_le_one _
          _ ≤ (M : ℝ)⁻¹ := by rw [one_mul]; exact mul_le_of_le_one_right (by positivity) h1
    _ = 1 := by
        have : (M : ℝ) ≠ 0 := by positivity
        simp; field_simp

/-! ### The kernel -/

/-- Bandwidths `γᵢ = 2 ^ i` and combs with `2 * 16 ^ i` teeth on each side. -/
def teeth (i : ℕ) : ℕ := 2 * 16 ^ i

theorem teeth_pos (i : ℕ) : 0 < teeth i := by unfold teeth; positivity
theorem two_pow_le_teeth (i : ℕ) : 2 ^ i ≤ teeth i :=
  (Nat.pow_le_pow_left (by norm_num : 2 ≤ 16) i).trans (by unfold teeth; omega)

noncomputable def wt (i : ℕ) : ℝ := (1 / 2) ^ (i + 1)

theorem wt_pos (i : ℕ) : 0 < wt i := by unfold wt; positivity
theorem hasSum_wt : HasSum wt 1 := by
  have := (hasSum_geometric_two).mul_right (1 / 2 : ℝ)
  norm_num at this
  convert this using 1
  funext i; simp [wt, pow_succ]

noncomputable def kern (x : ℝ) : ℝ := ∑' i, wt i * comb (teeth i) (2 ^ i) x
noncomputable def dens (ξ : ℝ) : ℝ := ∑' i, wt i * combDensity (teeth i) (2 ^ i) ξ

theorem comb_i_le (i : ℕ) (x : ℝ) : comb (teeth i) (2 ^ i) x ≤ 1 :=
  comb_le_one (by positivity) (two_pow_le_teeth i) x

theorem summable_kern (x : ℝ) : Summable fun i => wt i * comb (teeth i) (2 ^ i) x :=
  hasSum_wt.summable.of_nonneg_of_le (fun i => mul_nonneg (wt_pos i).le (comb_nonneg _ _ _))
    fun i => mul_le_of_le_one_right (wt_pos i).le (comb_i_le i x)

theorem continuous_kern : Continuous kern :=
  continuous_tsum (fun i => (continuous_comb _ _).const_mul _) hasSum_wt.summable fun i x => by
    rw [Real.norm_of_nonneg (mul_nonneg (wt_pos i).le (comb_nonneg _ _ _))]
    exact mul_le_of_le_one_right (wt_pos i).le (comb_i_le i x)

theorem continuous_dens : Continuous dens :=
  continuous_tsum (fun i => (continuous_combDensity _ _).const_mul _) hasSum_wt.summable fun i x => by
    rw [Real.norm_of_nonneg (mul_nonneg (wt_pos i).le (combDensity_nonneg _ _ _))]
    exact mul_le_of_le_one_right (wt_pos i).le (combDensity_le (teeth_pos i) _ x)

theorem kern_zero : kern 0 = 1 := by
  unfold kern
  simp_rw [comb_zero (pow_pos two_pos _) (two_pow_le_teeth _), mul_one]
  exact hasSum_wt.tsum_eq

theorem kern_nonneg (x : ℝ) : 0 ≤ kern x :=
  tsum_nonneg fun i => mul_nonneg (wt_pos i).le (comb_nonneg _ _ _)

theorem kern_le_one (x : ℝ) : kern x ≤ 1 := by
  rw [← hasSum_wt.tsum_eq]
  exact (summable_kern x).tsum_le_tsum (fun i => mul_le_of_le_one_right (wt_pos i).le (comb_i_le i x))
    hasSum_wt.summable

theorem dens_nonneg (x : ℝ) : 0 ≤ dens x :=
  tsum_nonneg fun i => mul_nonneg (wt_pos i).le (combDensity_nonneg _ _ _)

/-- A series of nonnegative functions with the same positive integral. -/
theorem integrable_series {F : ℕ → ℝ → ℝ} (hF : ∀ i, Integrable (F i)) (h0 : ∀ i x, 0 ≤ F i x) {T : ℝ}
    (hT : 0 < T) (hi : ∀ i, ∫ x, F i x = T) : Integrable fun x => ∑' i, wt i * F i x := by
  have h1 := hasSum_integral_of_summable_integral_norm (fun i => (hF i).const_mul (wt i)) (by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (wt_pos _).le (h0 _ _)), integral_const_mul, hi]
    exact hasSum_wt.summable.mul_right T)
  simp_rw [integral_const_mul, hi] at h1
  have h2 := h1.unique (hasSum_wt.mul_right T)
  by_contra hc
  rw [integral_undef hc] at h2
  linarith

theorem integral_combDensity (i : ℕ) : ∫ ξ, combDensity (teeth i) (2 ^ i) ξ = 1 := by
  have h := cosTransform_combDensity (teeth_pos i) (2 ^ i) 0
  rw [comb_zero (by positivity) (two_pow_le_teeth i)] at h
  simpa [cosTransform] using h

theorem integrable_kern : Integrable kern :=
  integrable_series (fun i => integrable_comb (teeth_pos i) _) (fun _ _ => comb_nonneg _ _ _)
    integral_tri_pos fun i => integral_comb (teeth_pos i) _

theorem integrable_dens : Integrable dens :=
  integrable_series (fun i => integrable_combDensity (teeth_pos i) _)
    (fun _ _ => combDensity_nonneg _ _ _) one_pos integral_combDensity

theorem kern_eq (x : ℝ) : kern x = cosTransform dens x := by
  have hF : ∀ i, Integrable fun ξ => Real.cos (x * ξ) * (wt i * combDensity (teeth i) (2 ^ i) ξ) :=
    fun i => integrable_cos_mul ((integrable_combDensity (teeth_pos i) _).const_mul _) x
  have h1 := integral_tsum_of_summable_integral_norm hF (by
    refine hasSum_wt.summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) fun i => ?_
    calc _ ≤ ∫ ξ, wt i * combDensity (teeth i) (2 ^ i) ξ := by
          refine integral_mono (hF i).norm ((integrable_combDensity (teeth_pos i) _).const_mul _) fun ξ => ?_
          beta_reduce
          rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (wt_pos i).le (combDensity_nonneg _ _ _))]
          exact mul_le_of_le_one_left (mul_nonneg (wt_pos i).le (combDensity_nonneg _ _ _))
            (Real.abs_cos_le_one _)
      _ = wt i := by rw [integral_const_mul, integral_combDensity, mul_one])
  simp only [cosTransform, dens, ← tsum_mul_left]
  rw [← h1, kern]
  refine tsum_congr fun i => ?_
  rw [← cosTransform_combDensity (teeth_pos i), cosTransform, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ξ => by beta_reduce; ring)

theorem isWindow_kern : IsLagWindow kern dens := ⟨integrable_dens, kern_eq, kern_zero⟩

theorem density_kern : spectralWindow kern = dens := by
  have e : ∀ ξ, spectralWindow dens ξ = (2 * Real.pi)⁻¹ * kern ξ := fun ξ => by rw [spectralWindow, kern_eq]
  have hn : ∀ ξ, dens (-ξ) = dens ξ := fun ξ => by
    simp only [dens, combDensity, mul_neg, Real.cos_neg, fejerDensity, neg_div, Real.sinc_neg]
  funext ξ
  rw [eq_cosTransform_spectralWindow integrable_dens hn
    ((integrable_kern.const_mul _).congr (.of_forall fun ξ => (e ξ).symm)) continuous_dens.continuousAt,
    spectralWindow, cosTransform, cosTransform, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun y => by beta_reduce; rw [e]; ring)

theorem isLagKernel_kern : IsLagKernel kern where
  map_zero := kern_zero
  even x := by simp only [kern, comb_neg]
  integrable := integrable_kern
  integrable_density := by
    have := integrable_dens; rw [← density_kern] at this; exact this
  continuousAt_zero := continuous_kern.continuousAt
  finite := by simp [continuous_kern.continuousAt]

theorem le_kern {i j : ℕ} (hj : j ≤ 16 ^ i) : wt i * (1 / 4) ≤ kern (j / (2 : ℝ) ^ i) := by
  refine le_trans ?_ ((summable_kern _).le_tsum i fun i' _ =>
    mul_nonneg (wt_pos i').le (comb_nonneg _ _ _))
  refine mul_le_mul_of_nonneg_left ?_ (wt_pos i).le
  have h := le_comb (teeth_pos i) (q := 2 ^ i) (j := j) (hj.trans (by unfold teeth; omega))
  push_cast at h
  refine le_trans ?_ h
  have h1 : (j : ℝ) / teeth i ≤ 1 / 2 := by
    rw [div_le_iff₀ (by exact_mod_cast teeth_pos i)]
    have : (j : ℝ) ≤ 16 ^ i := by exact_mod_cast hj
    unfold teeth; push_cast; linarith
  linarith

/-- The tail sums that (A-17) replaces by an integral. -/
theorem tendsto_tail (R : ℕ) : Tendsto (fun i : ℕ => ((2 : ℝ) ^ i)⁻¹ *
    ∑ j ∈ Finset.Icc (R * 2 ^ i) (16 ^ i), kern (j / (2 : ℝ) ^ i) ^ 2) atTop atTop := by
  have h1 : Tendsto (fun i : ℕ => (1 / 64 : ℝ) * (2 ^ i - R)) atTop atTop :=
    ((tendsto_atTop_add_const_right _ (-(R : ℝ)) (tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_two : (1 : ℝ) < 2))).const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono (fun i => ?_) h1
  have h2 : ((16 : ℝ) ^ i - R * 2 ^ i) * (wt i * (1 / 4)) ^ 2 ≤
      ∑ j ∈ Finset.Icc (R * 2 ^ i) (16 ^ i), kern (j / (2 : ℝ) ^ i) ^ 2 := by
    calc _ ≤ ((Finset.Icc (R * 2 ^ i) (16 ^ i)).card : ℝ) * (wt i * (1 / 4)) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [Nat.card_Icc]
          have : (16 ^ i : ℕ) ≤ (16 ^ i + 1 - R * 2 ^ i) + R * 2 ^ i := by omega
          have : ((16 ^ i : ℕ) : ℝ) ≤ ((16 ^ i + 1 - R * 2 ^ i : ℕ) : ℝ) + ((R * 2 ^ i : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at this ⊢; linarith
      _ ≤ _ := by
          rw [← nsmul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
          exact pow_le_pow_left₀ (mul_nonneg (wt_pos i).le (by norm_num)) (le_kern (Finset.mem_Icc.1 hj).2) 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : (wt i * (1 / 4)) ^ 2 = 1 / 64 * ((2 : ℝ) ^ i)⁻¹ ^ 2 := by
    unfold wt; rw [pow_succ, one_div, inv_pow]; ring
  have h16 : (16 : ℝ) ^ i = (2 ^ i) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4, h16]
  have hp : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ one_le_two
  set y : ℝ := 2 ^ i
  have hy : 0 < y := by linarith
  have e : y⁻¹ * ((y ^ 4 - R * y) * (1 / 64 * y⁻¹ ^ 2)) = 1 / 64 * (y - R * (y⁻¹) ^ 2) := by
    field_simp
  rw [e]
  have h5 : y⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp)
  nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

/-- **The gap.** There is a kernel that satisfies Assumption 1 of de Jong and Davidson, continuous, with
`0 ≤ k ≤ 1` and a nonnegative density, and bandwidths `γᵢ → ∞` with `γᵢ / nᵢ → 0`, such that for every
`R` the tail sums `γᵢ⁻¹ ∑_{R γᵢ ≤ l ≤ nᵢ} k (l / γᵢ) ^ 2` tend to infinity, while `∫ k ^ 2` is finite. The
same holds without the square, so the density `ψₙ 0 = (2 π γₙ)⁻¹ ∑ₗ k (l / γₙ)` of (A-12) does not
converge to `ψ 0`. -/
theorem gap : ∃ (k : ℝ → ℝ) (γ : ℕ → ℝ) (n : ℕ → ℕ), IsLagKernel k ∧ Continuous k ∧
    (∀ x, 0 ≤ k x ∧ k x ≤ 1) ∧ (∀ ξ, 0 ≤ spectralWindow k ξ) ∧ Integrable (fun x => k x ^ 2) ∧
    Tendsto γ atTop atTop ∧ Tendsto (fun i => γ i / n i) atTop (𝓝 0) ∧
    (∀ R : ℕ, Tendsto (fun i => (γ i)⁻¹ * ∑ j ∈ (Finset.Icc 0 (n i)).filter (fun j : ℕ => (R : ℝ) * γ i ≤ j),
      k (j / γ i) ^ 2) atTop atTop) ∧
    Tendsto (fun i => (γ i)⁻¹ * ∑ j ∈ Finset.Icc 0 (n i), k ((j : ℕ) / γ i)) atTop atTop := by
  have hset : ∀ R i : ℕ, (Finset.Icc 0 (16 ^ i)).filter (fun j : ℕ => (R : ℝ) * 2 ^ i ≤ j) =
      Finset.Icc (R * 2 ^ i) (16 ^ i) := fun R i => by
    ext j
    have : (R : ℝ) * 2 ^ i ≤ j ↔ R * 2 ^ i ≤ j := by exact_mod_cast Iff.rfl
    simp only [Finset.mem_filter, Finset.mem_Icc, this]; omega
  refine ⟨kern, fun i => 2 ^ i, fun i => 16 ^ i, isLagKernel_kern, continuous_kern,
    fun x => ⟨kern_nonneg x, kern_le_one x⟩, fun ξ => by rw [density_kern]; exact dens_nonneg ξ, ?_,
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two, ?_, fun R => ?_, ?_⟩
  · refine integrable_kern.mono' (continuous_kern.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [kern_nonneg x, kern_le_one x]
  · refine (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num)).congr
      fun i => ?_
    push_cast; rw [← div_pow]; norm_num
  · simp_rw [hset]; exact tendsto_tail R
  · refine tendsto_atTop_mono (fun i => ?_) (tendsto_tail 0)
    rw [zero_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
    nlinarith [kern_nonneg (j / (2 : ℝ) ^ i), kern_le_one (j / (2 : ℝ) ^ i)]

end LongRunVarianceExamples.KernelGap
