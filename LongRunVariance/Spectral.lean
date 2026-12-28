/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Comparison
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-!
# Weights with an integrable spectral density

Weights of the form `cosTransform g (p t - p s) = ∫ cos ((p t - p s) ξ) * g ξ dξ`, with `g` integrable,
factor through a Hilbert space. The bounds are pathwise and monotone in `|g|`, so one density dominates
a whole family of kernels at once. This gives uniformity over bandwidths.

## Main definitions

* `cosTransform g x = ∫ cos (x * ξ) * g ξ`.
* `spectralGramSum I p g x = ∑ₜ ∑ₛ cosTransform g (p t - p s) * ⟪x t, x s⟫`.

## Main results

* `tendsto_cosTransform_cocompact`: the Riemann-Lebesgue lemma.
* `schurBound_cosTransform`: the Schur bound is `∫ |g|`.
* `norm_weightedForm_cosTransform_le`: for `|g| ≤ m`, the weighted form with the kernel of `g` is at most
  `‖B‖ * √(spectralGramSum m x) * √(spectralGramSum m y)`.
* `spectralGramSum_le_mul_sum_sq`: a bound for `spectralGramSum` by `∑ₜ ‖x t‖ ^ 2`.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace LongRunVariance

/-- The cosine transform of `g`. -/
noncomputable def cosTransform (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ ξ, Real.cos (x * ξ) * g ξ

theorem integrable_cos_mul {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    Integrable fun ξ => Real.cos (x * ξ) * g ξ :=
  hg.bdd_mul (c := 1) (by fun_prop) (.of_forall fun ξ => by simpa using Real.abs_cos_le_one _)

theorem abs_cosTransform_le {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    |cosTransform g x| ≤ ∫ ξ, |g ξ| := by
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_cos_mul hg x).abs hg.abs
    fun ξ => ?_)
  beta_reduce
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

theorem cosTransform_neg (g : ℝ → ℝ) (x : ℝ) : cosTransform g (-x) = cosTransform g x := by
  simp [cosTransform, Real.cos_neg]

theorem continuous_cosTransform {g : ℝ → ℝ} (hg : Integrable g) : Continuous (cosTransform g) := by
  refine continuous_of_dominated (bound := fun ξ => |g ξ|)
    (fun x => (integrable_cos_mul hg x).aestronglyMeasurable) (fun x => .of_forall fun ξ => ?_) hg.abs
    (.of_forall fun ξ => by fun_prop)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The Riemann-Lebesgue lemma for the cosine transform. -/
theorem tendsto_cosTransform_cocompact {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (cosTransform g) (cocompact ℝ) (𝓝 0) := by
  have h1 := Real.tendsto_integral_exp_smul_cocompact fun ξ => (g ξ : ℂ)
  have h2 : Tendsto (fun x : ℝ => x / (2 * Real.pi)) (cocompact ℝ) (cocompact ℝ) := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_cocompact_mul_right₀ (inv_ne_zero (by positivity))
  have h3 := (Complex.continuous_re.tendsto 0).comp (h1.comp h2)
  refine h3.congr fun x => ?_
  have e : ∀ ξ : ℝ, Real.fourierChar (-(ξ * (x / (2 * Real.pi)))) • (g ξ : ℂ) =
      Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (g ξ : ℂ) := fun ξ => by
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    congr 3
    push_cast
    field_simp
  have hint : Integrable fun ξ : ℝ => Complex.exp ((-(x * ξ) : ℝ) * Complex.I) * (g ξ : ℂ) :=
    (hg.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun ξ => (Complex.norm_exp_ofReal_mul_I _).le)
  simp only [Function.comp_apply, e]
  have h4 := integral_re hint
  simp only [RCLike.re_eq_complex_re] at h4
  rw [← h4, cosTransform]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  beta_reduce
  rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

variable {α : Type*} {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Factorization of the kernel of an integrable density. -/
theorem exists_spectral_factor {g : ℝ → ℝ} (hg : Integrable g) (p : α → ℝ) :
    ∃ u v : α → Lp ℂ 2 (volume : Measure ℝ),
      (∀ t s, ⟪u t, v s⟫_ℝ = cosTransform g (p t - p s)) ∧
      (∀ t s, ⟪u t, u s⟫_ℝ = cosTransform (fun ξ => |g ξ|) (p t - p s)) ∧
      (∀ t s, ⟪v t, v s⟫_ℝ = cosTransform (fun ξ => |g ξ|) (p t - p s)) := by
  let e : α → ℝ → ℂ := fun t ξ => Complex.exp ((p t * ξ : ℝ) * Complex.I)
  have he : ∀ t ξ, ‖e t ξ‖ = 1 := fun t ξ => Complex.norm_exp_ofReal_mul_I _
  have hem : ∀ t, Measurable (e t) := fun t => by fun_prop
  have hin : ∀ t s ξ (a b : ℝ), ⟪(a : ℂ) * e t ξ, (b : ℂ) * e s ξ⟫_ℝ =
      Real.cos ((p t - p s) * ξ) * (a * b) := by
    intro t s ξ a b
    simp only [e, Complex.inner]
    rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, sub_mul, Real.cos_sub]
    simp [-Complex.ofReal_mul, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im]
    ring
  have hgm := hg.aestronglyMeasurable
  have hr : AEStronglyMeasurable (fun ξ => √|g ξ|) volume :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hgm.norm
  let σ : ℝ → ℝ := fun ξ => if 0 ≤ g ξ then √|g ξ| else -√|g ξ|
  have hσ1 : ∀ ξ, √|g ξ| * σ ξ = g ξ := by
    intro ξ
    by_cases h : 0 ≤ g ξ
    · simp only [σ, h, ite_true]; rw [Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg h]
    · simp only [σ, h, ite_false]
      rw [mul_neg, Real.mul_self_sqrt (abs_nonneg _), abs_of_neg (not_le.1 h), neg_neg]
  have hσ2 : ∀ ξ, σ ξ * σ ξ = |g ξ| := by
    intro ξ
    by_cases h : 0 ≤ g ξ <;> simp only [σ, h, ite_true, ite_false, neg_mul_neg] <;>
      exact Real.mul_self_sqrt (abs_nonneg _)
  have hσm : AEStronglyMeasurable σ volume := by
    have : Measurable fun x : ℝ => if 0 ≤ x then √|x| else -√|x| :=
      Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)
    exact (this.comp_aemeasurable hgm.aemeasurable).aestronglyMeasurable
  have memL : ∀ {a : ℝ → ℝ}, AEStronglyMeasurable a volume → (∀ ξ, a ξ * a ξ = |g ξ|) → ∀ t,
      MemLp (fun ξ => (a ξ : ℂ) * e t ξ) 2 volume := by
    intro a ha h t
    have hm : AEStronglyMeasurable (fun ξ => (a ξ : ℂ) * e t ξ) volume :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable ha).mul (hem t).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine hg.abs.congr (.of_forall fun ξ => ?_)
    simp only [norm_mul, he, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [sq, h]
  have h1 := memL hr fun ξ => Real.mul_self_sqrt (abs_nonneg _)
  have h2 := memL hσm hσ2
  have key : ∀ {a b : ℝ → ℝ} (ha : ∀ t, MemLp (fun ξ => (a ξ : ℂ) * e t ξ) 2 volume)
      (hb : ∀ t, MemLp (fun ξ => (b ξ : ℂ) * e t ξ) 2 volume) t s,
      ⟪(ha t).toLp, (hb s).toLp⟫_ℝ = cosTransform (fun ξ => a ξ * b ξ) (p t - p s) := by
    intro a b ha hb t s
    rw [L2.inner_def, cosTransform]
    refine integral_congr_ae ?_
    filter_upwards [(ha t).coeFn_toLp, (hb s).coeFn_toLp] with ξ e1 e2
    rw [e1, e2, hin]
  refine ⟨fun t => (h1 t).toLp, fun t => (h2 t).toLp, fun t s => ?_, fun t s => ?_, fun t s => ?_⟩
  · rw [key h1 h2]; simp only [hσ1]
  · rw [key h1 h1]; simp only [Real.mul_self_sqrt (abs_nonneg _)]
  · rw [key h2 h2]; simp only [hσ2]

/-- The Schur bound of the kernel of an integrable density, at arbitrary positions `p t`. -/
theorem schurBound_cosTransform {g : ℝ → ℝ} (hg : Integrable g) (I : Finset α) (p : α → ℝ) :
    SchurBound I (fun t s => cosTransform g (p t - p s)) (∫ ξ, |g ξ|) := by
  obtain ⟨u, v, h1, h2, h3⟩ := exists_spectral_factor hg p
  refine .of_inner u v (fun t _ => ?_) (fun t _ => ?_) fun t _ s _ => (h1 t s).symm
  · rw [← real_inner_self_eq_norm_sq, h2]; simp [cosTransform]
  · rw [← real_inner_self_eq_norm_sq, h3]; simp [cosTransform]

/-- The quadratic form of the kernel of the density `g`. For `g ≥ 0` it is
`∫ ‖∑ₜ exp (i * p t * ξ) * x t‖ ^ 2 * g ξ dξ`. -/
noncomputable def spectralGramSum (I : Finset α) (p : α → ℝ) (g : ℝ → ℝ) (x : α → E) : ℝ :=
  ∑ t ∈ I, ∑ s ∈ I, cosTransform g (p t - p s) * ⟪x t, x s⟫_ℝ

theorem spectralGramSum_eq_integral {g : ℝ → ℝ} (hg : Integrable g) (I : Finset α) (p : α → ℝ) (x : α → E) :
    spectralGramSum I p g x =
      ∫ ξ, (∑ t ∈ I, ∑ s ∈ I, Real.cos ((p t - p s) * ξ) * ⟪x t, x s⟫_ℝ) * g ξ := by
  simp_rw [Finset.sum_mul]
  have h1 : ∀ t s, Integrable fun ξ => Real.cos ((p t - p s) * ξ) * ⟪x t, x s⟫_ℝ * g ξ := fun t s =>
    ((integrable_cos_mul hg (p t - p s)).const_mul ⟪x t, x s⟫_ℝ).congr
      (.of_forall fun ξ => by ring)
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ => h1 t s]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun s _ => h1 t s]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cosTransform, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun ξ => by ring)

theorem sum_cos_mul_inner_nonneg (I : Finset α) (p : α → ℝ) (x : α → E) (ξ : ℝ) :
    0 ≤ ∑ t ∈ I, ∑ s ∈ I, Real.cos ((p t - p s) * ξ) * ⟪x t, x s⟫_ℝ := by
  have := gramSum_nonneg I (fun t => (WithLp.toLp 2 ![Real.cos (p t * ξ), Real.sin (p t * ξ)] :
    EuclideanSpace ℝ (Fin 2))) x
  refine this.trans_eq (Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_)
  congr 1
  rw [sub_mul, Real.cos_sub]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- `spectralGramSum` is monotone in the density. -/
theorem spectralGramSum_mono {g m : ℝ → ℝ} (hg : Integrable g) (hm : Integrable m) (h : ∀ ξ, g ξ ≤ m ξ)
    (I : Finset α) (p : α → ℝ) (x : α → E) : spectralGramSum I p g x ≤ spectralGramSum I p m x := by
  rw [spectralGramSum_eq_integral hg, spectralGramSum_eq_integral hm]
  have h1 : ∀ {g : ℝ → ℝ}, Integrable g → Integrable fun ξ =>
      (∑ t ∈ I, ∑ s ∈ I, Real.cos ((p t - p s) * ξ) * ⟪x t, x s⟫_ℝ) * g ξ := by
    intro g hg
    simp_rw [Finset.sum_mul]
    exact integrable_finsetSum _ fun t _ => integrable_finsetSum _ fun s _ =>
      ((integrable_cos_mul hg (p t - p s)).const_mul ⟪x t, x s⟫_ℝ).congr (.of_forall fun ξ => by ring)
  exact integral_mono (h1 hg) (h1 hm) fun ξ =>
    mul_le_mul_of_nonneg_left (h ξ) (sum_cos_mul_inner_nonneg I p x ξ)

theorem spectralGramSum_nonneg {g : ℝ → ℝ} (hg : Integrable g) (h0 : ∀ ξ, 0 ≤ g ξ) (I : Finset α) (p : α → ℝ)
    (x : α → E) : 0 ≤ spectralGramSum I p g x := by
  have := spectralGramSum_mono (integrable_zero _ _ _) hg h0 I p x
  simpa [spectralGramSum, cosTransform] using this

/-- **Pathwise bound, monotone in the density.** -/
theorem norm_weightedForm_cosTransform_le {g m : ℝ → ℝ} (hg : Integrable g) (hm : Integrable m)
    (h : ∀ ξ, |g ξ| ≤ m ξ) (I : Finset α) (p : α → ℝ) (B : E →L[ℝ] F →L[ℝ] G) (x : α → E) (y : α → F) :
    ‖weightedForm I (fun t s => cosTransform g (p t - p s)) B x y‖ ≤
      ‖B‖ * (√(spectralGramSum I p m x) * √(spectralGramSum I p m y)) := by
  obtain ⟨u, v, h1, h2, h3⟩ := exists_spectral_factor hg p
  refine (norm_weightedForm_le I (fun t _ s _ => (h1 t s).symm) B x y).trans ?_
  have e1 : gramSum I u x = spectralGramSum I p (fun ξ => |g ξ|) x := by simp only [gramSum, spectralGramSum, h2]
  have e2 : gramSum I v y = spectralGramSum I p (fun ξ => |g ξ|) y := by simp only [gramSum, spectralGramSum, h3]
  rw [e1, e2]
  have a1 := spectralGramSum_mono hg.abs hm h I p x
  have a2 := spectralGramSum_mono hg.abs hm h I p y
  have : 0 ≤ ‖B‖ := B.opNorm_nonneg
  gcongr

/-- `spectralGramSum` of the density `m ≥ 0` as the `gramSum` of a bounded factor. -/
theorem exists_gramSum_eq_spectralGramSum {m : ℝ → ℝ} (hm : Integrable m) (h0 : ∀ ξ, 0 ≤ m ξ) (p : α → ℝ) :
    ∃ u : α → Lp ℂ 2 (volume : Measure ℝ), (∀ t, ‖u t‖ ^ 2 = ∫ ξ, m ξ) ∧
      ∀ (I : Finset α) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : α → E),
        spectralGramSum I p m x = gramSum I u x := by
  obtain ⟨u, v, h1, h2, h3⟩ := exists_spectral_factor hm p
  have e : (fun ξ => |m ξ|) = m := funext fun ξ => abs_of_nonneg (h0 ξ)
  rw [e] at h2
  refine ⟨u, fun t => ?_, fun I E _ _ x => by simp only [gramSum, spectralGramSum, h2]⟩
  rw [← real_inner_self_eq_norm_sq, h2]; simp [cosTransform]

/-- A row-sum bound for `spectralGramSum`. -/
theorem spectralGramSum_le_mul_sum_sq {m : ℝ → ℝ} (I : Finset α) (p : α → ℝ) {A : ℝ}
    (hA : ∀ t ∈ I, ∑ s ∈ I, |cosTransform m (p t - p s)| ≤ A) (x : α → E) :
    spectralGramSum I p m x ≤ A * ∑ t ∈ I, ‖x t‖ ^ 2 := by
  have h1 : ∀ t s, cosTransform m (p t - p s) * ⟪x t, x s⟫_ℝ ≤
      |cosTransform m (p t - p s)| * ‖x t‖ ^ 2 / 2 + |cosTransform m (p s - p t)| * ‖x s‖ ^ 2 / 2 := by
    intro t s
    have e : cosTransform m (p s - p t) = cosTransform m (p t - p s) := by
      rw [← cosTransform_neg, neg_sub]
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    have h2 : |⟪x t, x s⟫_ℝ| ≤ ‖x t‖ ^ 2 / 2 + ‖x s‖ ^ 2 / 2 := by
      have := abs_real_inner_le_norm (x t) (x s)
      nlinarith [sq_nonneg (‖x t‖ - ‖x s‖)]
    calc _ ≤ |cosTransform m (p t - p s)| * (‖x t‖ ^ 2 / 2 + ‖x s‖ ^ 2 / 2) := by gcongr
      _ = _ := by ring
  calc spectralGramSum I p m x ≤ ∑ t ∈ I, ∑ s ∈ I, (|cosTransform m (p t - p s)| * ‖x t‖ ^ 2 / 2 +
        |cosTransform m (p s - p t)| * ‖x s‖ ^ 2 / 2) :=
        Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun s _ => h1 t s
    _ = ∑ t ∈ I, (∑ s ∈ I, |cosTransform m (p t - p s)|) * ‖x t‖ ^ 2 := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun t s => |cosTransform m (p s - p t)| * ‖x s‖ ^ 2 / 2),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hA t ht) (sq_nonneg _)

end LongRunVariance
