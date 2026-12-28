/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Weights that factor through a Hilbert space

A weighted double sum `∑ₜ ∑ₛ w t s • B (x t) (y s)` is controlled by the size of the vectors `x t`
and `y s` when the weights factor as `w t s = ⟪u t, v s⟫` with `u` and `v` bounded in some Hilbert
space (`w` is a bounded Schur multiplier). This class contains positive semidefinite weights with
bounded diagonal, kernels `k (t - s)` with an integrable Fourier transform, and cluster weights, and it
is closed under sums and scaling. The bound is pathwise, so it needs no assumption on the randomness.

## Main definitions

* `weightedForm I w B x y = ∑ t ∈ I, ∑ s ∈ I, w t s • B (x t) (y s)`.
* `gramSum I u x = ∑ t ∈ I, ∑ s ∈ I, ⟪u t, u s⟫ * ⟪x t, x s⟫`, the squared norm of `∑ₜ u t ⊗ x t`.
* `SchurBound I w C`: `w t s = ⟪u t, v s⟫` on `I`, with `‖u t‖ ^ 2 ≤ C` and `‖v s‖ ^ 2 ≤ C`.

## Main results

* `norm_weightedForm_le`: `‖∑ₜ ∑ₛ ⟪u t, v s⟫ • B (x t) (y s)‖ ≤ ‖B‖ √(gramSum u x) √(gramSum v y)`.
* `gramSum_map_le`: `gramSum (T ∘ u) x ≤ ‖T‖ ^ 2 * gramSum u x` for a bounded operator `T`.
* `gramSum_sum_le`: a weighted Cauchy-Schwarz inequality for `gramSum u (∑ⱼ x j)`.
-/

open scoped InnerProductSpace

namespace LongRunVariance

variable {α : Type*} {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weighted double sum `∑ t ∈ I, ∑ s ∈ I, w t s • B (x t) (y s)`. -/
def weightedForm (I : Finset α) (w : α → α → ℝ) (B : E →L[ℝ] F →L[ℝ] G) (x : α → E) (y : α → F) : G :=
  ∑ t ∈ I, ∑ s ∈ I, w t s • B (x t) (y s)

/-- The squared norm of `∑ t ∈ I, u t ⊗ x t` in the Hilbert tensor product. -/
def gramSum (I : Finset α) (u : α → H) (x : α → E) : ℝ :=
  ∑ t ∈ I, ∑ s ∈ I, ⟪u t, u s⟫_ℝ * ⟪x t, x s⟫_ℝ

theorem gramSum_comm (I : Finset α) (u : α → H) (x : α → E) : gramSum I u x = gramSum I x u := by
  simp only [gramSum, mul_comm]

/-- Finitely many vectors have coordinates in one orthonormal system. -/
theorem exists_coordinates (I : Finset α) (u v : α → H) :
    ∃ (N : ℕ) (a b : Fin N → α → ℝ), (∀ t ∈ I, ∀ s ∈ I, ⟪u t, v s⟫_ℝ = ∑ k, a k t * b k s) ∧
      (∀ t ∈ I, ∀ s ∈ I, ⟪u t, u s⟫_ℝ = ∑ k, a k t * a k s) ∧
      (∀ t ∈ I, ∀ s ∈ I, ⟪v t, v s⟫_ℝ = ∑ k, b k t * b k s) := by
  classical
  set V : Submodule ℝ H := Submodule.span ℝ ((I.image u ∪ I.image v : Finset H) : Set H)
  have hu : ∀ t ∈ I, u t ∈ V := fun t ht => Submodule.subset_span (by
    simp only [Finset.coe_union, Finset.coe_image]; exact Or.inl ⟨t, ht, rfl⟩)
  have hv : ∀ t ∈ I, v t ∈ V := fun t ht => Submodule.subset_span (by
    simp only [Finset.coe_union, Finset.coe_image]; exact Or.inr ⟨t, ht, rfl⟩)
  let e := stdOrthonormalBasis ℝ V
  have key : ∀ x y : V, ⟪(x : H), (y : H)⟫_ℝ = ∑ k, ⟪(e k : H), (x : H)⟫_ℝ * ⟪(e k : H), (y : H)⟫_ℝ := by
    intro x y
    have := e.sum_inner_mul_inner x y
    simp only [Submodule.coe_inner] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
  refine ⟨_, fun k t => ⟪(e k : H), u t⟫_ℝ, fun k t => ⟪(e k : H), v t⟫_ℝ, ?_, ?_, ?_⟩
  · exact fun t ht s hs => key ⟨u t, hu t ht⟩ ⟨v s, hv s hs⟩
  · exact fun t ht s hs => key ⟨u t, hu t ht⟩ ⟨u s, hu s hs⟩
  · exact fun t ht s hs => key ⟨v t, hv t ht⟩ ⟨v s, hv s hs⟩

theorem gramSum_eq_of_coordinates {I : Finset α} {u : α → H} {κ : Type*} [Fintype κ] {a : κ → α → ℝ}
    (ha : ∀ t ∈ I, ∀ s ∈ I, ⟪u t, u s⟫_ℝ = ∑ k, a k t * a k s) (x : α → E) :
    gramSum I u x = ∑ k, ‖∑ t ∈ I, a k t • x t‖ ^ 2 := by
  have h1 : ∀ k, ‖∑ t ∈ I, a k t • x t‖ ^ 2 = ∑ t ∈ I, ∑ s ∈ I, a k t * a k s * ⟪x t, x s⟫_ℝ := by
    intro k
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [ha t ht s hs, Finset.sum_mul]

theorem gramSum_nonneg (I : Finset α) (u : α → H) (x : α → E) : 0 ≤ gramSum I u x := by
  obtain ⟨N, a, b, -, ha, -⟩ := exists_coordinates I u u
  rw [gramSum_eq_of_coordinates ha]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Pathwise bound for weights that factor through a Hilbert space.** -/
theorem norm_weightedForm_le (I : Finset α) {w : α → α → ℝ} {u v : α → H}
    (hw : ∀ t ∈ I, ∀ s ∈ I, w t s = ⟪u t, v s⟫_ℝ) (B : E →L[ℝ] F →L[ℝ] G) (x : α → E) (y : α → F) :
    ‖weightedForm I w B x y‖ ≤ ‖B‖ * (√(gramSum I u x) * √(gramSum I v y)) := by
  obtain ⟨N, a, b, hab, ha, hb⟩ := exists_coordinates I u v
  have h1 : weightedForm I w B x y =
      ∑ k, B (∑ t ∈ I, a k t • x t) (∑ s ∈ I, b k s • y s) := by
    simp only [weightedForm, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
    symm
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hw t ht s hs, hab t ht s hs, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
  rw [h1, gramSum_eq_of_coordinates ha, gramSum_eq_of_coordinates hb]
  calc _ ≤ ∑ k, ‖B‖ * (‖∑ t ∈ I, a k t • x t‖ * ‖∑ s ∈ I, b k s • y s‖) := by
        refine norm_sum_le_of_le _ fun k _ => ?_
        rw [← mul_assoc]; exact B.le_opNorm₂ _ _
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) B.opNorm_nonneg

/-- A bounded operator applied to the factor increases `gramSum` by at most its squared norm. -/
theorem gramSum_map_le {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] (I : Finset α)
    (T : H →L[ℝ] H') (u : α → H) (x : α → E) :
    gramSum I (fun t => T (u t)) x ≤ ‖T‖ ^ 2 * gramSum I u x := by
  obtain ⟨N, a, b, -, ha, -⟩ := exists_coordinates I x x
  rw [gramSum_comm, gramSum_comm I u, gramSum_eq_of_coordinates ha, gramSum_eq_of_coordinates ha, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_pow]
  have : ∑ t ∈ I, a k t • T (u t) = T (∑ t ∈ I, a k t • u t) := by simp
  rw [this]
  gcongr
  exact T.le_opNorm _

/-- A weighted Cauchy-Schwarz inequality for a sum of sequences. -/
theorem gramSum_sum_le {β : Type*} (I : Finset α) (u : α → H) (J : Finset β) {b : β → ℝ}
    (hb : ∀ j ∈ J, 0 < b j) (x : β → α → E) :
    gramSum I u (fun t => ∑ j ∈ J, x j t) ≤ (∑ j ∈ J, (b j)⁻¹) * ∑ j ∈ J, b j * gramSum I u (x j) := by
  obtain ⟨N, a, -, -, ha, -⟩ := exists_coordinates I u u
  simp only [gramSum_eq_of_coordinates ha]
  simp_rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin N)))]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : ∑ t ∈ I, a k t • ∑ j ∈ J, x j t = ∑ j ∈ J, ∑ t ∈ I, a k t • x j t := by
    simp_rw [Finset.smul_sum]; exact Finset.sum_comm
  rw [h1]
  calc _ ≤ (∑ j ∈ J, ‖∑ t ∈ I, a k t • x j t‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j hj => (inv_pos.2 (hb j hj)).le)
        (fun j hj => mul_nonneg (hb j hj).le (sq_nonneg _)) fun j hj => ?_
      rw [← mul_assoc, inv_mul_cancel₀ (hb j hj).ne', one_mul]

theorem gramSum_add_le (I : Finset α) (u : α → H) (x y : α → E) :
    gramSum I u (fun t => x t + y t) ≤ 2 * gramSum I u x + 2 * gramSum I u y := by
  have := gramSum_sum_le I u (Finset.univ : Finset Bool) (b := fun _ => 1) (fun _ _ => one_pos)
    (fun j => cond j x y)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, inv_one, one_mul] at this
  linarith

/-- Orthogonal vectors: only the diagonal of `gramSum` remains. -/
theorem gramSum_of_orthogonal {I : Finset α} (u : α → H) {x : α → E}
    (hx : ∀ t ∈ I, ∀ s ∈ I, t ≠ s → ⟪x t, x s⟫_ℝ = 0) :
    gramSum I u x = ∑ t ∈ I, ‖u t‖ ^ 2 * ‖x t‖ ^ 2 := by
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single t (fun s hs hst => by rw [hx t ht s hs hst.symm, mul_zero])
    (fun h => absurd ht h), real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-! ### Schur bounds -/

/-- The weights `w` factor on `I` through a Hilbert space with factors of squared norm at most `C`. -/
def SchurBound (I : Finset α) (w : α → α → ℝ) (C : ℝ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (u v : α → H),
    (∀ t ∈ I, ‖u t‖ ^ 2 ≤ C) ∧ (∀ s ∈ I, ‖v s‖ ^ 2 ≤ C) ∧ ∀ t ∈ I, ∀ s ∈ I, w t s = ⟪u t, v s⟫_ℝ

/-- A factorization through a Hilbert space in any universe gives a Schur bound. -/
theorem SchurBound.of_inner {I : Finset α} {w : α → α → ℝ} {C : ℝ} (u v : α → H)
    (hu : ∀ t ∈ I, ‖u t‖ ^ 2 ≤ C) (hv : ∀ s ∈ I, ‖v s‖ ^ 2 ≤ C)
    (hw : ∀ t ∈ I, ∀ s ∈ I, w t s = ⟪u t, v s⟫_ℝ) : SchurBound I w C := by
  obtain ⟨N, a, b, hab, ha, hb⟩ := exists_coordinates I u v
  have hn : ∀ (c : Fin N → α → ℝ) t, ‖(WithLp.toLp 2 fun k => c k t : EuclideanSpace ℝ (Fin N))‖ ^ 2 =
      ∑ k, c k t * c k t := fun c t => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ => by simp [sq]
  refine ⟨EuclideanSpace ℝ (Fin N), inferInstance, inferInstance, fun t => WithLp.toLp 2 fun k => a k t,
    fun t => WithLp.toLp 2 fun k => b k t, fun t ht => ?_, fun t ht => ?_, fun t ht s hs => ?_⟩
  · rw [hn, ← ha t ht t ht, real_inner_self_eq_norm_sq]; exact hu t ht
  · rw [hn, ← hb t ht t ht, real_inner_self_eq_norm_sq]; exact hv t ht
  · rw [hw t ht s hs, hab t ht s hs]
    simp [PiLp.inner_apply, mul_comm]

namespace SchurBound

variable {I : Finset α} {w w' : α → α → ℝ} {C C' : ℝ}

theorem congr (h : SchurBound I w C) (hw : ∀ t ∈ I, ∀ s ∈ I, w' t s = w t s) : SchurBound I w' C := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  exact ⟨H, i1, i2, u, v, hu, hv, fun t ht s hs => (hw t ht s hs).trans (h t ht s hs)⟩

theorem mono (h : SchurBound I w C) (hC : C ≤ C') : SchurBound I w C' := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  exact ⟨H, i1, i2, u, v, fun t ht => (hu t ht).trans hC, fun t ht => (hv t ht).trans hC, h⟩

theorem subset (h : SchurBound I w C) {J : Finset α} (hJ : J ⊆ I) : SchurBound J w C := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  exact ⟨H, i1, i2, u, v, fun t ht => hu t (hJ ht), fun t ht => hv t (hJ ht),
    fun t ht s hs => h t (hJ ht) s (hJ hs)⟩

theorem abs_le (h : SchurBound I w C) {t s : α} (ht : t ∈ I) (hs : s ∈ I) : |w t s| ≤ C := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  rw [h t ht s hs]
  have := abs_real_inner_le_norm (u t) (v s)
  nlinarith [hu t ht, hv s hs, sq_nonneg (‖u t‖ - ‖v s‖)]

theorem add (h : SchurBound I w C) (h' : SchurBound I w' C') :
    SchurBound I (fun t s => w t s + w' t s) (C + C') := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  obtain ⟨H', i1', i2', u', v', hu', hv', h'⟩ := h'
  refine ⟨WithLp 2 (H × H'), inferInstance, inferInstance, fun t => WithLp.toLp 2 (u t, u' t),
    fun t => WithLp.toLp 2 (v t, v' t), fun t ht => ?_, fun t ht => ?_, fun t ht s hs => ?_⟩
  · rw [WithLp.prod_norm_sq_eq_of_L2]; exact add_le_add (hu t ht) (hu' t ht)
  · rw [WithLp.prod_norm_sq_eq_of_L2]; exact add_le_add (hv t ht) (hv' t ht)
  · beta_reduce
    rw [WithLp.prod_inner_apply, h t ht s hs, h' t ht s hs]

theorem neg (h : SchurBound I w C) : SchurBound I (fun t s => -w t s) C := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  exact ⟨H, i1, i2, u, fun t => -v t, hu, fun t ht => by simpa using hv t ht,
    fun t ht s hs => by beta_reduce; rw [inner_neg_right, h t ht s hs]⟩

theorem sub (h : SchurBound I w C) (h' : SchurBound I w' C') :
    SchurBound I (fun t s => w t s - w' t s) (C + C') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (h : SchurBound I w C) (c : ℝ) : SchurBound I (fun t s => c * w t s) (|c| * C) := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  have e : √|c| * √|c| = |c| := Real.mul_self_sqrt (abs_nonneg c)
  have hs : (SignType.sign c : ℝ) * |c| = c := sign_mul_abs c
  refine ⟨H, i1, i2, fun t => √|c| • u t, fun t => ((SignType.sign c : ℝ) * √|c|) • v t,
    fun t ht => ?_, fun t ht => ?_, fun t ht s hs' => ?_⟩
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (abs_nonneg c)]
    exact mul_le_mul_of_nonneg_left (hu t ht) (abs_nonneg c)
  · have h1 : ((SignType.sign c : ℝ)) ^ 2 ≤ 1 := by
      rcases lt_trichotomy c 0 with h | h | h <;> simp [h]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (abs_nonneg c)]
    have h2 : (SignType.sign c : ℝ) ^ 2 * |c| ≤ |c| := by nlinarith [abs_nonneg c]
    exact mul_le_mul h2 (hv t ht) (sq_nonneg _) (abs_nonneg c)
  · beta_reduce
    rw [real_inner_smul_left, real_inner_smul_right, h t ht s hs', ← mul_assoc]
    congr 1
    calc c = (SignType.sign c : ℝ) * |c| := hs.symm
      _ = _ := by rw [← e]; simp only [e]; rw [mul_comm (√|c|), mul_assoc, e]

theorem swap (h : SchurBound I w C) : SchurBound I (fun t s => w s t) C := by
  obtain ⟨H, i1, i2, u, v, hu, hv, h⟩ := h
  exact ⟨H, i1, i2, v, u, hv, hu, fun t ht s hs => by beta_reduce; rw [h s hs t ht, real_inner_comm]⟩

/-- Constant weights. -/
theorem const (I : Finset α) : SchurBound I (fun _ _ => 1) 1 :=
  ⟨ℝ, inferInstance, inferInstance, fun _ => 1, fun _ => 1, by simp, by simp, by simp⟩

/-- Cluster weights: `w t s = 1` when `t` and `s` belong to the same cluster and `0` otherwise. -/
theorem cluster {γ : Type*} [DecidableEq γ] (I : Finset α) (g : α → γ) :
    SchurBound I (fun t s => if g t = g s then 1 else 0) 1 := by
  classical
  let J := I.image g
  refine .of_inner (H := EuclideanSpace ℝ J)
    (fun t => if h : g t ∈ J then EuclideanSpace.single ⟨g t, h⟩ 1 else 0)
    (fun t => if h : g t ∈ J then EuclideanSpace.single ⟨g t, h⟩ 1 else 0) ?_ ?_ ?_
  · intro t ht; simp [J, Finset.mem_image_of_mem g ht]
  · intro t ht; simp [J, Finset.mem_image_of_mem g ht]
  · intro t ht s hs
    have h1 : g t ∈ J := Finset.mem_image_of_mem g ht
    have h2 : g s ∈ J := Finset.mem_image_of_mem g hs
    by_cases h : g t = g s <;> simp [h1, h2, h, EuclideanSpace.inner_single_left]

end SchurBound

end LongRunVariance
