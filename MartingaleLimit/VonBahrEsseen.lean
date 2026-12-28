/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The von Bahr–Esseen inequality for martingale differences

Sources:
* J. Davidson, *Stochastic Limit Theory*, 2nd ed. (Oxford University Press, 2021):
  Theorem 11.21 (p. 232), its iteration (11.85) (p. 233), and Theorem 16.23 (p. 333):
  for an m.d. sequence and `0 < p ≤ 2`, `E|Sₙ|ᵖ ≤ 2 ∑ₜ E|Xₜ|ᵖ` (16.58).
* B. von Bahr and C.-G. Esseen, "Inequalities for the `r`th absolute moment of a sum of random
  variables, `1 ≤ r ≤ 2`", *Ann. Math. Statist.* 36 (1965), 299–303: Theorem 2 (p. 301), under
  the condition `E(X_{m+1} | S_m) = 0`.

Both sources prove the one-step inequality `E|X + Y|ᵖ ≤ E|X|ᵖ + 2 E|Y|ᵖ` with characteristic
functions and a symmetrization. Here it is proved from the elementary pointwise inequality
`|a + b|ᵖ ≤ |a|ᵖ + p ψ(a) b + 2 |b|ᵖ` for `1 < p ≤ 2`, where `ψ(a) = |a|^(p-2) a = sgn(a)|a|^(p-1)`:
the cross term `p ψ(Z) Y` has zero mean when `Z` is `m`-measurable and `E(Y | m) = 0`. For
`0 < p ≤ 1` the inequality is the `c_r` inequality and needs no condition. This route drops the
book's hypothesis `𝒢 ⊆ σ(Y)` in 11.21.

## Main statements

* `MartingaleLimit.abs_add_rpow_le`: the pointwise inequality, `1 < p ≤ 2`.
* `MartingaleLimit.integral_abs_add_rpow_le`: D 11.21, `E|Z + Y|ᵖ ≤ E|Z|ᵖ + 2 E|Y|ᵖ`.
* `MartingaleLimit.integral_abs_sum_rpow_le_of_condExp_eq_zero`: the iteration, for any family
  of conditioning σ-algebras.
* `MartingaleLimit.integral_abs_sum_rpow_le`: D 16.23, martingale difference sequences.
* `MartingaleLimit.integral_abs_sum_rpow_le_of_condExp_sum_eq_zero`: von Bahr–Esseen Theorem 2.
* `MartingaleLimit.integral_abs_rpow_le_of_martingale`: the martingale form
  `E|Sₙ|ᵖ ≤ E|S₀|ᵖ + 2 ∑_{t<n} E|S_{t+1} - S_t|ᵖ`.

Integrability is assumed as `MemLp · (ENNReal.ofReal p) μ` for each summand, so that all Bochner
integrals are genuine. The measure is any finite measure (the sources: a probability measure).
Indices start at `0`: `Sₙ = ∑_{t<n} X t`, and the m.d. condition is `E(X (t+1) | ℱ t) = 0`.
-/

open MeasureTheory Set Finset

namespace MartingaleLimit

section Pointwise

variable {p : ℝ}

/-- `|x|^(p-2) x = x^(p-1)` for `x ≥ 0` and `p > 1`. -/
private lemma abs_rpow_sub_two_mul_of_nonneg (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    |x| ^ (p - 2) * x = x ^ (p - 1) := by
  rw [abs_of_nonneg hx, ← Real.rpow_add_one' hx (by linarith)]
  congr 1
  ring

/-- `ψ(-x) = -ψ(x)` for `ψ(x) = |x|^(p-2) x`. -/
private lemma abs_rpow_sub_two_mul_neg (x : ℝ) :
    |(-x)| ^ (p - 2) * (-x) = -(|x| ^ (p - 2) * x) := by
  rw [abs_neg, mul_neg]

/-- `|ψ(x)| = |x|^(p-1)`. -/
private lemma abs_abs_rpow_sub_two_mul (hp : 1 < p) (x : ℝ) :
    |(|x| ^ (p - 2) * x)| = |x| ^ (p - 1) := by
  have h := abs_rpow_sub_two_mul_of_nonneg hp (abs_nonneg x)
  rw [abs_abs] at h
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _), h]

/-- Hölder continuity of `ψ(x) = |x|^(p-2) x` with exponent `p - 1` and constant `2`. -/
private lemma abs_rpow_sub_two_mul_add_sub_le (hp : 1 < p) (hp2 : p ≤ 2) (u : ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    |u + b| ^ (p - 2) * (u + b) - |u| ^ (p - 2) * u ≤ 2 * b ^ (p - 1) := by
  have hq0 : 0 ≤ p - 1 := by linarith
  have hq1 : p - 1 ≤ 1 := by linarith
  have hbq : 0 ≤ b ^ (p - 1) := Real.rpow_nonneg hb _
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_rpow_sub_two_mul_of_nonneg hp (by linarith), abs_rpow_sub_two_mul_of_nonneg hp hu]
    have := Real.rpow_add_le_add_rpow hu hb hq0 hq1
    linarith
  rcases le_or_gt (u + b) 0 with hub | hub
  · have h1 := abs_rpow_sub_two_mul_neg (p := p) (u + b)
    have h2 := abs_rpow_sub_two_mul_neg (p := p) u
    rw [abs_rpow_sub_two_mul_of_nonneg hp (by linarith)] at h1 h2
    have h3 := Real.rpow_add_le_add_rpow (neg_nonneg.2 hub) hb hq0 hq1
    rw [show -(u + b) + b = -u by ring] at h3
    linarith
  · have h2 := abs_rpow_sub_two_mul_neg (p := p) u
    rw [abs_rpow_sub_two_mul_of_nonneg hp (by linarith)] at h2
    rw [abs_rpow_sub_two_mul_of_nonneg hp hub.le]
    have h3 : (u + b) ^ (p - 1) ≤ b ^ (p - 1) := Real.rpow_le_rpow hub.le (by linarith) hq0
    have h4 : (-u) ^ (p - 1) ≤ b ^ (p - 1) := Real.rpow_le_rpow (by linarith) (by linarith) hq0
    linarith

/-- The pointwise inequality for `b ≥ 0`. -/
private lemma abs_add_rpow_le_of_nonneg (hp : 1 < p) (hp2 : p ≤ 2) (a : ℝ) {b : ℝ}
    (hb : 0 ≤ b) :
    |a + b| ^ p ≤ |a| ^ p + p * (|a| ^ (p - 2) * a) * b + 2 * |b| ^ p := by
  set F : ℝ → ℝ := fun x => |a| ^ p + p * (|a| ^ (p - 2) * a) * x + 2 * |x| ^ p - |a + x| ^ p
    with hF
  set F' : ℝ → ℝ := fun x => p * (|a| ^ (p - 2) * a) + 2 * (p * |x| ^ (p - 2) * x)
    - p * |a + x| ^ (p - 2) * (a + x) with hF'
  have hder : ∀ x, HasDerivAt F (F' x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => |a + x| ^ p) (p * |a + x| ^ (p - 2) * (a + x) * 1) x :=
      (hasDerivAt_abs_rpow (a + x) hp).comp x ((hasDerivAt_id x).const_add a)
    have h2 := hasDerivAt_abs_rpow x hp
    have h3 : HasDerivAt (fun x : ℝ => p * (|a| ^ (p - 2) * a) * x) (p * (|a| ^ (p - 2) * a) * 1)
        x := (hasDerivAt_id x).const_mul _
    have := ((h3.const_add (|a| ^ p)).add (h2.const_mul 2)).sub h1
    simp only [mul_one] at this
    exact this
  have hmono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hder x).continuousAt.continuousWithinAt)
      (fun x _ => (hder x).hasDerivWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hH := abs_rpow_sub_two_mul_add_sub_le hp hp2 a hx0
    have hpsi := abs_rpow_sub_two_mul_of_nonneg hp hx0
    have hp0 : 0 ≤ p := by linarith
    simp only [hF']
    have : 0 ≤ p * (2 * x ^ (p - 1) - (|a + x| ^ (p - 2) * (a + x) - |a| ^ (p - 2) * a)) :=
      mul_nonneg hp0 (by linarith)
    calc 0 ≤ p * (2 * x ^ (p - 1) - (|a + x| ^ (p - 2) * (a + x) - |a| ^ (p - 2) * a)) := this
      _ = _ := by rw [← hpsi]; ring
  have h0 : F 0 = 0 := by
    simp [hF, Real.zero_rpow (by linarith : p ≠ 0)]
  have := hmono (Set.mem_Ici.2 le_rfl) hb hb
  rw [h0] at this
  simp only [hF] at this
  linarith

/-- **Pointwise von Bahr–Esseen inequality.** For `1 < p ≤ 2` and real `a, b`,
`|a + b|ᵖ ≤ |a|ᵖ + p ψ(a) b + 2|b|ᵖ` with `ψ(a) = |a|^(p-2) a = sgn(a)|a|^(p-1)`, the derivative
of `|a|ᵖ / p`. This is the elementary replacement for the characteristic-function argument of
Davidson (2021), (11.76)–(11.84), p. 231–232. -/
theorem abs_add_rpow_le (hp : 1 < p) (hp2 : p ≤ 2) (a b : ℝ) :
    |a + b| ^ p ≤ |a| ^ p + p * (|a| ^ (p - 2) * a) * b + 2 * |b| ^ p := by
  rcases le_total 0 b with hb | hb
  · exact abs_add_rpow_le_of_nonneg hp hp2 a hb
  · have := abs_add_rpow_le_of_nonneg hp hp2 (-a) (neg_nonneg.2 hb)
    rw [abs_rpow_sub_two_mul_neg, show -a + -b = -(a + b) by ring, abs_neg, abs_neg,
      abs_neg] at this
    linarith

/-- `x^(p-1) y ≤ xᵖ + yᵖ` for `x, y ≥ 0`, `p ≥ 1`: the integrability bound for the cross term. -/
private lemma rpow_sub_one_mul_le (hp : 1 ≤ p) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (p - 1) * y ≤ x ^ p + y ^ p := by
  have hq : 0 ≤ p - 1 := by linarith
  have ex : ∀ z : ℝ, 0 ≤ z → z ^ p = z ^ (p - 1) * z := fun z hz => by
    rw [← Real.rpow_add_one' hz (by linarith)]; congr 1; ring
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx _
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy _
  rcases le_total x y with hxy | hxy
  · have : x ^ (p - 1) * y ≤ y ^ (p - 1) * y :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxy hq) hy
    rw [ex y hy]; linarith
  · have : x ^ (p - 1) * y ≤ x ^ (p - 1) * x :=
      mul_le_mul_of_nonneg_left hxy (Real.rpow_nonneg hx _)
    rw [ex x hx]; linarith

/-- The `c_r` inequality `|a + b|ᵖ ≤ |a|ᵖ + |b|ᵖ`, `0 ≤ p ≤ 1`. -/
private lemma abs_add_rpow_le_add (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    |a + b| ^ p ≤ |a| ^ p + |b| ^ p :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hp0).trans
    (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp0 hp1)

end Pointwise

section Integral

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {p : ℝ}

private lemma integrable_abs_rpow {f : Ω → ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    Integrable (fun ω => |f ω| ^ p) μ := by
  have := hf.integrable_norm_rpow (by simpa using hp) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using this

/-- **Davidson (2021), Theorem 11.21 (p. 232).** If `Z` is `m`-measurable, `E(Y | m) = 0`, both
are in `Lᵖ` and `0 < p ≤ 2`, then `E|Z + Y|ᵖ ≤ E|Z|ᵖ + 2 E|Y|ᵖ`, (11.83).
The book also assumes `m ⊆ σ(Y)` (needed for its symmetrization argument); this proof, via
`abs_add_rpow_le`, does not. The book's "`Lʳ`-bounded" for a single variable means `Lᵖ`, here
`MemLp · (ENNReal.ofReal p) μ`. For `p ≤ 1` the condition `E(Y | m) = 0` is not used. -/
theorem integral_abs_add_rpow_le [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0)
    (hp0 : 0 < p) (hp2 : p ≤ 2) {Z Y : Ω → ℝ} (hZm : StronglyMeasurable[m] Z)
    (hZ : MemLp Z (ENNReal.ofReal p) μ) (hY : MemLp Y (ENNReal.ofReal p) μ)
    (hYm : μ[Y | m] =ᵐ[μ] 0) :
    ∫ ω, |Z ω + Y ω| ^ p ∂μ ≤ ∫ ω, |Z ω| ^ p ∂μ + 2 * ∫ ω, |Y ω| ^ p ∂μ := by
  have iZ := integrable_abs_rpow hp0 hZ
  have iY := integrable_abs_rpow hp0 hY
  have iZY : Integrable (fun ω => |Z ω + Y ω| ^ p) μ := integrable_abs_rpow hp0 (hZ.add hY)
  rcases le_or_gt p 1 with hp1 | hp1
  · calc ∫ ω, |Z ω + Y ω| ^ p ∂μ ≤ ∫ ω, (|Z ω| ^ p + 2 * |Y ω| ^ p) ∂μ := by
          refine integral_mono iZY (iZ.add (iY.const_mul 2)) fun ω => ?_
          have h1 := abs_add_rpow_le_add hp0.le hp1 (Z ω) (Y ω)
          have h2 : 0 ≤ |Y ω| ^ p := Real.rpow_nonneg (abs_nonneg _) _
          show |Z ω + Y ω| ^ p ≤ |Z ω| ^ p + 2 * |Y ω| ^ p
          linarith
      _ = ∫ ω, |Z ω| ^ p ∂μ + 2 * ∫ ω, |Y ω| ^ p ∂μ := by
          rw [integral_add iZ (iY.const_mul 2), integral_const_mul]
  · have hYi : Integrable Y μ := hY.integrable (ENNReal.one_le_ofReal.2 hp1.le)
    have hfm : StronglyMeasurable[m] (fun ω => |Z ω| ^ (p - 2) * Z ω) :=
      (((continuous_abs.measurable.comp hZm.measurable).pow_const (p - 2)).mul
        hZm.measurable).stronglyMeasurable
    have hcross : Integrable (fun ω => |Z ω| ^ (p - 2) * Z ω * Y ω) μ := by
      refine Integrable.mono' (iZ.add iY)
        ((hfm.mono hm).aestronglyMeasurable.mul hY.aestronglyMeasurable) ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      show ‖|Z ω| ^ (p - 2) * Z ω * Y ω‖ ≤ |Z ω| ^ p + |Y ω| ^ p
      rw [Real.norm_eq_abs, abs_mul, abs_abs_rpow_sub_two_mul hp1]
      exact rpow_sub_one_mul_le hp1.le (abs_nonneg _) (abs_nonneg _)
    have hzero : ∫ ω, |Z ω| ^ (p - 2) * Z ω * Y ω ∂μ = 0 := by
      have h1 := condExp_mul_of_stronglyMeasurable_left (m := m) (μ := μ) hfm hcross hYi
      calc ∫ ω, |Z ω| ^ (p - 2) * Z ω * Y ω ∂μ
          = ∫ ω, (μ[(fun ω => |Z ω| ^ (p - 2) * Z ω) * Y | m]) ω ∂μ :=
            (integral_condExp hm).symm
        _ = ∫ ω, ((fun ω => |Z ω| ^ (p - 2) * Z ω) * μ[Y | m]) ω ∂μ := integral_congr_ae h1
        _ = 0 := integral_eq_zero_of_ae (by
            filter_upwards [hYm] with ω hω
            simp [hω])
    have hpt : ∀ ω, |Z ω + Y ω| ^ p
        ≤ |Z ω| ^ p + p * (|Z ω| ^ (p - 2) * Z ω * Y ω) + 2 * |Y ω| ^ p := fun ω => by
      have := abs_add_rpow_le hp1 hp2 (Z ω) (Y ω)
      linarith
    calc ∫ ω, |Z ω + Y ω| ^ p ∂μ
        ≤ ∫ ω, (|Z ω| ^ p + p * (|Z ω| ^ (p - 2) * Z ω * Y ω) + 2 * |Y ω| ^ p) ∂μ :=
          integral_mono iZY ((iZ.add (hcross.const_mul p)).add (iY.const_mul 2)) hpt
      _ = ∫ ω, |Z ω| ^ p ∂μ + p * ∫ ω, |Z ω| ^ (p - 2) * Z ω * Y ω ∂μ
            + 2 * ∫ ω, |Y ω| ^ p ∂μ := by
          have e1 : ∫ ω, (|Z ω| ^ p + p * (|Z ω| ^ (p - 2) * Z ω * Y ω) + 2 * |Y ω| ^ p) ∂μ
              = ∫ ω, (|Z ω| ^ p + p * (|Z ω| ^ (p - 2) * Z ω * Y ω)) ∂μ
                + ∫ ω, 2 * |Y ω| ^ p ∂μ :=
            integral_add (iZ.add (hcross.const_mul p)) (iY.const_mul 2)
          have e2 : ∫ ω, (|Z ω| ^ p + p * (|Z ω| ^ (p - 2) * Z ω * Y ω)) ∂μ
              = ∫ ω, |Z ω| ^ p ∂μ + ∫ ω, p * (|Z ω| ^ (p - 2) * Z ω * Y ω) ∂μ :=
            integral_add iZ (hcross.const_mul p)
          rw [e1, e2, integral_const_mul, integral_const_mul]
      _ = ∫ ω, |Z ω| ^ p ∂μ + 2 * ∫ ω, |Y ω| ^ p ∂μ := by rw [hzero]; ring

/-- **Iteration of Davidson (2021), Theorem 11.21; (11.85), p. 233.** Let `Sₙ = ∑_{t<n} X t`.
If, for each `n`, `S_{n+1}` is measurable for a sub-σ-algebra `G n` and `E(X (n+1) | G n) = 0`,
then `E|Sₙ|ᵖ ≤ 2 ∑_{t<n} E|X t|ᵖ` for `0 < p ≤ 2`. -/
theorem integral_abs_sum_rpow_le_of_condExp_eq_zero [IsFiniteMeasure μ] (hp0 : 0 < p)
    (hp2 : p ≤ 2) {X : ℕ → Ω → ℝ} {G : ℕ → MeasurableSpace Ω} (hG : ∀ n, G n ≤ m0)
    (hSG : ∀ n, StronglyMeasurable[G n] (fun ω => ∑ t ∈ range (n + 1), X t ω))
    (hmd : ∀ n, μ[X (n + 1) | G n] =ᵐ[μ] 0) (hX : ∀ t, MemLp (X t) (ENNReal.ofReal p) μ)
    (n : ℕ) :
    ∫ ω, |∑ t ∈ range n, X t ω| ^ p ∂μ ≤ 2 * ∑ t ∈ range n, ∫ ω, |X t ω| ^ p ∂μ := by
  induction n with
  | zero => simp [Real.zero_rpow hp0.ne']
  | succ n ih =>
    rcases n with _ | k
    · simp only [zero_add, range_one, sum_singleton]
      have := integral_nonneg (μ := μ) (f := fun ω => |X 0 ω| ^ p)
        fun ω => Real.rpow_nonneg (abs_nonneg _) p
      linarith
    · simp only [Finset.sum_range_succ _ (k + 1)]
      have hstep := integral_abs_add_rpow_le (hG k) hp0 hp2 (hSG k)
        (memLp_finsetSum _ fun t _ => hX t) (hX (k + 1)) (hmd k)
      rw [mul_add]
      linarith

/-- **Davidson (2021), Theorem 16.23 (p. 333), (16.58).** If `{X t, ℱ t}` is a martingale
difference sequence (`X` adapted, `E(X (t+1) | ℱ t) = 0`) in `Lᵖ`, `0 < p ≤ 2`, then
`E|∑_{t<n} X t|ᵖ ≤ 2 ∑_{t<n} E|X t|ᵖ`. Indices start at `0` (book: `1`); no condition is put
on `X 0`. -/
theorem integral_abs_sum_rpow_le [IsFiniteMeasure μ] (hp0 : 0 < p) (hp2 : p ≤ 2)
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ} (hadp : StronglyAdapted ℱ X)
    (hmd : ∀ t, μ[X (t + 1) | ℱ t] =ᵐ[μ] 0) (hX : ∀ t, MemLp (X t) (ENNReal.ofReal p) μ)
    (n : ℕ) :
    ∫ ω, |∑ t ∈ range n, X t ω| ^ p ∂μ ≤ 2 * ∑ t ∈ range n, ∫ ω, |X t ω| ^ p ∂μ :=
  integral_abs_sum_rpow_le_of_condExp_eq_zero hp0 hp2 (fun k => ℱ.le k)
    (fun _ => Finset.stronglyMeasurable_fun_sum _ fun t ht =>
      (hadp t).mono (ℱ.mono (Nat.lt_succ_iff.1 (mem_range.1 ht)))) hmd hX n

/-- **von Bahr and Esseen (1965), Theorem 2 (p. 301).** If `E(X_{m+1} | S_m) = 0` for each
`m ≥ 1`, where `S_m = X₁ + ⋯ + X_m`, and each `X t ∈ Lᵖ`, then `E|Sₙ|ᵖ ≤ 2 ∑ E|X t|ᵖ`; here for
`0 < p ≤ 2` (the paper: `1 ≤ p ≤ 2`). Indices start at `0`: `S_{n+1} = ∑_{t ≤ n} X t`. The
measurability of each `X t` is an added technical hypothesis (it makes `σ(Sₙ)` a sub-σ-algebra
of the ambient one). -/
theorem integral_abs_sum_rpow_le_of_condExp_sum_eq_zero [IsFiniteMeasure μ] (hp0 : 0 < p)
    (hp2 : p ≤ 2) {X : ℕ → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    (hmd : ∀ n, μ[X (n + 1) | MeasurableSpace.comap (fun ω => ∑ t ∈ range (n + 1), X t ω)
      inferInstance] =ᵐ[μ] 0)
    (hX : ∀ t, MemLp (X t) (ENNReal.ofReal p) μ) (n : ℕ) :
    ∫ ω, |∑ t ∈ range n, X t ω| ^ p ∂μ ≤ 2 * ∑ t ∈ range n, ∫ ω, |X t ω| ^ p ∂μ :=
  integral_abs_sum_rpow_le_of_condExp_eq_zero hp0 hp2
    (G := fun k => MeasurableSpace.comap (fun ω => ∑ t ∈ range (k + 1), X t ω) inferInstance)
    (fun _ => measurable_iff_comap_le.1 (Finset.measurable_fun_sum _ fun t _ => hXm t))
    (fun _ => (comap_measurable _).stronglyMeasurable) hmd hX n

/-- **Martingale form of Davidson (2021), Theorem 16.23 (p. 333).** For a martingale `S` in `Lᵖ`,
`0 < p ≤ 2`: `E|Sₙ|ᵖ ≤ E|S₀|ᵖ + 2 ∑_{t<n} E|S_{t+1} - S_t|ᵖ`. With `S₀ = 0` this is (16.58). -/
theorem integral_abs_rpow_le_of_martingale [IsFiniteMeasure μ] (hp0 : 0 < p) (hp2 : p ≤ 2)
    {ℱ : Filtration ℕ m0} {S : ℕ → Ω → ℝ} (hS : Martingale S ℱ μ)
    (hSp : ∀ n, MemLp (S n) (ENNReal.ofReal p) μ) (n : ℕ) :
    ∫ ω, |S n ω| ^ p ∂μ
      ≤ ∫ ω, |S 0 ω| ^ p ∂μ + 2 * ∑ t ∈ range n, ∫ ω, |S (t + 1) ω - S t ω| ^ p ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hY : μ[S (n + 1) - S n | ℱ n] =ᵐ[μ] 0 := by
      have h1 := condExp_sub (hS.integrable (n + 1)) (hS.integrable n) (ℱ n)
      have h2 := hS.condExp_ae_eq (Nat.le_succ n)
      have h3 : μ[S n | ℱ n] = S n :=
        condExp_of_stronglyMeasurable (ℱ.le n) (hS.stronglyAdapted n) (hS.integrable n)
      filter_upwards [h1, h2] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, h3]
      simp
    have hstep := integral_abs_add_rpow_le (ℱ.le n) hp0 hp2 (hS.stronglyAdapted n) (hSp n)
      ((hSp (n + 1)).sub (hSp n)) hY
    simp only [Pi.sub_apply, add_sub_cancel] at hstep
    rw [sum_range_succ, mul_add]
    linarith

end Integral

end MartingaleLimit
