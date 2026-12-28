/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.Lindeberg
import FunctionalLimit.PartialSums

/-!
# Functional central limit theorem for arrays with martingale approximations

Let `X n t`, `0 ≤ t < K n`, be an array of random vectors, and let `D q n t`, for `q = 0, 1, 2, …`, be
arrays of martingale differences whose partial sums approximate those of `X n`, first as `n` and then as
`q` tends to infinity. The approximation is uniform over the partial sums in probability, and it holds in
`L²` over windows of consecutive times. If the Bartlett estimators of the long-run variance with a fixed
number of lags converge, first in `n` and then in the number of lags, then the partial sum process of
`X n` satisfies the functional central limit theorem. The hypothesis on the variance is the one of
`FunctionalLimit.StableFCLT`.

For a fixed `q` the martingale differences need not have a limit. The proof uses all `q` at once: it takes
the limit along a filter on the pairs `(q, n)` that lies between `atTop ×ˢ l` and the iterated limit.

## Main definitions

* `IsMartingaleApproxArray`: the approximation by martingale differences.

## Main results

* `weightedForm_bartlett_eq`: the Bartlett form is an average over windows.
* `IsMartingaleApproxArray.eventually_integral_quadraticVariation_sub_le`: the quadratic variation of `D q n`
  and the Bartlett form in `X n`.
* `IsMartingaleApproxArray.stableTendsto`: the functional central limit theorem, stable form. The central limit
  theorem for the sums at one time is in `FunctionalLimit.CentralLimit`.
* `IsMartingaleApproxArray.tendstoInDistribution`: the weak form.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

/-! ### The Bartlett form as an average over windows -/

section Bartlett

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem card_window_inter {M : ℕ} (hM : 0 < M) (t s : ℤ) :
    (((Finset.Ico t (t + M) ∩ Finset.Ico s (s + M)).card : ℕ) : ℝ) = M * bartlett M (s - t) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Finset.Ico_inter_Ico, Int.card_Ico, bartlett, mul_max_of_nonneg _ _ hM'.le, mul_zero, mul_sub,
    mul_one, mul_div_cancel₀ _ hM'.ne', ← Int.cast_natCast, Int.toNat_eq_max]
  push_cast
  congr 1
  rcases le_total t s with h | h
  · have h' : (t : ℝ) ≤ s := by exact_mod_cast h
    rw [min_eq_left (by linarith), max_eq_right h', abs_of_nonneg (by linarith)]; ring
  · have h' : (s : ℝ) ≤ t := by exact_mod_cast h
    rw [min_eq_right (by linarith), max_eq_left h', abs_of_nonpos (by linarith)]; ring

/-- **The Bartlett form is an average over the windows of `M` consecutive times.** -/
theorem weightedForm_bartlett_eq {M : ℕ} (hM : 0 < M) (k : ℕ) (B : E →L[ℝ] E →L[ℝ] G) (x y : ℤ → E) :
    weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B x y =
      (M : ℝ)⁻¹ • ∑ a ∈ Finset.Ico (0 : ℤ) (k + M),
        B (∑ t ∈ (Finset.Ico 0 (k : ℤ)).filter (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), x t)
          (∑ t ∈ (Finset.Ico 0 (k : ℤ)).filter (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), y t) := by
  classical
  set P := Finset.Ico 0 (k : ℤ)
  set J := Finset.Ico (0 : ℤ) (k + M)
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : ∀ a, B (∑ t ∈ P.filter (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), x t)
      (∑ t ∈ P.filter (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), y t) = ∑ t ∈ P, ∑ s ∈ P,
        (if a ∈ Finset.Ico t (t + M) ∩ Finset.Ico s (s + M) then (1 : ℝ) else 0) • B (x t) (y s) := by
    intro a
    rw [map_sum B, _root_.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases ht : a ∈ Finset.Ico t (t + (M : ℤ))
    · rw [ite_eq_left ht, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : a ∈ Finset.Ico s (s + (M : ℤ))
      · rw [ite_eq_left hs, ite_eq_left (Finset.mem_inter.2 ⟨ht, hs⟩), one_smul]
      · rw [ite_eq_right hs, ite_eq_right fun h => hs (Finset.mem_inter.1 h).2, zero_smul]
    · rw [ite_eq_right ht]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      rw [ite_eq_right fun h => ht (Finset.mem_inter.1 h).1, zero_smul]
  simp_rw [e]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← Finset.sum_smul, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one, smul_smul]
  have h1 : J ∩ (Finset.Ico t (t + M) ∩ Finset.Ico s (s + M)) =
      Finset.Ico t (t + M) ∩ Finset.Ico s (s + M) := by
    refine Finset.inter_eq_right.2 fun a ha => ?_
    have h2 := Finset.mem_Ico.1 (Finset.mem_inter.1 ha).1
    have h3 := Finset.mem_Ico.1 ht
    exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
  rw [h1, card_window_inter hM, inv_mul_cancel_left₀ hM']

theorem sum_filter_windowSum_eq {Ω : Type*} (x : ℤ → Ω → E) (k M : ℕ) (a : ℤ) : ∃ (t : ℤ) (v : ℕ),
    0 ≤ t ∧ (v = 0 ∨ t + v ≤ k) ∧ v ≤ M ∧ ∀ ω, ∑ t ∈ (Finset.Ico 0 (k : ℤ)).filter
      (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), x t ω = windowSum x t v ω := by
  refine ⟨max 0 (a - M + 1), (min (k : ℤ) (a + 1) - max 0 (a - M + 1)).toNat, le_max_left _ _,
    by omega, by omega, fun ω => ?_⟩
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

theorem integral_norm_bilin_le_l2Norm {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : E →L[ℝ] E →L[ℝ] G) {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, ‖B (f ω) (g ω)‖ ∂μ ≤ ‖B‖ * (l2Norm μ f * l2Norm μ g) := by
  have h1 := integral_sqrt_mul_sqrt_le hf.norm.integrable_sq hg.norm.integrable_sq
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h1
  rw [← l2Norm_sq hf, ← l2Norm_sq hg, Real.sqrt_sq (l2Norm_nonneg f), Real.sqrt_sq (l2Norm_nonneg g)]
    at h1
  have h2 : Integrable (fun ω => ‖f ω‖ * ‖g ω‖) μ := hf.norm.integrable_mul hg.norm
  calc _ ≤ ∫ ω, ‖B‖ * (‖f ω‖ * ‖g ω‖) ∂μ :=
        integral_mono (integrable_bilin B hf hg).norm (h2.const_mul _) fun ω =>
          (B.le_opNorm₂ _ _).trans_eq (mul_assoc _ _ _)
    _ ≤ _ := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h1 B.opNorm_nonneg

/-- First moment of a Bartlett form, in terms of the `L²` norms of the sums over windows. -/
theorem integral_norm_bartlett_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ}
    (hM : 0 < M) (k : ℕ) (B : E →L[ℝ] E →L[ℝ] G) {X Y : ℤ → Ω → E}
    (hX : ∀ t ∈ Finset.Ico 0 (k : ℤ), MemLp (X t) 2 μ)
    (hY : ∀ t ∈ Finset.Ico 0 (k : ℤ), MemLp (Y t) 2 μ) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h1 : ∀ (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ k → v ≤ M → l2Norm μ (windowSum X t v) ≤ α)
    (h2 : ∀ (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ k → v ≤ M → l2Norm μ (windowSum Y t v) ≤ β) :
    ∫ ω, ‖weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B (fun t => X t ω)
      (fun t => Y t ω)‖ ∂μ ≤ (M : ℝ)⁻¹ * ((k + M) * (‖B‖ * (α * β))) := by
  classical
  simp_rw [weightedForm_bartlett_eq hM k B]
  have hm : ∀ {Z : ℤ → Ω → E}, (∀ t ∈ Finset.Ico 0 (k : ℤ), MemLp (Z t) 2 μ) → ∀ a : ℤ,
      MemLp (fun ω => ∑ t ∈ (Finset.Ico 0 (k : ℤ)).filter (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), Z t ω) 2 μ :=
    fun hZ a => memLp_finsetSum _ fun t ht => hZ t (Finset.mem_filter.1 ht).1
  have hb : ∀ {Z : ℤ → Ω → E} {γ : ℝ}, 0 ≤ γ → (∀ (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ k → v ≤ M →
      l2Norm μ (windowSum Z t v) ≤ γ) → ∀ a : ℤ, l2Norm μ (fun ω => ∑ t ∈ (Finset.Ico 0 (k : ℤ)).filter
        (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), Z t ω) ≤ γ := fun {Z γ} hγ h a => by
    obtain ⟨t, v, h0, hk, hv, e⟩ := sum_filter_windowSum_eq Z k M a
    simp_rw [e]
    rcases hk with rfl | hk
    · have : (fun ω => windowSum Z t 0 ω) = fun _ => (0 : E) := by simp
      rw [this, l2Norm_zero]; exact hγ
    · exact h t v h0 hk hv
  simp_rw [norm_smul, norm_inv, Real.norm_natCast]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (integral_norm_sum_le _ fun a _ => integrable_bilin B (hm hX a) (hm hY a)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (‖B‖ * (α * β)) fun a _ =>
    (integral_norm_bilin_le_l2Norm B (hm hX a) (hm hY a)).trans ?_).trans (le_of_eq ?_)
  · have := hb hα h1 a
    have := hb hβ h2 a
    have := l2Norm_nonneg (μ := μ) (fun ω => ∑ t ∈ (Finset.Ico 0 (k : ℤ)).filter
      (fun t => a ∈ Finset.Ico t (t + (M : ℤ))), Y t ω)
    gcongr
  · rw [nsmul_eq_mul, Int.card_Ico, sub_zero, show ((k : ℤ) + M).toNat = k + M by omega]
    push_cast; ring

end Bartlett

/-! ### Arrays with martingale approximations -/

section Array

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {K : ι → ℕ} {c : ι → ℝ} {S τ : ℝ} {C ρ : ℕ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {X : ∀ n, ℤ → Ω n → E} {D : ℕ → ∀ n, ℤ → Ω n → E}

/-- **Approximation by martingale differences.** The row `X n t`, `0 ≤ t < K n`, has the scale `c n`,
where `K n * c n ^ 2 ≤ S` and `c n → 0`. For every `q`, the variables `D q n t` are martingale differences
with the Lindeberg property. The sums of `X n` over windows of length `v` have `L²` norms of order `√v`,
and those of `X n - D q n` have the smaller order `√(C q + ρ q * v)`, where `ρ q → 0`. The partial sums of
`X n` and `D q n` are uniformly close in probability, first in `n` and then in `q`. -/
structure IsMartingaleApproxArray (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℤ (mΩ n))
    (K : ι → ℕ) (c : ι → ℝ) (S τ : ℝ) (C ρ : ℕ → ℝ) (X : ∀ n, ℤ → Ω n → E)
    (D : ℕ → ∀ n, ℤ → Ω n → E) : Prop where
  c_nonneg : ∀ n, 0 ≤ c n
  tendsto_c : Tendsto c l (𝓝 0)
  mul_sq_le : ∀ n, K n * c n ^ 2 ≤ S
  τ_nonneg : 0 ≤ τ
  C_nonneg : ∀ q, 0 ≤ C q
  ρ_nonneg : ∀ q, 0 ≤ ρ q
  tendsto_ρ : Tendsto ρ atTop (𝓝 0)
  memLp : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), MemLp (X n t) 2 (μ n)
  isMartingaleDifference : ∀ q n, IsMartingaleDifference (μ n) (ℱ n) (Finset.Ico 0 (K n : ℤ)) 0 (D q n)
  lindeberg : ∀ q, ∀ ε > 0, ∀ η > 0, ∀ᶠ n in l,
    ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (D q n t) ≤ η
  windowSum_le : ∀ n (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ K n → l2Norm (μ n) (windowSum (X n) t v) ≤ c n * (τ * √v)
  windowSum_sub_le : ∀ q n (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ K n →
    l2Norm (μ n) (windowSum (fun t ω => X n t ω - D q n t ω) t v) ≤ c n * √(C q + ρ q * v)
  tendsto_sup : ∀ ε > 0, ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ q in atTop, ∀ᶠ n in l,
    μ n {ω | ∃ k ≤ K n, ε ≤ ‖windowSum (fun t ω => X n t ω - D q n t ω) 0 k ω‖} ≤ δ

namespace IsMartingaleApproxArray

theorem S_nonneg (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) (n : ι) : 0 ≤ S :=
  (by positivity : (0 : ℝ) ≤ K n * c n ^ 2).trans (hX.mul_sq_le n)

theorem memLp_windowSum (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) {n : ι} {t : ℤ} {v : ℕ}
    (h0 : 0 ≤ t) (hv : t + v ≤ K n) : MemLp (windowSum (X n) t v) 2 (μ n) :=
  memLp_finsetSum _ fun s hs => hX.memLp n s (by simp only [Finset.mem_Ico] at hs ⊢; omega)

theorem memLp_windowSum_sub (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) (q : ℕ) {n : ι} {t : ℤ} {v : ℕ}
    (h0 : 0 ≤ t) (hv : t + v ≤ K n) : MemLp (windowSum (fun t ω => X n t ω - D q n t ω) t v) 2 (μ n) :=
  memLp_finsetSum _ fun s hs => by
    have hs' : s ∈ Finset.Ico 0 (K n : ℤ) := by simp only [Finset.mem_Ico] at hs ⊢; omega
    exact (hX.memLp n s hs').sub ((hX.isMartingaleDifference q n).memLp s hs')

theorem l2Norm_windowSum_approx_le (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) (q : ℕ) {n : ι} {t : ℤ}
    {v : ℕ} (h0 : 0 ≤ t) (hv : t + v ≤ K n) :
    l2Norm (μ n) (windowSum (D q n) t v) ≤ c n * (τ * √v) + c n * √(C q + ρ q * v) := by
  have e : windowSum (D q n) t v = fun ω => windowSum (X n) t v ω +
      (-1 : ℝ) • windowSum (fun t ω => X n t ω - D q n t ω) t v ω := by
    ext ω; simp only [windowSum, Finset.sum_sub_distrib, neg_smul, one_smul]; abel
  rw [e]
  refine (l2Norm_add_le (hX.memLp_windowSum h0 hv)
    ((hX.memLp_windowSum_sub q h0 hv).const_smul (-1 : ℝ))).trans (add_le_add (hX.windowSum_le n t v h0 hv) ?_)
  refine (l2Norm_const_smul (hX.memLp_windowSum_sub q h0 hv) (-1 : ℝ)).trans_le ?_
  simpa using hX.windowSum_sub_le q n t v h0 hv

/-- The second moments of the approximating martingale differences. -/
theorem sum_integral_le (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) (q : ℕ) (n : ι) :
    ∑ t ∈ Finset.Ico 0 (K n : ℤ), ∫ ω, ‖D q n t ω‖ ^ 2 ∂μ n ≤
      2 * τ ^ 2 * S + 2 * (C q * c n ^ 2 + ρ q * S) := by
  have h1 := (hX.isMartingaleDifference q n).integral_norm_sum_sq fun _ => 1
  simp only [one_smul, one_pow, one_mul] at h1
  have hm : MemLp (windowSum (D q n) 0 (K n)) 2 (μ n) := memLp_finsetSum _ fun s hs =>
    (hX.isMartingaleDifference q n).memLp s (by simpa using hs)
  have h2 := integral_norm_sq_le_of_l2Norm_le hm (hX.l2Norm_windowSum_approx_le q le_rfl (by simp))
  simp only [windowSum, zero_add] at h2
  rw [← h1]
  refine h2.trans ?_
  have h3 : 0 ≤ C q + ρ q * K n := by have := hX.C_nonneg q; have := hX.ρ_nonneg q; positivity
  have h4 : (c n * (τ * √(K n))) ^ 2 = τ ^ 2 * (K n * c n ^ 2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h5 : (c n * √(C q + ρ q * K n)) ^ 2 = C q * c n ^ 2 + ρ q * (K n * c n ^ 2) := by
    rw [mul_pow, Real.sq_sqrt h3]; ring
  have h6 := mul_le_mul_of_nonneg_left (hX.mul_sq_le n) (sq_nonneg τ)
  have h7 := mul_le_mul_of_nonneg_left (hX.mul_sq_le n) (hX.ρ_nonneg q)
  nlinarith [sq_nonneg (c n * (τ * √(K n)) - c n * √(C q + ρ q * K n))]

/-- The distance between two approximating martingales. -/
theorem sum_integral_sub_le (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) (q r : ℕ) (n : ι) :
    ∑ t ∈ Finset.Ico 0 (K n : ℤ), ∫ ω, ‖D q n t ω - D r n t ω‖ ^ 2 ∂μ n ≤
      2 * (C q * c n ^ 2 + ρ q * S) + 2 * (C r * c n ^ 2 + ρ r * S) := by
  have hd : IsMartingaleDifference (μ n) (ℱ n) (Finset.Ico 0 (K n : ℤ)) 0 fun t ω => D q n t ω - D r n t ω :=
    { memLp := fun t ht => ((hX.isMartingaleDifference q n).memLp t ht).sub ((hX.isMartingaleDifference r n).memLp t ht)
      stronglyMeasurable := fun t ht =>
        ((hX.isMartingaleDifference q n).stronglyMeasurable t ht).sub ((hX.isMartingaleDifference r n).stronglyMeasurable t ht)
      condExp_eq_zero := fun t ht => by
        refine (condExp_sub (((hX.isMartingaleDifference q n).memLp t ht).integrable one_le_two)
          (((hX.isMartingaleDifference r n).memLp t ht).integrable one_le_two) _).trans ?_
        filter_upwards [(hX.isMartingaleDifference q n).condExp_eq_zero t ht, (hX.isMartingaleDifference r n).condExp_eq_zero t ht]
          with ω h1 h2
        rw [Pi.sub_apply, h1, h2]; simp }
  have h1 := hd.integral_norm_sum_sq fun _ => 1
  simp only [one_smul, one_pow, one_mul] at h1
  have b : ∀ q, l2Norm (μ n) (windowSum (fun t ω => X n t ω - D q n t ω) 0 (K n)) ^ 2 ≤
      C q * c n ^ 2 + ρ q * S := fun q => by
    have h3 : 0 ≤ C q + ρ q * K n := by have := hX.C_nonneg q; have := hX.ρ_nonneg q; positivity
    refine (pow_le_pow_left₀ (l2Norm_nonneg _) (hX.windowSum_sub_le q n 0 (K n) le_rfl (by simp)) 2).trans ?_
    rw [mul_pow, Real.sq_sqrt h3]
    nlinarith [mul_le_mul_of_nonneg_left (hX.mul_sq_le n) (hX.ρ_nonneg q)]
  have m : ∀ q, MemLp (windowSum (fun t ω => X n t ω - D q n t ω) 0 (K n)) 2 (μ n) := fun q =>
    hX.memLp_windowSum_sub q le_rfl (by simp)
  have h2 := integral_norm_add_sq_le (m r) (m q).neg
  have e : ∀ ω, windowSum (fun t ω => X n t ω - D r n t ω) 0 (K n) ω +
      (-windowSum (fun t ω => X n t ω - D q n t ω) 0 (K n)) ω =
      ∑ t ∈ Finset.Ico 0 (K n : ℤ), (D q n t ω - D r n t ω) := fun ω => by
    simp only [windowSum, Pi.neg_apply, zero_add, Finset.sum_sub_distrib]; abel
  simp only [e] at h2
  simp only [Pi.neg_apply, norm_neg, ← l2Norm_sq (m _)] at h2
  rw [← h1]
  linarith [b q, b r]

/-- **The Bartlett forms in `X n` and in `D q n`** are close in `L¹`, uniformly over the partial sums. -/
theorem eventually_integral_bartlett_sub_le (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D)
    (B : E →L[ℝ] E →L[ℝ] G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ᶠ M : ℕ in atTop, ∀ᶠ n in l, ∀ k ≤ K n,
      ∫ ω, ‖weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
          (fun t => X n t ω) - weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B
          (fun t => D q n t ω) (fun t => D q n t ω)‖ ∂μ n ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact .of_forall fun q => .of_forall fun M => .of_forall fun n => (hι.false n).elim
  have hS0 := hX.S_nonneg n₀
  have hτ := hX.τ_nonneg
  -- a bound that is continuous in the relative error `r`
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ∀ x, 0 ≤ x → x ≤ η →
      (S + 1) * (‖B‖ * (√x * (2 * τ + √x))) ≤ ε := by
    have hc : Continuous fun x : ℝ => (S + 1) * (‖B‖ * (√x * (2 * τ + √x))) := by fun_prop
    have h1 := (hc.tendsto 0).eventually (ge_mem_nhds (show _ < ε by simpa using hε))
    obtain ⟨η, hη0, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨η / 2, half_pos hη0, fun x hx0 hx => h2 ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg hx0]; linarith
  filter_upwards [hX.tendsto_ρ.eventually (ge_mem_nhds (half_pos hη0))] with q hq
  have h1 : Tendsto (fun M : ℕ => C q / M) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [h1.eventually (ge_mem_nhds (half_pos hη0)), eventually_gt_atTop 0] with M hM hMpos
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hMpos
  have h2 : Tendsto (fun n => (M : ℝ) * c n ^ 2) l (𝓝 0) := by simpa using (hX.tendsto_c.pow 2).const_mul _
  filter_upwards [h2.eventually (ge_mem_nhds one_pos)] with n hn k hk
  have hkK : (k : ℤ) ≤ K n := by exact_mod_cast hk
  have hsub : ∀ t ∈ Finset.Ico 0 (k : ℤ), t ∈ Finset.Ico 0 (K n : ℤ) := fun t ht => by
    simp only [Finset.mem_Ico] at ht ⊢; omega
  have mX : ∀ t ∈ Finset.Ico 0 (k : ℤ), MemLp (X n t) 2 (μ n) := fun t ht => hX.memLp n t (hsub t ht)
  have mD : ∀ t ∈ Finset.Ico 0 (k : ℤ), MemLp (D q n t) 2 (μ n) := fun t ht =>
    (hX.isMartingaleDifference q n).memLp t (hsub t ht)
  have mR : ∀ t ∈ Finset.Ico 0 (k : ℤ), MemLp (fun ω => X n t ω - D q n t ω) 2 (μ n) := fun t ht =>
    (mX t ht).sub (mD t ht)
  set x := C q / M + ρ q
  have hx0 : 0 ≤ x := add_nonneg (div_nonneg (hX.C_nonneg q) hM0.le) (hX.ρ_nonneg q)
  have hxη : x ≤ η := by linarith
  have hc0 := hX.c_nonneg n
  set α := c n * (√M * √x)
  set β := c n * (√M * τ)
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hαe : c n * √(C q + ρ q * M) = α := by
    simp only [α]
    rw [← Real.sqrt_mul hM0.le, mul_add, mul_div_cancel₀ _ hM0.ne', mul_comm (M : ℝ)]
  have wR : ∀ (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ k → v ≤ M →
      l2Norm (μ n) (windowSum (fun t ω => X n t ω - D q n t ω) t v) ≤ α := fun t v h0 hv hvM => by
    refine (hX.windowSum_sub_le q n t v h0 (by omega)).trans ?_
    rw [← hαe]
    have := hX.ρ_nonneg q
    gcongr
  have wX : ∀ (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ k → v ≤ M →
      l2Norm (μ n) (windowSum (X n) t v) ≤ β := fun t v h0 hv hvM => by
    refine (hX.windowSum_le n t v h0 (by omega)).trans ?_
    rw [mul_comm τ]
    simp only [β]
    gcongr
  have wD : ∀ (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ k → v ≤ M →
      l2Norm (μ n) (windowSum (D q n) t v) ≤ β + α := fun t v h0 hv hvM => by
    refine (hX.l2Norm_windowSum_approx_le q h0 (by omega)).trans (add_le_add ?_ ?_)
    · rw [mul_comm τ]; simp only [β]; gcongr
    · rw [← hαe]
      have := hX.ρ_nonneg q
      gcongr
  have e : ∀ ω, weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B
        (fun t => X n t ω) (fun t => X n t ω) - weightedForm (Finset.Ico 0 (k : ℤ))
        (fun t s => bartlett M (s - t)) B (fun t => D q n t ω) (fun t => D q n t ω) =
      weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B
        (fun t => X n t ω - D q n t ω) (fun t => X n t ω) +
      weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B
        (fun t => D q n t ω) (fun t => X n t ω - D q n t ω) := fun ω => by
    simp only [weightedForm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    simp only [map_sub, _root_.sub_apply, smul_sub]
    abel
  simp_rw [e]
  refine (integral_norm_add_le (integrable_weightedForm _ B mR mX)
    (integrable_weightedForm _ B mD mR)).trans ((add_le_add
    (integral_norm_bartlett_le hMpos k B mR mX hα0 hβ0 wR wX)
    (integral_norm_bartlett_le hMpos k B mD mR (add_nonneg hβ0 hα0) hα0 wD wR)).trans ?_)
  refine le_trans ?_ (hη x hx0 hxη)
  have hkS : (k + M) * c n ^ 2 ≤ S + 1 := by
    have h3 : (k : ℝ) ≤ K n := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right h3 (sq_nonneg (c n)), hX.mul_sq_le n]
  have hsq : √(M : ℝ) * √M = M := Real.mul_self_sqrt hM0.le
  have e2 : (M : ℝ)⁻¹ * ((k + M) * (‖B‖ * (α * β))) + (M : ℝ)⁻¹ * ((k + M) * (‖B‖ * ((β + α) * α))) =
      ((k + M) * c n ^ 2) * (‖B‖ * (√x * (2 * τ + √x))) := by
    have : α * β + (β + α) * α = c n ^ 2 * M * (√x * (2 * τ + √x)) := by
      rw [← hsq]; ring
    calc _ = (M : ℝ)⁻¹ * ((k + M) * (‖B‖ * (α * β + (β + α) * α))) := by ring
      _ = _ := by rw [this]; field_simp
  rw [e2]
  gcongr

/-- **The quadratic variation of `D q n` and the Bartlett form in `X n`** are close in `L¹`, uniformly
over the partial sums. -/
theorem eventually_integral_quadraticVariation_sub_le (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D)
    (B : E →L[ℝ] E →L[ℝ] G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in atTop, ∀ᶠ M : ℕ in atTop, ∀ᶠ n in l, ∀ k ≤ K n,
      ∫ ω, ‖∑ t ∈ Finset.Ico 0 (k : ℤ), B (D q n t ω) (D q n t ω) -
        weightedForm (Finset.Ico 0 (k : ℤ)) (fun t s => bartlett M (s - t)) B (fun t => X n t ω)
          (fun t => X n t ω)‖ ∂μ n ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact .of_forall fun q => .of_forall fun M => .of_forall fun n => (hι.false n).elim
  have hS0 := hX.S_nonneg n₀
  filter_upwards [hX.eventually_integral_bartlett_sub_le B (half_pos hε)] with q hq
  filter_upwards [hq, eventually_gt_atTop 0] with M hM hMpos
  set V := 2 * τ ^ 2 * S + 2 * (C q + ρ q * S)
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, 2 * M * (‖B‖ * (2 * η * √V + √(4 * η) * √V)) ≤ ε / 2 := by
    have hc : Continuous fun x : ℝ => 2 * M * (‖B‖ * (2 * x * √V + √(4 * x) * √V)) := by fun_prop
    have h1 := (hc.tendsto 0).eventually (ge_mem_nhds (show _ < ε / 2 by simpa using half_pos hε))
    obtain ⟨η, hη0, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨η / 2, half_pos hη0, h2 ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hη0)]; linarith
  have h2 : Tendsto (fun n => c n ^ 2) l (𝓝 0) := by simpa using hX.tendsto_c.pow 2
  filter_upwards [hM, hX.lindeberg q η hη0 η hη0, h2.eventually (ge_mem_nhds one_pos)]
    with n h1 h3 h4 k hk
  have hsub : Finset.Ico 0 (k : ℤ) ⊆ Finset.Ico 0 (K n : ℤ) :=
    Finset.Ico_subset_Ico le_rfl (by exact_mod_cast hk)
  have hD := (hX.isMartingaleDifference q n).subset hsub
  have mX : ∀ t ∈ Finset.Ico 0 (k : ℤ), MemLp (X n t) 2 (μ n) := fun t ht => hX.memLp n t (hsub ht)
  have hV : ∑ t ∈ Finset.Ico 0 (k : ℤ), ∫ ω, ‖D q n t ω‖ ^ 2 ∂μ n ≤ V := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
      integral_nonneg fun _ => sq_nonneg _).trans ((hX.sum_integral_le q n).trans ?_)
    have := mul_le_mul_of_nonneg_left h4 (hX.C_nonneg q)
    simp only [V]; linarith
  have hη' : ∑ t ∈ Finset.Ico 0 (k : ℤ), tailSecondMoment (μ n) η (D q n t) ≤ η :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => tailSecondMoment_nonneg _ _ _).trans h3
  have b1 := (integral_norm_sum_sub_bartlett_le hD hV hη0.le hη' B hMpos).trans hη
  have b2 := h1 k hk
  have i1 : Integrable (fun ω => ∑ t ∈ Finset.Ico 0 (k : ℤ), B (D q n t ω) (D q n t ω)) (μ n) :=
    integrable_finsetSum _ fun t ht => integrable_bilin B (hD.memLp t ht) (hD.memLp t ht)
  have i2 := integrable_weightedForm (fun t s => bartlett M (s - t)) B hD.memLp hD.memLp
  have i3 := integrable_weightedForm (fun t s => bartlett M (s - t)) B mX mX
  have b3 := integral_norm_add_le (i1.sub i2) (i3.sub i2).neg
  simp only [Pi.sub_apply, Pi.neg_apply, norm_neg] at b3
  refine le_trans (le_of_eq ?_) (b3.trans (by linarith))
  refine integral_congr_ae (.of_forall fun ω => ?_)
  beta_reduce
  congr 1
  abel

end IsMartingaleApproxArray

end Array

/-! ### The functional central limit theorem -/

section Filter

/-- Countably many statements about pairs `(q, n)` that hold for all large `q` and then for eventually
all `n` hold together along a countably generated filter that projects to the filter of `n`. -/
theorem exists_filter_of_eventually {ι κ : Type*} [Countable κ] {l : Filter ι} [l.IsCountablyGenerated]
    {P : κ → ℕ × ι → Prop} (hP : ∀ j, ∀ᶠ q in atTop, ∀ᶠ n in l, P j (q, n)) :
    ∃ L : Filter (ℕ × ι), L.IsCountablyGenerated ∧ map Prod.snd L = l ∧ ∀ j, ∀ᶠ p in L, P j p := by
  have hle : (atTop : Filter ℕ).curry l ≤ comap Prod.snd l ⊓ ⨅ j, 𝓟 {p | P j p} := by
    refine le_inf (map_le_iff_le_comap.1 fun s hs => ?_) (le_iInf fun j => le_principal_iff.2 ?_)
    · rw [mem_map]
      exact eventually_curry_iff.2 (.of_forall fun q => hs)
    · exact eventually_curry_iff.2 (hP j)
  refine ⟨comap Prod.snd l ⊓ ⨅ j, 𝓟 {p | P j p}, inferInstance, le_antisymm ?_ ?_, fun j => ?_⟩
  · exact (map_mono inf_le_left).trans map_comap_le
  · refine le_trans (fun s hs => ?_) (map_mono hle)
    rw [mem_map] at hs
    obtain ⟨q, hq⟩ := (eventually_curry_iff.1 hs).exists
    exact hq
  · exact (inf_le_right.trans (iInf_le _ j) : _ ≤ 𝓟 {p | P j p}) (mem_principal_self _)

end Filter

section QuadraticVariation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- The quadratic forms of two families of random vectors, in terms of their distance in `L²`. -/
theorem integral_norm_sum_bilin_sub_le (B : E →L[ℝ] E →L[ℝ] G) (J : Finset ℤ) {x y : ℤ → Ω → E}
    (hx : ∀ t ∈ J, MemLp (x t) 2 μ) (hy : ∀ t ∈ J, MemLp (y t) 2 μ) {θ V : ℝ}
    (hθ : ∑ t ∈ J, ∫ ω, ‖x t ω - y t ω‖ ^ 2 ∂μ ≤ θ) (hVx : ∑ t ∈ J, ∫ ω, ‖x t ω‖ ^ 2 ∂μ ≤ V)
    (hVy : ∑ t ∈ J, ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤ V) :
    ∫ ω, ‖∑ t ∈ J, B (x t ω) (x t ω) - ∑ t ∈ J, B (y t ω) (y t ω)‖ ∂μ ≤ ‖B‖ * (√θ * (2 * √V)) := by
  have hd : ∀ t ∈ J, MemLp (fun ω => x t ω - y t ω) 2 μ := fun t ht => (hx t ht).sub (hy t ht)
  have e : ∀ ω, ∑ t ∈ J, B (x t ω) (x t ω) - ∑ t ∈ J, B (y t ω) (y t ω) =
      ∑ t ∈ J, (B (x t ω - y t ω) (x t ω) + B (y t ω) (x t ω - y t ω)) := fun ω => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [map_sub, _root_.sub_apply]; abel
  simp_rw [e]
  have i1 : ∀ t ∈ J, Integrable (fun ω => B (x t ω - y t ω) (x t ω)) μ := fun t ht =>
    integrable_bilin B (hd t ht) (hx t ht)
  have i2 : ∀ t ∈ J, Integrable (fun ω => B (y t ω) (x t ω - y t ω)) μ := fun t ht =>
    integrable_bilin B (hy t ht) (hd t ht)
  refine (integral_norm_sum_le J fun t ht => (i1 t ht).add (i2 t ht)).trans ?_
  have h1 : ∀ t ∈ J, ∫ ω, ‖B (x t ω - y t ω) (x t ω) + B (y t ω) (x t ω - y t ω)‖ ∂μ ≤
      ‖B‖ * (l2Norm μ (fun ω => x t ω - y t ω) * l2Norm μ (x t) +
        l2Norm μ (fun ω => x t ω - y t ω) * l2Norm μ (y t)) := fun t ht => by
    refine (integral_norm_add_le (i1 t ht) (i2 t ht)).trans ?_
    linarith [integral_norm_bilin_le_l2Norm B (hd t ht) (hx t ht),
      integral_norm_bilin_le_l2Norm B (hy t ht) (hd t ht)]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ B.opNorm_nonneg
  have cs : ∀ z : ℤ → Ω → E, (∀ t ∈ J, MemLp (z t) 2 μ) → ∑ t ∈ J, ∫ ω, ‖z t ω‖ ^ 2 ∂μ ≤ V →
      ∑ t ∈ J, l2Norm μ (fun ω => x t ω - y t ω) * l2Norm μ (z t) ≤ √θ * √V := fun z hz hV => by
    refine (Real.sum_mul_le_sqrt_mul_sqrt J _ _).trans ?_
    rw [Finset.sum_congr rfl fun t ht => l2Norm_sq (hd t ht), Finset.sum_congr rfl fun t ht =>
      l2Norm_sq (hz t ht)]
    gcongr
  linarith [cs x hx hVx, cs y hy hVy]

end QuadraticVariation

section Limit

variable {ι : Type*} {l : Filter ι} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : ι → Filtration ℤ mΩ}
  {K : ι → ℕ} {c : ι → ℝ} {S τ : ℝ} {C ρ : ℕ → ℝ}

/-- The quadratic variation of the approximating martingales. -/
theorem tendstoInMeasure_quadraticVariation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : ι → ℤ → Ω → E} {D : ℕ → ι → ℤ → Ω → E}
    (hX : IsMartingaleApproxArray l (fun _ => μ) ℱ K c S τ C ρ X D) {L : Filter (ℕ × ι)}
    (hL : map Prod.snd L = l) (hS : 0 ≤ S)
    (hθ : ∀ (j r : ℕ), ∀ᶠ p in L, ∑ t ∈ Finset.Ico 0 (K p.2 : ℤ), ∫ ω, ‖D p.1 p.2 t ω - D r p.2 t ω‖ ^ 2 ∂μ ≤
      2 * (ρ r * S) + 1 / ((j : ℝ) + 1))
    (hV : ∀ᶠ p in L, ∑ t ∈ Finset.Ico 0 (K p.2 : ℤ), ∫ ω, ‖D p.1 p.2 t ω‖ ^ 2 ∂μ ≤
      2 * τ ^ 2 * S + 2 * (1 + S)) {k : ι → ℕ} (hk : ∀ n, k n ≤ K n) (B : E →L[ℝ] E →L[ℝ] ℝ) {Q : Ω → ℝ}
    (hQ : HasLongRunLimit l (fun _ => μ) (fun n => Finset.Ico 0 (k n : ℤ)) X B fun _ => Q) :
    TendstoInMeasure μ (fun p ω => ∑ t ∈ Finset.Ico 0 (k p.2 : ℤ), B (D p.1 p.2 t ω) (D p.1 p.2 t ω))
      L Q := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hsnd : Tendsto Prod.snd L l := hL.le
  obtain ⟨δ', hδ', hδδ⟩ : ∃ δ' : ℝ≥0∞, 0 < δ' ∧ δ' + δ' + δ' ≤ δ :=
    ⟨δ / 3, ENNReal.div_pos hδ.ne' (by simp), (ENNReal.add_thirds δ).le⟩
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ' := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ'
    exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  have hε3 : 0 < ε / 3 := by positivity
  set V := 2 * τ ^ 2 * S + 2 * (1 + S)
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ‖B‖ * (√η * (2 * √V)) ≤ r * (ε / 3) := by
    have hc : Continuous fun x : ℝ => ‖B‖ * (√x * (2 * √V)) := by fun_prop
    have h1 := (hc.tendsto 0).eventually (ge_mem_nhds (show _ < r * (ε / 3) by simpa using by positivity))
    obtain ⟨η, hη0, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨η / 2, half_pos hη0, h2 ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hη0)]; linarith
  -- a fixed approximation, and a fixed number of lags
  have hρS : Tendsto (fun q => 2 * (ρ q * S)) atTop (𝓝 0) := by
    simpa using (hX.tendsto_ρ.mul_const S).const_mul 2
  obtain ⟨s, h1, h2, h3⟩ := ((hX.eventually_integral_quadraticVariation_sub_le B
    (show 0 < r * (ε / 3) by positivity)).and ((hρS.eventually (ge_mem_nhds (half_pos hη0))).and
      (hX.tendsto_ρ.eventually (ge_mem_nhds one_pos)))).exists
  obtain ⟨M, h4, h5⟩ := (h1.and (hQ (ε / 3) hε3 δ' hδ')).exists
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hη0)
  have hc2 : Tendsto (fun n => C s * c n ^ 2) l (𝓝 0) := by
    simpa using (hX.tendsto_c.pow 2).const_mul (C s)
  filter_upwards [hsnd.eventually h4, hsnd.eventually h5, hθ j s, hV,
    hsnd.eventually (hc2.eventually (ge_mem_nhds one_pos))] with p g1 g2 g3 g4 g5
  have hsub : Finset.Ico 0 (k p.2 : ℤ) ⊆ Finset.Ico 0 (K p.2 : ℤ) :=
    Finset.Ico_subset_Ico le_rfl (by exact_mod_cast hk p.2)
  have hVs : ∑ t ∈ Finset.Ico 0 (K p.2 : ℤ), ∫ ω, ‖D s p.2 t ω‖ ^ 2 ∂μ ≤ V := by
    refine (hX.sum_integral_le s p.2).trans ?_
    have := mul_le_mul_of_nonneg_right h3 hS
    simp only [V]; linarith
  have mono : ∀ f : ℤ → Ω → ℝ, (∀ t ω, 0 ≤ f t ω) → ∑ t ∈ Finset.Ico 0 (k p.2 : ℤ), ∫ ω, f t ω ∂μ ≤
      ∑ t ∈ Finset.Ico 0 (K p.2 : ℤ), ∫ ω, f t ω ∂μ := fun f hf =>
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => integral_nonneg (hf t)
  have mD : ∀ q, ∀ t ∈ Finset.Ico 0 (k p.2 : ℤ), MemLp (D q p.2 t) 2 μ := fun q t ht =>
    (hX.isMartingaleDifference q p.2).memLp t (hsub ht)
  have iD : ∀ q, Integrable (fun ω => ∑ t ∈ Finset.Ico 0 (k p.2 : ℤ), B (D q p.2 t ω) (D q p.2 t ω)) μ :=
    fun q => integrable_finsetSum _ fun t ht => integrable_bilin B (mD q t ht) (mD q t ht)
  have b1 := (integral_norm_sum_bilin_sub_le B _ (mD p.1) (mD s) (θ := η)
    ((mono (fun t ω => ‖D p.1 p.2 t ω - D s p.2 t ω‖ ^ 2) fun _ _ => sq_nonneg _).trans
      (g3.trans (by linarith)))
    ((mono (fun t ω => ‖D p.1 p.2 t ω‖ ^ 2) fun _ _ => sq_nonneg _).trans g4)
    ((mono (fun t ω => ‖D s p.2 t ω‖ ^ 2) fun _ _ => sq_nonneg _).trans hVs)).trans hη
  have b2 := g1 (k p.2) (hk p.2)
  have iX := integrable_weightedForm (μ := μ) (fun t s => bartlett M (s - t)) B
    (fun t ht => hX.memLp p.2 t (hsub ht)) fun t ht => hX.memLp p.2 t (hsub ht)
  have m1 := (meas_ge_le_ofReal_integral_div ((iD p.1).sub (iD s)) hε3).trans
    ((ENNReal.ofReal_le_ofReal ((div_le_iff₀ hε3).2 b1)).trans hr)
  have m2 := (meas_ge_le_ofReal_integral_div ((iD s).sub iX) hε3).trans
    ((ENNReal.ofReal_le_ofReal ((div_le_iff₀ hε3).2 b2)).trans hr)
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add m1 m2)) g2).trans hδδ))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Pi.sub_apply] at hcon hω
  have t1 := norm_sub_le_norm_sub_add_norm_sub
    (∑ t ∈ Finset.Ico 0 (k p.2 : ℤ), B (D p.1 p.2 t ω) (D p.1 p.2 t ω))
    (∑ t ∈ Finset.Ico 0 (k p.2 : ℤ), B (D s p.2 t ω) (D s p.2 t ω)) (Q ω)
  have t2 := norm_sub_le_norm_sub_add_norm_sub
    (∑ t ∈ Finset.Ico 0 (k p.2 : ℤ), B (D s p.2 t ω) (D s p.2 t ω))
    (weightedForm (Finset.Ico 0 (k p.2 : ℤ)) (fun t s => bartlett M (s - t)) B (fun t => X p.2 t ω)
      fun t => X p.2 t ω) (Q ω)
  linarith [hcon.1.1, hcon.1.2, hcon.2]

theorem sum_range_ite_eq {F : Type*} [AddCommMonoid F] (T K : ℕ) (f : ℤ → F) :
    ∑ r ∈ Finset.range T, (if r < K then f r else 0) =
      ∑ s ∈ Finset.Ico 0 ((min T K : ℕ) : ℤ), f s := by
  rw [← Finset.sum_filter, ← Finset.sum_image (f := f) (g := fun j : ℕ => (j : ℤ))
    fun _ _ _ _ h => by simpa using h]
  congr 1
  ext s
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨s.toNat, by omega, by omega⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ι → ℤ → Ω → E} {D : ℕ → ι → ℤ → Ω → E}

/-- The indices `q` of the approximation can go to infinity with `n`: along a filter `L` on the pairs
`(q, n)` that projects to `l`, all the errors tend to zero. -/
theorem IsMartingaleApproxArray.exists_filter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : ι → ℤ → Ω → E} {D : ℕ → ι → ℤ → Ω → E} [l.IsCountablyGenerated] [Nonempty ι]
    (hX : IsMartingaleApproxArray l (fun _ => μ) ℱ K c S τ C ρ X D) :
    ∃ L : Filter (ℕ × ι), L.IsCountablyGenerated ∧ map Prod.snd L = l ∧ ∀ i : ℕ × ℕ, ∀ᶠ p in L,
    (∑ t ∈ Finset.Ico 0 (K p.2 : ℤ), ∫ ω, ‖D p.1 p.2 t ω - D i.2 p.2 t ω‖ ^ 2 ∂μ ≤
      2 * (ρ i.2 * S) + 1 / ((i.1 : ℝ) + 1)) ∧
    (∑ t ∈ Finset.Ico 0 (K p.2 : ℤ), ∫ ω, ‖D p.1 p.2 t ω‖ ^ 2 ∂μ ≤ 2 * τ ^ 2 * S + 2 * (1 + S)) ∧
    (∑ t ∈ Finset.Ico 0 (K p.2 : ℤ), tailSecondMoment μ (1 / ((i.1 : ℝ) + 1)) (D p.1 p.2 t) ≤
      1 / ((i.1 : ℝ) + 1)) ∧
    μ {ω | ∃ k ≤ K p.2, 1 / ((i.1 : ℝ) + 1) ≤ ‖windowSum (fun t ω => X p.2 t ω - D p.1 p.2 t ω) 0 k ω‖} ≤
      ENNReal.ofReal (1 / ((i.1 : ℝ) + 1)) := by
  have n₀ := Classical.arbitrary ι
  have hS := hX.S_nonneg n₀
  have hc2 : ∀ a : ℝ, Tendsto (fun n => a * c n ^ 2) l (𝓝 0) := fun a => by
    simpa using (hX.tendsto_c.pow 2).const_mul a
  have hρS : Tendsto (fun q => 2 * (ρ q * S)) atTop (𝓝 0) := by
    simpa using (hX.tendsto_ρ.mul_const S).const_mul 2
  refine exists_filter_of_eventually fun i => ?_
  have hj : (0 : ℝ) < 1 / ((i.1 : ℝ) + 1) := by positivity
  filter_upwards [hρS.eventually (ge_mem_nhds (half_pos hj)),
    hX.tendsto_ρ.eventually (ge_mem_nhds one_pos),
    hX.tendsto_sup _ hj _ (ENNReal.ofReal_pos.2 hj)] with q h1 h2 h3
  filter_upwards [(hc2 (2 * C q + 2 * C i.2)).eventually (ge_mem_nhds (half_pos hj)),
    (hc2 (C q)).eventually (ge_mem_nhds one_pos), hX.lindeberg q _ hj _ hj, h3] with n h4 h5 h6 h7
  refine ⟨(hX.sum_integral_sub_le q i.2 n).trans ?_, (hX.sum_integral_le q n).trans ?_, h6, h7⟩
  · linarith
  · have := mul_le_mul_of_nonneg_right h2 hS
    linarith

/-- The errors of the partial sums tend to zero in probability along the filter of `exists_filter`. -/
theorem eventually_measure_windowSum_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {X : ι → ℤ → Ω → E} {D : ℕ → ι → ℤ → Ω → E} {L : Filter (ℕ × ι)}
    (hP : ∀ i : ℕ, ∀ᶠ p in L, μ {ω | ∃ k ≤ K p.2, 1 / ((i : ℝ) + 1) ≤
      ‖windowSum (fun t ω => X p.2 t ω - D p.1 p.2 t ω) 0 k ω‖} ≤ ENNReal.ofReal (1 / ((i : ℝ) + 1)))
    {ε : ℝ} (hε : 0 < ε) {δ : ℝ≥0∞} (hδ : 0 < δ) : ∀ᶠ p in L,
      μ {ω | ∃ k ≤ K p.2, ε ≤ ‖windowSum (fun t ω => X p.2 t ω - D p.1 p.2 t ω) 0 k ω‖} ≤ δ := by
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min ε r by positivity)
  filter_upwards [hP j] with p hp
  refine le_trans (measure_mono fun ω hω => ?_) (hp.trans ((ENNReal.ofReal_le_ofReal (hj.trans_le (min_le_right _ _)).le).trans hr))
  obtain ⟨k, hk, h⟩ := hω
  exact ⟨k, hk, (hj.trans_le (min_le_left _ _)).le.trans h⟩

/-- The first `K` variables of a row, extended by zero, with times in the natural numbers. -/
noncomputable def zeroPaddedRow {E : Type*} [NormedAddCommGroup E] (K : ℕ) (D : ℤ → Ω → E) (r : ℕ) : Ω → E :=
  if r < K then D r else fun _ => 0

section TruncRow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℤ mΩ} {K : ℕ} {D : ℤ → Ω → E}

theorem _root_.LongRunVariance.IsMartingaleDifference.stronglyMeasurable_zeroPaddedRow
    (hD : IsMartingaleDifference μ ℱ (Finset.Ico 0 (K : ℤ)) 0 D) (r : ℕ) :
    StronglyMeasurable[precedingFiltration ℱ (r + 1)] (zeroPaddedRow K D r) := by
  rw [precedingFiltration_apply, show ((r + 1 : ℕ) : ℤ) - 1 = r by push_cast; ring]
  by_cases h : r < K
  · simp only [zeroPaddedRow, h, ite_true]
    have := hD.stronglyMeasurable r (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast h⟩)
    rwa [add_zero] at this
  · simp only [zeroPaddedRow, h, ite_false]; exact stronglyMeasurable_const

theorem _root_.LongRunVariance.IsMartingaleDifference.memLp_zeroPaddedRow (hD : IsMartingaleDifference μ ℱ (Finset.Ico 0 (K : ℤ)) 0 D) (r : ℕ) :
    MemLp (zeroPaddedRow K D r) 2 μ := by
  by_cases h : r < K
  · simp only [zeroPaddedRow, h, ite_true]
    exact hD.memLp r (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast h⟩)
  · simp only [zeroPaddedRow, h, ite_false]; exact MemLp.zero'

theorem _root_.LongRunVariance.IsMartingaleDifference.condExp_zeroPaddedRow (hD : IsMartingaleDifference μ ℱ (Finset.Ico 0 (K : ℤ)) 0 D)
    (r : ℕ) : μ[zeroPaddedRow K D r | precedingFiltration ℱ r] =ᵐ[μ] 0 := by
  rw [precedingFiltration_apply]
  by_cases h : r < K
  · simp only [zeroPaddedRow, h, ite_true]
    have := hD.condExp_eq_zero r (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast h⟩)
    rwa [add_zero] at this
  · simp only [zeroPaddedRow, h, ite_false]
    exact .of_eq condExp_zero

end TruncRow

/-- The Lindeberg condition for the approximating martingales. -/
theorem IsMartingaleApproxArray.condLindebergL1_zeroPaddedRow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : ι → ℤ → Ω → E} {D : ℕ → ι → ℤ → Ω → E}
    (hX : IsMartingaleApproxArray l (fun _ => μ) ℱ K c S τ C ρ X D) {L : Filter (ℕ × ι)}
    (hP : ∀ i : ℕ, ∀ᶠ p in L, ∑ t ∈ Finset.Ico 0 (K p.2 : ℤ),
      tailSecondMoment μ (1 / ((i : ℝ) + 1)) (D p.1 p.2 t) ≤ 1 / ((i : ℝ) + 1)) (k : ℕ × ι → ℕ) :
    CondLindebergL1 (fun p : ℕ × ι => zeroPaddedRow (K p.2) (D p.1 p.2)) (fun p => precedingFiltration (ℱ p.2)) k μ L := by
  intro ε hε
  rw [← tendstoInProb_iff_tendstoInMeasure]
  have hi : ∀ (p : ℕ × ι) r, Integrable ({ω | ε < ‖zeroPaddedRow (K p.2) (D p.1 p.2) r ω‖}.indicator fun ω => ‖zeroPaddedRow (K p.2) (D p.1 p.2) r ω‖) μ :=
    fun p r => integrable_indicator_norm (((hX.isMartingaleDifference p.1 p.2).memLp_zeroPaddedRow r).integrable one_le_two) ε
  refine TendstoInProb.of_tendsto_integral_norm (fun p => integrable_finsetSum _ fun r _ =>
    integrable_condExp) ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min ε (ε * η / 2) by positivity)
  filter_upwards [hP j] with p hp
  have hp3 := hp
  have h1 : ∀ r, ∫ ω, ‖(μ[{ω | ε < ‖zeroPaddedRow (K p.2) (D p.1 p.2) r ω‖}.indicator fun ω => ‖zeroPaddedRow (K p.2) (D p.1 p.2) r ω‖ |
      precedingFiltration (ℱ p.2) r]) ω‖ ∂μ ≤ if r < K p.2 then
        ε⁻¹ * tailSecondMoment μ (1 / ((j : ℝ) + 1)) (D p.1 p.2 r) else 0 := fun r => by
    refine (integral_norm_condExp_le _).trans ?_
    by_cases h : r < K p.2
    swap
    · simp [zeroPaddedRow, h]
    rw [ite_eq_left h]
    have e : zeroPaddedRow (K p.2) (D p.1 p.2) r = D p.1 p.2 r := by simp only [zeroPaddedRow, h, ite_true]
    have hm := (hX.isMartingaleDifference p.1 p.2).memLp_zeroPaddedRow r
    rw [e] at hm ⊢
    obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite hm (1 / ((j : ℝ) + 1))
    rw [tailSecondMoment, e1, ← integral_const_mul]
    refine integral_mono (integrable_indicator_norm (hm.integrable one_le_two) ε).norm
      (i1.const_mul _) fun ω => ?_
    by_cases h : ε < ‖D p.1 p.2 r ω‖
    · have h' : 1 / ((j : ℝ) + 1) < ‖D p.1 p.2 r ω‖ := (hj.trans_le (min_le_left _ _)).trans h
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, h', ite_true, norm_norm]
      rw [le_inv_mul_iff₀ hε]
      nlinarith [norm_nonneg (D p.1 p.2 r ω)]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ite_false, norm_zero]
      split_ifs <;> positivity
  have h2 : ∫ ω, ‖compensator (fun r => {ω | ε < ‖zeroPaddedRow (K p.2) (D p.1 p.2) r ω‖}.indicator fun ω => ‖zeroPaddedRow (K p.2) (D p.1 p.2) r ω‖)
      (precedingFiltration (ℱ p.2)) μ (k p) ω‖ ∂μ ≤ ε⁻¹ * (1 / ((j : ℝ) + 1)) := by
    refine (integral_norm_sum_le _ fun r _ => integrable_condExp).trans
      ((Finset.sum_le_sum fun r _ => h1 r).trans ?_)
    rw [sum_range_ite_eq (k p) (K p.2) fun s => ε⁻¹ * tailSecondMoment μ (1 / ((j : ℝ) + 1)) (D p.1 p.2 s), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hp3) (inv_pos.2 hε).le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
      fun _ _ _ => tailSecondMoment_nonneg _ _ _
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  refine h2.trans_lt ?_
  rw [inv_mul_lt_iff₀ hε]
  have := hj.trans_le (min_le_right _ _)
  nlinarith [mul_pos hε hη]

/-- **Functional central limit theorem for arrays with martingale approximations, stable form.** Let the
rows `X n t`, `0 ≤ t < K n`, be approximated by martingale differences (`IsMartingaleApproxArray`), and let
`T n` be clocks that increase with `t ∈ [0, 1]`. Suppose that, for every `t` and `v`, the Bartlett
estimators of the long-run variance of `⟪v, X n s⟫`, `s < T n t`, converge in probability to `Q t v`, first
in `n` and then in the number of lags. The variance process `Q` can be random; it is measurable for the
limit σ-field and has continuous paths. Then every continuous process that is uniformly close in
probability to `t ↦ ∑_{s < T n t} X n s` converges in `C([0, 1], E)`, stably relative to the limit
σ-field, to the Gaussian martingale with variance process `Q`. -/
theorem IsMartingaleApproxArray.stableTendsto [l.IsCountablyGenerated]
    (hX : IsMartingaleApproxArray l (fun _ => μ) ℱ K c S τ C ρ X D)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) {Q : unitInterval → E → Ω → ℝ}
    (hQm : ∀ t v, StronglyMeasurable[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l] (Q t v))
    (hQc : ∀ v, ∀ᵐ ω ∂μ, Continuous fun t => Q t v ω)
    (hQ : ∀ t v, HasLongRunLimit l (fun _ => μ) (fun n => (Finset.Ico 0 (K n : ℤ)).filter
      (· < (T n t : ℤ))) X (directionForm v) fun _ => Q t v)
    {κ : Kernel[limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l, ContinuousMap.measurableSpace] Ω
      C(unitInterval, E)} [IsMarkovKernel κ] (hκ : IsGaussianMartingaleKernel μ κ Q)
    {Z : ι → Ω → C(unitInterval, E)} (hZm : ∀ n, AEMeasurable (Z n) μ)
    (hZ : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    StableTendsto μ Z l κ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨n₀⟩⟩
  · exact fun f Y _ _ => tendsto_of_isEmpty
  have hS := hX.S_nonneg n₀
  have : Nonempty ι := ⟨n₀⟩
  obtain ⟨L, hLc, hL, hP⟩ := hX.exists_filter
  have hsnd : Tendsto Prod.snd L l := hL.le
  suffices h : StableTendsto μ (fun p : ℕ × ι => Z p.2) L κ by
    intro f Y hY hYm
    have := h f Y hY hYm
    have h1 := (tendsto_map'_iff (f := fun n => ∫ ω, Y ω * f (Z n ω) ∂μ) (g := Prod.snd)).2 this
    rwa [hL] at h1
  have hlim := limitSigmaAlgebra_comp hL fun n => precedingFiltration (ℱ n)
  generalize limitSigmaAlgebra (fun n => precedingFiltration (ℱ n)) l = m₀ at hQm κ hlim
  subst hlim
  obtain ⟨M, hMe⟩ : ∃ M : ℕ × ι → ℕ → Ω → E, M = fun p => zeroPaddedRow (K p.2) (D p.1 p.2) := ⟨_, rfl⟩
  have hMm : ∀ (p : ℕ × ι) r, StronglyMeasurable[precedingFiltration (ℱ p.2) (r + 1)] (M p r) := fun p r => by
    rw [hMe]; exact (hX.isMartingaleDifference p.1 p.2).stronglyMeasurable_zeroPaddedRow r
  have hM2 : ∀ (p : ℕ × ι) r, MemLp (M p r) 2 μ := fun p r => by
    rw [hMe]; exact (hX.isMartingaleDifference p.1 p.2).memLp_zeroPaddedRow r
  have hM0 : ∀ (p : ℕ × ι) r, μ[M p r | precedingFiltration (ℱ p.2) r] =ᵐ[μ] 0 := fun p r => by
    rw [hMe]; exact (hX.isMartingaleDifference p.1 p.2).condExp_zeroPaddedRow r
  have hML : CondLindebergL1 M (fun p => precedingFiltration (ℱ p.2)) (fun p => T p.2 1) μ L := by
    rw [hMe]; exact hX.condLindebergL1_zeroPaddedRow (fun i => (hP (i, 0)).mono fun p hp => hp.2.2.1) _
  have hfil : ∀ n t, (Finset.Ico 0 (K n : ℤ)).filter (· < (T n t : ℤ)) =
      Finset.Ico 0 ((min (T n t) (K n) : ℕ) : ℤ) := fun n t => by
    ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  refine stableTendsto_of_stopping (X := M) (K := fun p => T p.2 1) (T := fun p t _ => T p.2 t) hMm
    (fun p r => (hM2 p r).integrable one_le_two) hM0 ?_
    (fun p t j => MeasurableSet.const _) (fun p _ => hT p.2) (fun p _ => le_rfl) hQm hQc ?_ hκ
    (fun p => hZm p.2) ?_
  · exact hML
  · -- the quadratic variation
    intro t v
    have hQ' := hQ t v
    simp only [hfil] at hQ'
    refine (tendstoInMeasure_quadraticVariation hX hL hS (fun j r => (hP (j, r)).mono fun p hp => hp.1)
      ((hP (0, 0)).mono fun p hp => hp.2.1) (k := fun n => min (T n t) (K n)) (fun n => min_le_right _ _)
      (directionForm v) hQ').congr_left fun p => ae_of_all _ fun ω => ?_
    rw [← sum_range_ite_eq (T p.2 t) (K p.2) fun s => directionForm v (D p.1 p.2 s ω) (D p.1 p.2 s ω)]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : r < K p.2
    · simp only [hMe, zeroPaddedRow, h, ite_true, directionForm_apply, real_inner_comm, sq]
    · simp [hMe, zeroPaddedRow, h]
  · -- the partial sums
    intro ε hε
    rw [ENNReal.tendsto_nhds_zero]
    intro δ hδ
    have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
    filter_upwards [eventually_measure_windowSum_sub_le (fun j => (hP (j, 0)).mono fun p hp => hp.2.2.2)
      (half_pos hε) hδ2, hsnd.eventually (ENNReal.tendsto_nhds_zero.1 (hZ (ε / 2) (half_pos hε))
      (δ / 2) hδ2)] with p h1 h2
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
      ((add_le_add h1 h2).trans (ENNReal.add_halves δ).le))
    obtain ⟨t, ht⟩ := hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    have h4 := hcon.1 (min (T p.2 t) (K p.2)) (min_le_right _ _)
    have h5 := hcon.2 t
    have e1 : ∑ r ∈ Finset.range (T p.2 t), M p r ω =
        ∑ s ∈ Finset.Ico 0 ((min (T p.2 t) (K p.2) : ℕ) : ℤ), D p.1 p.2 s ω := by
      rw [← sum_range_ite_eq (T p.2 t) (K p.2) fun s => D p.1 p.2 s ω]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : r < K p.2 <;> simp [hMe, zeroPaddedRow, h]
    rw [e1] at ht
    rw [prefixSum, hfil] at h5
    simp only [windowSum, zero_add, Finset.sum_sub_distrib, ← dist_eq_norm] at h4
    linarith [dist_triangle (Z p.2 ω t) (∑ s ∈ Finset.Ico 0 ((min (T p.2 t) (K p.2) : ℕ) : ℤ), X p.2 s ω)
      (∑ s ∈ Finset.Ico 0 ((min (T p.2 t) (K p.2) : ℕ) : ℤ), D p.1 p.2 s ω)]

end Limit

/-! ### The weak form, with rows on different probability spaces -/

section Weak

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {K : ι → ℕ} {c : ι → ℝ} {S τ : ℝ} {C ρ : ℕ → ℝ}

theorem _root_.LongRunVariance.IsMartingaleDifference.comp_measurePreserving {Ω₁ Ω₂ E : Type*} {m₁ : MeasurableSpace Ω₁}
    {m₂ : MeasurableSpace Ω₂} {P : Measure Ω₁} {μ : Measure Ω₂} [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : Ω₁ → Ω₂} {ℱ : Filtration ℤ m₂} {I : Finset ℤ} {i : ℤ} {A : ℤ → Ω₂ → E}
    (hA : IsMartingaleDifference μ ℱ I i A) (hφ : MeasurePreserving φ P μ) :
    IsMartingaleDifference P (pullbackFiltration ℱ hφ.measurable) I i fun t => A t ∘ φ where
  memLp t ht := (hA.memLp t ht).comp_measurePreserving hφ
  stronglyMeasurable t ht := (hA.stronglyMeasurable t ht).comp_measurable (comap_measurable φ)
  condExp_eq_zero t ht :=
    (condExp_comp_comap_vector hφ (ℱ.le _) ((hA.memLp t ht).integrable one_le_two)).trans
      (hφ.quasiMeasurePreserving.ae_eq_comp (hA.condExp_eq_zero t ht))

theorem IsMartingaleApproxArray.comp_measurePreserving {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {X : ∀ n, ℤ → Ω n → E} {D : ℕ → ∀ n, ℤ → Ω n → E}
    (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D) {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω'} [IsProbabilityMeasure P] {φ : ∀ n, Ω' → Ω n}
    (hφ : ∀ n, MeasurePreserving (φ n) P (μ n)) :
    IsMartingaleApproxArray l (fun _ => P) (fun n => pullbackFiltration (ℱ n) (hφ n).measurable) K c S τ C ρ
      (fun n t => X n t ∘ φ n) fun q n t => D q n t ∘ φ n := by
  have key : ∀ n {f : Ω n → E}, MemLp f 2 (μ n) → l2Norm P (f ∘ φ n) = l2Norm (μ n) f := fun n f hf => by
    rw [l2Norm, l2Norm, eLpNorm_comp_measurePreserving hf.aestronglyMeasurable (hφ n)]
  exact
  { c_nonneg := hX.c_nonneg
    tendsto_c := hX.tendsto_c
    mul_sq_le := hX.mul_sq_le
    τ_nonneg := hX.τ_nonneg
    C_nonneg := hX.C_nonneg
    ρ_nonneg := hX.ρ_nonneg
    tendsto_ρ := hX.tendsto_ρ
    memLp := fun n t ht => (hX.memLp n t ht).comp_measurePreserving (hφ n)
    isMartingaleDifference := fun q n => (hX.isMartingaleDifference q n).comp_measurePreserving (hφ n)
    lindeberg := fun q ε hε η hη => (hX.lindeberg q ε hε η hη).mono fun n hn => by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_)) hn
      have hD := (hX.isMartingaleDifference q n).memLp t ht
      rw [tailSecondMoment, tailSecondMoment, (setIntegral_eq_integral_ite hD _).2,
        (setIntegral_eq_integral_ite (hD.comp_measurePreserving (hφ n)) _).2,
        ← integral_comp_measurePreserving (hφ n)
          (setIntegral_eq_integral_ite hD _).1.aestronglyMeasurable]
      rfl
    windowSum_le := fun n t v h0 hv => (key n (hX.memLp_windowSum h0 hv)).trans_le (hX.windowSum_le n t v h0 hv)
    windowSum_sub_le := fun q n t v h0 hv =>
      (key n (hX.memLp_windowSum_sub q h0 hv)).trans_le (hX.windowSum_sub_le q n t v h0 hv)
    tendsto_sup := fun ε hε δ hδ => (hX.tendsto_sup ε hε δ hδ).mono fun q hq => hq.mono fun n hn =>
      ((hφ n).measure_preimage_le _).trans hn }

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ∀ n, ℤ → Ω n → E} {D : ℕ → ∀ n, ℤ → Ω n → E}

/-- **Functional central limit theorem for arrays with martingale approximations, weak form.** The rows
can be defined on different probability spaces, and the variance function `Q` is not random. -/
theorem IsMartingaleApproxArray.tendstoInDistribution [l.IsCountablyGenerated]
    (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) {Q : unitInterval → E → ℝ}
    (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, HasLongRunLimit l μ (fun n => (Finset.Ico 0 (K n : ℤ)).filter (· < (T n t : ℤ))) X
      (directionForm v) fun _ _ => Q t v)
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q)
    {Z : ∀ n, Ω n → C(unitInterval, E)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l id μ ν := by
  set P : Measure (∀ n, Ω n) := Measure.infinitePi μ
  have hπ : ∀ n, MeasurePreserving (Function.eval n) P (μ n) := measurePreserving_eval_infinitePi μ
  set 𝒢 := fun n => precedingFiltration (pullbackFiltration (ℱ n) (hπ n).measurable)
  have hst := (hX.comp_measurePreserving hπ).stableTendsto (Q := fun t v _ => Q t v) hT
    (fun t v => stronglyMeasurable_const) (fun v => ae_of_all _ fun _ => hQc v)
    (fun t v ε hε δ hδ => (hQ t v ε hε δ hδ).mono fun M hM => hM.mono fun n hn =>
      le_trans ((hπ n).measure_preimage_le {ω | ε ≤ ‖weightedForm ((Finset.Ico 0 (K n : ℤ)).filter
        (· < (T n t : ℤ))) (fun t s => bartlett M (s - t)) (directionForm v) (fun t => X n t ω)
          (fun t => X n t ω) - Q t v‖}) hn)
    (κ := @Kernel.const _ _ (limitSigmaAlgebra 𝒢 l) ContinuousMap.measurableSpace ν)
    (fun N v => ae_of_all _ fun _ => hν N v)
    (Z := fun n => Z n ∘ Function.eval n) (fun n => (hZm n).comp_quasiMeasurePreserving
      (hπ n).quasiMeasurePreserving) fun ε hε => by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ ε hε)
        (fun _ => zero_le) fun n => le_trans (le_of_eq ?_) ((hπ n).measure_preimage_le _)
      rfl
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hZm measurable_id.aemeasurable]
  intro f
  have h1 := hst f (fun _ => 1) (integrable_const _) stronglyMeasurable_const
  simp only [one_mul, Kernel.const_apply, integral_const, probReal_univ, one_smul] at h1
  refine h1.congr fun n => ?_
  exact integral_comp_measurePreserving (hπ n)
    (f.continuous.measurable.comp_aemeasurable (hZm n)).aestronglyMeasurable

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- For real arrays the limit is `W ∘ η`, a Brownian motion run by the clock `η`, where `η t` is the limit
of the long-run variances up to `T n t`. -/
theorem IsMartingaleApproxArray.tendstoInDistribution_timeChange [l.IsCountablyGenerated]
    {X : ∀ n, ℤ → Ω n → ℝ} {D : ℕ → ∀ n, ℤ → Ω n → ℝ}
    (hX : IsMartingaleApproxArray l μ ℱ K c S τ C ρ X D)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) {η : unitInterval → ℝ≥0}
    (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, HasLongRunLimit l μ (fun n => (Finset.Ico 0 (K n : ℤ)).filter (· < (T n t : ℤ))) X
      (ContinuousLinearMap.mul ℝ ℝ) fun _ _ => (η t : ℝ))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω')
    {Z : ∀ n, Ω n → C(unitInterval, ℝ)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ)))
      μ P := by
  have hm := measurable_timeChangedBrownianPath_mk (d := Unit) (W := fun _ => W)
    (a := fun _ (_ : Unit) => (1 : ℝ)) (C := fun _ t _ => η t) (fun _ => hWm) (fun _ => hWc)
    (fun _ _ => hηc) ()
  have h1 := isGaussianMartingaleLaw_map_timeChangedBrownianPath (d := Unit) (W := fun _ => W)
    (a := fun _ (_ : Unit) => (1 : ℝ)) (C := fun _ t _ => η t) (fun _ => hW) iIndepFun.of_subsingleton
    (fun _ => hWm) (fun _ => hWc) (fun _ _ => hηc) (ω := ()) fun _ => hηm
  have h2 := hX.tendstoInDistribution hT (Q := fun t v => η t * v ^ 2)
    (fun v => (NNReal.continuous_coe.comp hηc).mul continuous_const)
    (fun t v => by simpa [mul_comm] using (hQ t).directionForm v)
    (by simpa using h1) hZm hZ
  refine TendstoInDistribution.congr (fun _ => .rfl) (.of_forall fun ω' => ?_)
    (⟨h2.forall_aemeasurable, hm.aemeasurable, by simpa using h2.tendsto⟩ :
      TendstoInDistribution Z l (fun ω' => timeChangedBrownianPath (fun _ => hWc) (fun _ _ => hηc)
        (fun _ (_ : Unit) => (1 : ℝ)) ((), ω')) μ P)
  ext t; simp

end Weak

end FunctionalLimit
