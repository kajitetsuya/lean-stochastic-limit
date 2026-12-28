/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.Consistency
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import LongRunVariance.Spectral

/-!
# Kernel estimators with a bandwidth

The weights are `k ((t - s) / γ n)` for a kernel `k` with an integrable spectral density `ψ`:
`k x = ∫ cos (x ξ) * ψ ξ dξ` and `k 0 = 1` (`IsLagWindow k ψ`). The density can take negative values, and no
integrability of `k` is needed: `k` vanishes at infinity by the Riemann-Lebesgue lemma, and this gives
the Hilbert-Schmidt condition. The bandwidth tends to infinity with `γ n * maxₜ c n t ^ 2 → 0`, which is
`γ n / n → 0` for `c n t = O(n ^ (-1/2))`.

## Main results

* `IsLagWindow.admissibleWeights`: these weights are admissible.
* `IsLagWindow.tendstoInProb_sub_rowSumCovariance` and `IsLagWindow.tendsto_integral_norm_sub_rowSumCovariance`: consistency.
* `eventually_sum_abs_cosTransform_le`: the row sums of a kernel are of smaller order than the number of
  observations, used for estimated parameters.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

namespace LongRunVariance

/-- `k` is a lag window with integrable spectral density `ψ`, normalized by `k 0 = 1`. -/
structure IsLagWindow (k ψ : ℝ → ℝ) : Prop where
  integrable : Integrable ψ
  eq_cosTransform : ∀ x, k x = cosTransform ψ x
  map_zero : k 0 = 1

theorem sum_ite_abs_sub_lt_le (I : Finset ℤ) (t : ℤ) (M : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∑ s ∈ I, (if |t - s| < (M : ℤ) then a else 0) ≤ 2 * M * a := by
  classical
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  gcongr
  have h1 : (I.filter fun s => |t - s| < (M : ℤ)) ⊆ Finset.Ico (t - M) (t + M) := by
    intro s hs
    rw [Finset.mem_filter, abs_lt] at hs
    rw [Finset.mem_Ico]; omega
  have h2 := Finset.card_le_card h1
  rw [Int.card_Ico, show t + (M : ℤ) - (t - M) = ((2 * M : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast] at h2
  exact_mod_cast h2

/-- A function that vanishes at infinity is small at large distances, on the scale `γ`. -/
theorem exists_forall_abs_le {f : ℝ → ℝ} (hf : Tendsto f (cocompact ℝ) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, ∀ γ : ℝ, 1 ≤ γ → ∀ t s : ℤ, (⌈R * γ⌉₊ : ℤ) ≤ |t - s| → |f ((t : ℝ) / γ - s / γ)| ≤ ε := by
  have h1 := hf.eventually (Metric.ball_mem_nhds 0 hε)
  rw [Metric.cobounded_eq_cocompact.symm, ← comap_norm_atTop, eventually_comap] at h1
  obtain ⟨R, hR⟩ := eventually_atTop.1 h1
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨N, fun γ hγ t s hts => ?_⟩
  have hγ0 : 0 < γ := by linarith
  have h2 : (N : ℝ) ≤ |(t : ℝ) / γ - s / γ| := by
    rw [← sub_div, abs_div, abs_of_pos hγ0, le_div_iff₀ hγ0]
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast hts
  have := hR _ (hN.trans h2) _ rfl
  rw [dist_zero_right, Real.norm_eq_abs] at this
  exact this.le

section

variable {ι : Type*} {l : Filter ι} {I : ι → Finset ℤ} {c : ι → ℤ → ℝ} {γ : ι → ℝ}

theorem ceil_mul_le {R : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) : (⌈R * γ⌉₊ : ℝ) ≤ (R + 1) * γ := by
  have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ R * γ)).le
  linarith

/-- The weighted Hilbert-Schmidt norm of kernel weights tends to zero. -/
theorem tendsto_weightedHilbertSchmidtSq_kernel {f : ℝ → ℝ} {A S : ℝ} (hf : Tendsto f (cocompact ℝ) (𝓝 0))
    (hA : ∀ x, |f x| ≤ A) (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) {r : ι → ℝ}
    (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0)) :
    Tendsto (fun n => weightedHilbertSchmidtSq (I n) (c n) fun t s => f ((t : ℝ) / γ n - s / γ n)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hS0 : ∀ n, 0 ≤ ∑ t ∈ I n, c n t ^ 2 := fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, η ^ 2 * S ^ 2 < ε / 2 := by
    refine ⟨√(ε / 2 / (S ^ 2 + 1)), by positivity, ?_⟩
    rw [Real.sq_sqrt (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg S]
  obtain ⟨R, hR⟩ := exists_forall_abs_le hf hη0
  have h1 : Tendsto (fun n => |S| * (2 * (R + 1) * A ^ 2) * (γ n * r n)) l (𝓝 0) := by
    simpa using hγr.const_mul (|S| * (2 * (R + 1) * A ^ 2))
  filter_upwards [hr, hγ.eventually_ge_atTop 1, h1.eventually (gt_mem_nhds (half_pos hε))]
    with n h2 h3 h4
  rw [Real.dist_0_eq_abs, abs_of_nonneg (weightedHilbertSchmidtSq_nonneg _ _ _)]
  have hS1 : 0 ≤ S := (hS0 n).trans (hS n)
  set M := ⌈R * γ n⌉₊
  have h5 : ∀ t ∈ I n, ∑ s ∈ I n, f ((t : ℝ) / γ n - s / γ n) ^ 2 * c n t ^ 2 * c n s ^ 2 ≤
      c n t ^ 2 * (2 * (R + 1) * A ^ 2 * (γ n * r n) + η ^ 2 * S) := by
    intro t ht
    have hr0 : 0 ≤ r n := (sq_nonneg _).trans (h2 t ht)
    calc _ ≤ ∑ s ∈ I n, (c n t ^ 2 * (if |t - s| < (M : ℤ) then A ^ 2 * r n else 0) +
          c n t ^ 2 * (η ^ 2 * c n s ^ 2)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          split_ifs with h
          · have h6 : f ((t : ℝ) / γ n - s / γ n) ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 (hA _)).1
              (abs_le.1 (hA _)).2
            have h7 := mul_le_mul h6 (h2 s hs) (sq_nonneg _) (sq_nonneg _)
            calc _ = c n t ^ 2 * (f ((t : ℝ) / γ n - s / γ n) ^ 2 * c n s ^ 2) := by ring
              _ ≤ c n t ^ 2 * (A ^ 2 * r n) := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
              _ ≤ _ := le_add_of_nonneg_right (by positivity)
          · have h6 := hR (γ n) h3 t s (not_lt.1 h)
            have h7 : f ((t : ℝ) / γ n - s / γ n) ^ 2 ≤ η ^ 2 := sq_le_sq' (abs_le.1 h6).1
              (abs_le.1 h6).2
            rw [mul_zero, zero_add]
            calc _ = c n t ^ 2 * (f ((t : ℝ) / γ n - s / γ n) ^ 2 * c n s ^ 2) := by ring
              _ ≤ _ := by gcongr
      _ ≤ c n t ^ 2 * (2 * M * (A ^ 2 * r n)) + c n t ^ 2 * (η ^ 2 * S) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
          · exact sum_ite_abs_sub_lt_le _ _ _ (by positivity)
          · exact hS n
      _ ≤ _ := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left (add_le_add_left ?_ _) (sq_nonneg _)
          have := ceil_mul_le (R := R) h3
          calc 2 * (M : ℝ) * (A ^ 2 * r n) ≤ 2 * ((R + 1) * γ n) * (A ^ 2 * r n) := by gcongr
            _ = _ := by ring
  rcases (I n).eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
  · simp [weightedHilbertSchmidtSq, he, hε]
  have hr0 : 0 ≤ r n := (sq_nonneg _).trans (h2 t₀ ht₀)
  calc weightedHilbertSchmidtSq (I n) (c n) (fun t s => f ((t : ℝ) / γ n - s / γ n)) ≤
        ∑ t ∈ I n, c n t ^ 2 * (2 * (R + 1) * A ^ 2 * (γ n * r n) + η ^ 2 * S) := Finset.sum_le_sum h5
    _ ≤ S * (2 * (R + 1) * A ^ 2 * (γ n * r n) + η ^ 2 * S) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hS n) (by positivity)
    _ < ε := by
        rw [abs_of_nonneg hS1] at h4
        nlinarith

/-- The row sums of a kernel that vanishes at infinity are of smaller order than `N n`, if there are at
most `N n` observations and the bandwidth is of smaller order than `N n`. -/
theorem eventually_sum_abs_kernel_le {f : ℝ → ℝ} {A : ℝ} (hf : Tendsto f (cocompact ℝ) (𝓝 0))
    (hA : ∀ x, |f x| ≤ A) {N : ι → ℝ} (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n)
    (hγ : Tendsto γ l atTop) (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ t ∈ I n, ∑ s ∈ I n, |f ((t : ℝ) / γ n - s / γ n)| ≤ ε * N n := by
  obtain ⟨R, hR⟩ := exists_forall_abs_le hf (half_pos hε)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
  have h1 : Tendsto (fun n => 2 * (R + 1) * A * (γ n / N n)) l (𝓝 0) := by
    simpa using hγN.const_mul (2 * (R + 1) * A)
  filter_upwards [hN, hγ.eventually_ge_atTop 1, h1.eventually (gt_mem_nhds (half_pos hε))]
    with n h2 h3 h4 t ht
  have hNpos : 0 < N n := lt_of_lt_of_le (by exact_mod_cast Finset.card_pos.2 ⟨t, ht⟩) h2
  have := ceil_mul_le (R := R) h3
  calc _ ≤ ∑ s ∈ I n, ((if |t - s| < (⌈R * γ n⌉₊ : ℤ) then A else 0) + ε / 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with h
        · linarith [hA ((t : ℝ) / γ n - s / γ n)]
        · linarith [hR (γ n) h3 t s (not_lt.1 h)]
    _ ≤ 2 * ⌈R * γ n⌉₊ * A + (I n).card * (ε / 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        gcongr
        exact sum_ite_abs_sub_lt_le _ _ _ hA0
    _ ≤ 2 * (R + 1) * A * (γ n / N n) * N n + N n * (ε / 2) := by
        have e : 2 * (R + 1) * A * (γ n / N n) * N n = 2 * ((R + 1) * γ n) * A := by field_simp
        rw [e]; gcongr
    _ ≤ _ := by nlinarith

/-- Row sums for the kernel of an integrable density. -/
theorem eventually_sum_abs_cosTransform_le {g : ℝ → ℝ} (hg : Integrable g) {N : ι → ℝ}
    (hN : ∀ᶠ n in l, ((I n).card : ℝ) ≤ N n) (hγ : Tendsto γ l atTop)
    (hγN : Tendsto (fun n => γ n / N n) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∀ t ∈ I n, ∑ s ∈ I n, |cosTransform g ((t : ℝ) / γ n - s / γ n)| ≤ ε * N n :=
  eventually_sum_abs_kernel_le (tendsto_cosTransform_cocompact hg) (abs_cosTransform_le hg) hN hγ hγN hε

namespace IsLagWindow

variable {k ψ : ℝ → ℝ}

theorem neg (hk : IsLagWindow k ψ) (x : ℝ) : k (-x) = k x := by
  rw [hk.eq_cosTransform, hk.eq_cosTransform, cosTransform_neg]

/-- **Kernel weights are admissible** when the bandwidth `γ n` tends to infinity and
`γ n * maxₜ c n t ^ 2 → 0`. -/
theorem admissibleWeights (hk : IsLagWindow k ψ) {S : ℝ} (hS : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S) {r : ι → ℝ}
    (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0)) :
    AdmissibleWeights l I c (fun n t s => k (((t : ℝ) - s) / γ n)) (∫ ξ, |ψ ξ|) where
  schur := .of_forall fun n => (schurBound_cosTransform hk.integrable (I n)
    fun t : ℤ => (t : ℝ) / γ n).congr fun t _ s _ => by rw [hk.eq_cosTransform, sub_div]
  nearDiagonal h ε hε := by
    have hc : ContinuousAt k 0 := by
      rw [show k = cosTransform ψ from funext hk.eq_cosTransform]
      exact (continuous_cosTransform hk.integrable).continuousAt
    obtain ⟨δ, hδ, H⟩ := Metric.continuousAt_iff.1 hc ε hε
    filter_upwards [hγ.eventually_gt_atTop (h / δ), hγ.eventually_gt_atTop 0] with n h1 h2 t _ s _ hts
    have h3 : dist (((t : ℝ) - s) / γ n) 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
      rw [div_lt_iff₀ hδ] at h1
      have : |(t : ℝ) - s| ≤ h := by exact_mod_cast hts
      linarith
    have := H h3
    rw [hk.map_zero, Real.dist_eq] at this
    exact this.le
  weightedHilbertSchmidtSq := by
    refine (tendsto_weightedHilbertSchmidtSq_kernel (tendsto_cosTransform_cocompact hk.integrable)
      (abs_cosTransform_le hk.integrable) hS hr hγ hγr).congr fun n => ?_
    simp only [hk.eq_cosTransform, sub_div]

/-- Rescaling: `k (x / a)` has density `a * ψ (a * ξ)`. -/
theorem scale (hk : IsLagWindow k ψ) {a : ℝ} (ha : 0 < a) :
    IsLagWindow (fun x => k (x / a)) fun ξ => a * ψ (a * ξ) where
  integrable := (Integrable.comp_mul_left' hk.integrable ha.ne').const_mul a
  eq_cosTransform x := by
    rw [hk.eq_cosTransform, cosTransform, cosTransform]
    have := Measure.integral_comp_mul_left (fun ξ => Real.cos (x / a * ξ) * ψ ξ) a
    rw [abs_of_pos (inv_pos.2 ha), smul_eq_mul] at this
    have h2 : ∀ ξ, Real.cos (x * ξ) * (a * ψ (a * ξ)) =
        a * (Real.cos (x / a * (a * ξ)) * ψ (a * ξ)) := fun ξ => by
      rw [show x / a * (a * ξ) = x * ξ by field_simp]; ring
    simp_rw [h2]
    rw [integral_const_mul, this, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  map_zero := by simp [hk.map_zero]

end IsLagWindow

end

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {I : ι → Finset ℤ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G] {X : ∀ n, ℤ → Ω n → E}
  {k ψ : ℝ → ℝ} {γ r : ι → ℝ}

/-- **Consistency of kernel estimators, in probability.** -/
theorem IsLagWindow.tendstoInProb_sub_rowSumCovariance (hk : IsLagWindow k ψ) (hX : ShortRange l μ I c X)
    (B : E →L[ℝ] E →L[ℝ] G) (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0))
    (hlag : ∀ h, TendstoInProb μ (fun n ω => lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n) l) :
    TendstoInProb μ (fun n ω => weightedForm (I n) (fun t s => k (((t : ℝ) - s) / γ n)) B
      (fun t => X n t ω) (fun t => X n t ω) - rowSumCovariance (μ n) (I n) B (X n)) l := by
  obtain ⟨S, -, hS⟩ := hX.exists_sum_le
  exact hX.tendstoInProb_sub_rowSumCovariance B (integral_nonneg fun _ => abs_nonneg _)
    (hk.admissibleWeights hS hr hγ hγr) hlag

/-- **Consistency of kernel estimators, in `L¹`.** -/
theorem IsLagWindow.tendsto_integral_norm_sub_rowSumCovariance (hk : IsLagWindow k ψ) (hX : ShortRange l μ I c X)
    (B : E →L[ℝ] E →L[ℝ] G) (hr : ∀ᶠ n in l, ∀ t ∈ I n, c n t ^ 2 ≤ r n) (hγ : Tendsto γ l atTop)
    (hγr : Tendsto (fun n => γ n * r n) l (𝓝 0))
    (hlag : ∀ h, Tendsto (fun n => ∫ ω, ‖lagForm (I n) h B (fun t => X n t ω) -
      ∫ ω, lagForm (I n) h B (fun t => X n t ω) ∂μ n‖ ∂μ n) l (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ‖weightedForm (I n) (fun t s => k (((t : ℝ) - s) / γ n)) B
      (fun t => X n t ω) (fun t => X n t ω) - rowSumCovariance (μ n) (I n) B (X n)‖ ∂μ n) l (𝓝 0) := by
  obtain ⟨S, -, hS⟩ := hX.exists_sum_le
  exact hX.tendsto_integral_norm_sub_rowSumCovariance B (integral_nonneg fun _ => abs_nonneg _)
    (hk.admissibleWeights hS hr hγ hγr) hlag

end LongRunVariance
