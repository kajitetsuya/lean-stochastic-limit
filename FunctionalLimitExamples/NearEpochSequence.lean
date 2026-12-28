/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit

/-!
# Davidson's Theorem 31.5 under strong mixing

`tendstoInDistribution_of_nearEpoch_of_mul_sq_le` derives the theorem from `tendstoInDistribution_of_nearEpoch`.
-/

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped ENNReal NNReal

namespace FunctionalLimitExamples

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P] {α : ℕ → ℝ}
  {p ε Cα Cν S : ℝ}

/-- The strong mixing case of Theorem 31.5 of Davidson (2021): `n * c n t ^ 2` is bounded, and the variances of the
partial sums up to `n t` converge to `t`. His condition on `∑ c²` over short intervals is not needed. -/
theorem tendstoInDistribution_of_nearEpoch_of_mul_sq_le {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {𝒜 : ∀ n, ℤ → MeasurableSpace (Ω n)}
    {c : ℕ → ℤ → ℝ} {X : ∀ n, ℤ → Ω n → ℝ}
    (hX : IsNearEpochArray μ 𝒜 α p ε Cα Cν S (fun n => Finset.Ico 0 (n : ℤ)) c X) {C : ℝ}
    (hc : ∀ n : ℕ, ∀ t ∈ Finset.Ico 0 (n : ℤ), n * c n t ^ 2 ≤ C)
    (he : ∀ t : unitInterval, Tendsto (fun n : ℕ => ∫ ω, (∑ s ∈ Finset.Ico 0 (⌊linearClock n t⌋₊ : ℤ),
      X n s ω) ^ 2 ∂μ n) atTop (𝓝 (t : ℝ)))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) n (linearClock n)) atTop
      (fun ω' => (⟨fun t : unitInterval => W ⟨t, t.2.1⟩ ω', (hWc ω').comp (by fun_prop)⟩ :
        C(unitInterval, ℝ))) μ P := by
  refine tendstoInDistribution_of_nearEpoch hX (fun δ hδ => ?_) monotone_linearClock
    (fun n => (linearClock_mem n 0).1) (fun n => (linearClock_mem n 1).2)
    (η := fun t => ⟨t, t.2.1⟩) (by fun_prop) (fun _ _ h => h) he hW hWm hWc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (C / δ ^ 2)] with n hn t ht
  by_contra hcon
  push Not at hcon
  rw [div_lt_iff₀ (by positivity)] at hn
  have h1 := hc n t ht
  have h2 : δ ^ 2 ≤ c n t ^ 2 := pow_le_pow_left₀ hδ.le hcon.le 2
  nlinarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) n)]

end FunctionalLimitExamples
