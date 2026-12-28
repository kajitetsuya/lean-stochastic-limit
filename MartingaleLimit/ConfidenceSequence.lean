/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Confidence sequences by the method of mixtures

If `exp (r S - r² V / 2)` is a supermartingale for every real `r`, integrating over a normal
distribution of `r` with precision `ρ` gives the supermartingale
`√(ρ / (V + ρ)) exp (S² / (2 (V + ρ)))`. Ville's inequality then bounds `|S n|` at all times
simultaneously by a boundary that grows like `√(V log V)`, with no restriction on `V`. This is the
method of Robbins (1970) and of de la Peña, Klass, and Lai (2004).

## Main statements

* `supermartingale_mixture`: the mixture supermartingale.
* `measureReal_exists_sqrt_le_abs`: the confidence sequence.
* `measureReal_exists_sqrt_le_abs_selfNormalized`: a confidence sequence for every square-integrable
  martingale, with variance process `([S] + 2⟨S⟩) / 3`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

/-- The normal mixture of `exp (r s - r² v / 2)`, in closed form. -/
noncomputable def normalMixture (ρ s v : ℝ) : ℝ :=
  √(ρ / (v + ρ)) * Real.exp (s ^ 2 / (2 * (v + ρ)))

theorem normalMixture_nonneg (ρ s v : ℝ) : 0 ≤ normalMixture ρ s v := by
  unfold normalMixture; positivity

/-- The Gaussian integral behind the method of mixtures. -/
theorem lintegral_exp_gaussian_weight {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 ≤ v) (s : ℝ) :
    ∫⁻ r : ℝ, ENNReal.ofReal (Real.exp (r * s - r ^ 2 / 2 * v)) *
        ENNReal.ofReal (√(ρ / (2 * Real.pi)) * Real.exp (-(ρ / 2) * r ^ 2)) =
      ENNReal.ofReal (normalMixture ρ s v) := by
  have hw : 0 < v + ρ := by positivity
  set b : ℝ := (v + ρ) / 2 with hb
  have hb0 : 0 < b := by positivity
  set C : ℝ := √(ρ / (2 * Real.pi)) * Real.exp (s ^ 2 / (2 * (v + ρ))) with hC
  have e1 : ∀ r : ℝ, ENNReal.ofReal (Real.exp (r * s - r ^ 2 / 2 * v)) *
      ENNReal.ofReal (√(ρ / (2 * Real.pi)) * Real.exp (-(ρ / 2) * r ^ 2)) =
      ENNReal.ofReal (C * Real.exp (-b * (r - s / (v + ρ)) ^ 2)) := fun r => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hC, mul_left_comm, mul_assoc, ← Real.exp_add,
      ← Real.exp_add]
    congr 3
    rw [hb]
    field_simp
    ring
  have hi0 : Integrable fun r : ℝ => Real.exp (-b * (r - s / (v + ρ)) ^ 2) :=
    (integrable_exp_neg_mul_sq hb0).comp_sub_right (s / (v + ρ))
  simp_rw [e1]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi0.const_mul C)
    (ae_of_all _ fun r => by positivity), integral_const_mul,
    integral_sub_right_eq_self (fun r : ℝ => Real.exp (-b * r ^ 2)), integral_gaussian]
  congr 1
  rw [hC, normalMixture, mul_right_comm, ← Real.sqrt_mul (by positivity)]
  congr 2
  rw [hb]
  field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {S V : ℕ → Ω → ℝ}

/-- **The mixture supermartingale.** If `exp (r S - r² V / 2)` is a supermartingale for every `r`,
with `S 0 = V 0 = 0` and `V ≥ 0`, then so is its mixture over a centered normal distribution of `r`
with precision `ρ`. -/
theorem supermartingale_mixture (hSm : StronglyAdapted ℱ S) (hVm : StronglyAdapted ℱ V)
    (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0) (hV : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω)
    (h : ∀ r : ℝ, Supermartingale (fun n ω => Real.exp (r * S n ω - r ^ 2 / 2 * V n ω)) ℱ μ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    Supermartingale (fun n ω => normalMixture ρ (S n ω) (V n ω)) ℱ μ := by
  have hmeas : Measurable fun p : ℝ × ℝ => normalMixture ρ p.1 p.2 := by
    unfold normalMixture; fun_prop
  have hadp : StronglyAdapted ℱ fun n ω => normalMixture ρ (S n ω) (V n ω) := fun n =>
    (hmeas.comp ((hSm n).measurable.prodMk (hVm n).measurable)).stronglyMeasurable
  set w : ℝ → ℝ≥0∞ := fun r =>
    ENNReal.ofReal (√(ρ / (2 * Real.pi)) * Real.exp (-(ρ / 2) * r ^ 2)) with hw
  have hwm : Measurable w := by rw [hw]; fun_prop
  have hSm' : ∀ n, Measurable (S n) := fun n => ((hSm n).mono (ℱ.le n)).measurable
  have hVm' : ∀ n, Measurable (V n) := fun n => ((hVm n).mono (ℱ.le n)).measurable
  -- Tonelli's theorem on an event
  have hswap : ∀ n (A : Set Ω), ∫⁻ ω in A, ENNReal.ofReal (normalMixture ρ (S n ω) (V n ω)) ∂μ =
      ∫⁻ r : ℝ, (∫⁻ ω in A, ENNReal.ofReal
        (Real.exp (r * S n ω - r ^ 2 / 2 * V n ω)) ∂μ) * w r := fun n A => by
    have e : ∫⁻ ω in A, ENNReal.ofReal (normalMixture ρ (S n ω) (V n ω)) ∂μ =
        ∫⁻ ω in A, (∫⁻ r : ℝ, ENNReal.ofReal
          (Real.exp (r * S n ω - r ^ 2 / 2 * V n ω)) * w r) ∂μ := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hV n] with ω hω
      exact (lintegral_exp_gaussian_weight hρ hω (S n ω)).symm
    rw [e, lintegral_lintegral_swap]
    · refine lintegral_congr fun r => ?_
      have hm : Measurable fun ω => ENNReal.ofReal
          (Real.exp (r * S n ω - r ^ 2 / 2 * V n ω)) := by
        have := hSm' n; have := hVm' n; fun_prop
      exact lintegral_mul_const _ hm
    · have h1 : Measurable fun p : Ω × ℝ => S n p.1 := (hSm' n).comp measurable_fst
      have h2 : Measurable fun p : Ω × ℝ => V n p.1 := (hVm' n).comp measurable_fst
      have h3 : Measurable fun p : Ω × ℝ => w p.2 := hwm.comp measurable_snd
      refine Measurable.aemeasurable (Measurable.mul ?_ h3)
      fun_prop
  -- the supermartingale inequality on events
  have hstep : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, ENNReal.ofReal (normalMixture ρ (S (n + 1) ω) (V (n + 1) ω)) ∂μ ≤
        ∫⁻ ω in A, ENNReal.ofReal (normalMixture ρ (S n ω) (V n ω)) ∂μ := fun n A hA => by
    rw [hswap, hswap]
    refine lintegral_mono fun r => ?_
    refine mul_le_mul' ?_ le_rfl
    rw [← ofReal_integral_eq_lintegral_ofReal ((h r).integrable _).integrableOn
        (ae_of_all _ fun ω => (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal ((h r).integrable _).integrableOn
        (ae_of_all _ fun ω => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((h r).setIntegral_le (Nat.le_succ n) hA)
  have hzero : ∀ ω, normalMixture ρ (S 0 ω) (V 0 ω) = 1 := fun ω => by
    simp [normalMixture, hS0, hV0, hρ.ne']
  have hfin : ∀ n, ∫⁻ ω, ENNReal.ofReal (normalMixture ρ (S n ω) (V n ω)) ∂μ ≤ 1 := fun n => by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      have := hstep n univ MeasurableSet.univ
      rw [setLIntegral_univ, setLIntegral_univ] at this
      exact this.trans ih
  have hint : ∀ n, Integrable (fun ω => normalMixture ρ (S n ω) (V n ω)) μ := fun n =>
    ⟨((hadp n).mono (ℱ.le n)).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => normalMixture_nonneg _ _ _)]
      exact (hfin n).trans_lt ENNReal.one_lt_top⟩
  refine supermartingale_of_setIntegral_succ_le hadp hint fun n A hA => ?_
  have h1 := hstep n A hA
  rw [← ofReal_integral_eq_lintegral_ofReal (hint _).integrableOn
      (ae_of_all _ fun ω => normalMixture_nonneg _ _ _),
    ← ofReal_integral_eq_lintegral_ofReal (hint _).integrableOn
      (ae_of_all _ fun ω => normalMixture_nonneg _ _ _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω => normalMixture_nonneg _ _ _)).1 h1

/-- **Confidence sequence by the method of mixtures.** With probability at least `1 - α`,
`|S n| < √((V n + ρ) (log ((V n + ρ) / ρ) + 2 log (1 / α)))` for all `n` simultaneously. -/
theorem measureReal_exists_sqrt_le_abs (hSm : StronglyAdapted ℱ S) (hVm : StronglyAdapted ℱ V)
    (hS0 : ∀ ω, S 0 ω = 0) (hV0 : ∀ ω, V 0 ω = 0) (hV : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ V n ω)
    (h : ∀ r : ℝ, Supermartingale (fun n ω => Real.exp (r * S n ω - r ^ 2 / 2 * V n ω)) ℱ μ)
    {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    μ.real {ω | ∃ n, √((V n ω + ρ) * (Real.log ((V n ω + ρ) / ρ) + 2 * Real.log (1 / α))) ≤
      |S n ω|} ≤ α := by
  have hM := supermartingale_mixture hSm hVm hS0 hV0 hV h hρ
  have h1 := measureReal_exists_ge_le_of_supermartingale hM
    (fun n => ae_of_all _ fun ω => normalMixture_nonneg _ _ _) (one_div_pos.2 hα)
  have h2 : ∫ ω, normalMixture ρ (S 0 ω) (V 0 ω) ∂μ = 1 := by
    simp [normalMixture, hS0, hV0, hρ.ne']
  rw [h2, one_div_one_div] at h1
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) h1
  filter_upwards [ae_all_iff.2 hV] with ω hω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hw : 0 < V n ω + ρ := by linarith [hω n]
  have h3 : (V n ω + ρ) * (Real.log ((V n ω + ρ) / ρ) + 2 * Real.log (1 / α)) ≤ S n ω ^ 2 := by
    rw [← sq_abs]
    exact Real.sqrt_le_left (abs_nonneg _) |>.1 hn
  have h4 : √(ρ / (V n ω + ρ)) = Real.exp (-(Real.log ((V n ω + ρ) / ρ) / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [← inv_div (V n ω + ρ) ρ, Real.log_inv]
    ring
  have h5 : Real.log (1 / α) + Real.log ((V n ω + ρ) / ρ) / 2 ≤
      S n ω ^ 2 / (2 * (V n ω + ρ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  change 1 / α ≤ normalMixture ρ (S n ω) (V n ω)
  rw [normalMixture, h4, ← Real.exp_add, ← Real.log_le_iff_le_exp (by positivity)]
  linarith

/-- **A confidence sequence for every square-integrable martingale.** With
`V n = (∑_{j<n} X j ² + 2 ∑_{j<n} E[X j ² | ℱ j]) / 3`, with probability at least `1 - α`,
`|∑_{j<n} X j| < √((V n + ρ) (log ((V n + ρ) / ρ) + 2 log (1 / α)))` for all `n`. -/
theorem measureReal_exists_sqrt_le_abs_selfNormalized {X : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j)) (hX : ∀ j, MemLp (X j) 2 μ)
    (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    μ.real {ω | ∃ n, √(((∑ j ∈ Finset.range n, X j ω ^ 2 +
        2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3 + ρ) *
        (Real.log (((∑ j ∈ Finset.range n, X j ω ^ 2 +
          2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3 + ρ) / ρ) +
            2 * Real.log (1 / α))) ≤ |∑ j ∈ Finset.range n, X j ω|} ≤ α := by
  refine measureReal_exists_sqrt_le_abs (μ := μ) (ℱ := ℱ)
    (S := fun n ω => ∑ j ∈ Finset.range n, X j ω)
    (V := fun n ω => (∑ j ∈ Finset.range n, X j ω ^ 2 +
      2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3)
    (stronglyMeasurable_partialSum hXm) (fun n => ?_) (fun ω => by simp)
    (fun ω => by simp [compensator]) (fun n => ?_)
    (fun r => supermartingale_exp_selfNormalized hXm hX hmd r) hρ hα
  · have h1 : StronglyMeasurable[ℱ n] fun ω => ∑ j ∈ Finset.range n, X j ω ^ 2 :=
      stronglyMeasurable_partialSum (X := fun j ω => X j ω ^ 2) (fun j => (hXm j).pow 2) n
    have h2 : StronglyMeasurable[ℱ n] (compensator (fun j ω => X j ω ^ 2) ℱ μ n) :=
      stronglyMeasurable_compensator (Nat.le_succ n)
    exact ((h1.measurable.add (h2.measurable.const_mul 2)).div_const 3).stronglyMeasurable
  · filter_upwards [ae_compensator_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => X j ω ^ 2)
      (fun _ _ => sq_nonneg _) n] with ω hω
    have : 0 ≤ ∑ j ∈ Finset.range n, X j ω ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity

end MartingaleLimit
