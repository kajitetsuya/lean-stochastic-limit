/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.FunctionalStable
import MartingaleLimit.MartingaleCLT
import MartingaleLimit.Rosenthal
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The stable functional martingale central limit theorem

Let `X n j` be integrable martingale differences with values in a finite-dimensional inner product
space, and let `u n` be continuous increasing clocks from `[0, 1]` to `[0, K n]`. If the conditional
`L¹` Lindeberg condition holds, and the sums of squares up to time `u n t` converge in probability to
a variance process `Q t` that is continuous in `t` and may be random, then the interpolated partial
sums converge in `C([0, 1], E)`, stably, to a Gaussian martingale with variance process `Q`.

## Main statements

* `measure_exists_block_le`: a maximal inequality over blocks for bounded martingales, from the
  Rosenthal inequality with `p = 4` and predictable stopping.
* `asympEquicontinuousInMeasure_sum_stopping`: asymptotic equicontinuity.
* `stableTendsto_fidi_stopping`: finite-dimensional convergence.
* `stableTendsto_of_stopping`: the functional central limit theorem for clocks that are stopping
  times, and for any continuous process that is uniformly close to the partial sums.
* `stableTendsto_interpolatedProcess`: the case of deterministic clocks and interpolated sums.

`MartingaleLimit.FunctionalBrownian` identifies the limit of real martingales as a time-changed
Brownian motion.

## References

* Hall and Heyde (1980), *Martingale Limit Theory and Its Application*, Chapter 4. Their
  Section 4.2 is treated in `MartingaleLimit.SelfNormalizedMartingale`.
* Häusler and Luschgy (2015), *Stable Convergence and Stable Limit Theorems*.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

namespace MartingaleLimit

/-! ### A maximal inequality over blocks -/

section Blocks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {Y v : ℕ → Ω → ℝ} {b θ M ε : ℝ}

/-- The fourth moment of a bounded martingale restricted to predictable events, in terms of a
predictable bound `v` for its conditional variances. -/
private theorem lintegral_block_le (hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j))
    (hYb : ∀ᵐ ω ∂μ, ∀ j, |Y j ω| ≤ b) (hmd : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0)
    (hvm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hv : ∀ᵐ ω ∂μ, ∀ j, (μ[fun ω => Y j ω ^ 2 | ℱ j]) ω ≤ v j ω)
    {A : ℕ → Set Ω} (hA : ∀ j, MeasurableSet[ℱ j] (A j)) (N : ℕ)
    (hU : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range N, (A j).indicator (v j) ω ≤ θ) :
    ∫⁻ ω, (⨆ k ∈ Finset.range (N + 1), ‖∑ j ∈ Finset.range k, (A j).indicator (Y j) ω‖ₑ) ^ (4 : ℝ)
      ∂μ ≤ rosenthalConst 4 *
        ENNReal.ofReal ((θ + b ^ 2) * ∫ ω, ∑ j ∈ Finset.range N, (A j).indicator (v j) ω ∂μ) := by
  have hAm := fun j => ℱ.le j _ (hA j)
  have hY2 : ∀ j, MemLp (Y j) 2 μ := fun j =>
    MemLp.of_bound ((hYm j).mono (ℱ.le _)).aestronglyMeasurable b (by
      filter_upwards [hYb] with ω h using h j)
  set Z : ℕ → Ω → ℝ := fun j => (A j).indicator (Y j) with hZ
  have hZm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j) := fun j =>
    (hYm j).indicator (ℱ.mono j.le_succ _ (hA j))
  have hZ2 : ∀ j, MemLp (Z j) 2 μ := fun j => (hY2 j).indicator (hAm j).nullMeasurableSet
  have hZd : ∀ j, μ[Z j | ℱ j] =ᵐ[μ] 0 := fun j => by
    filter_upwards [condExp_indicator ((hY2 j).integrable one_le_two) (hA j), hmd j] with ω h1 h2
    rw [h1]
    by_cases h : ω ∈ A j <;> simp [h, h2]
  have hZsq : ∀ j, (fun ω => Z j ω ^ 2) = (A j).indicator fun ω => Y j ω ^ 2 := fun j => by
    funext ω
    by_cases h : ω ∈ A j <;> simp [hZ, h]
  set U : Ω → ℝ := fun ω => ∑ j ∈ Finset.range N, (A j).indicator (v j) ω with hUdef
  set V := compensator (fun j ω => Z j ω ^ 2) ℱ μ N with hV
  have hV0 : ∀ᵐ ω ∂μ, 0 ≤ V ω := ae_compensator_nonneg (fun _ _ => sq_nonneg _) N
  have hVU : ∀ᵐ ω ∂μ, V ω ≤ U ω := by
    have h1 : ∀ᵐ ω ∂μ, ∀ j, (μ[fun ω => Z j ω ^ 2 | ℱ j]) ω =
        (A j).indicator (μ[fun ω => Y j ω ^ 2 | ℱ j]) ω := ae_all_iff.2 fun j => by
      rw [hZsq]
      exact condExp_indicator (hY2 j).integrable_sq (hA j)
    filter_upwards [h1, hv] with ω h1 h2
    refine Finset.sum_le_sum fun j _ => ?_
    rw [h1 j]
    exact indicator_le_indicator (h2 j)
  have hUm : AEStronglyMeasurable U μ := (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    ((hvm j).mono (ℱ.le j)).indicator (hAm j)).aestronglyMeasurable
  have hUi : Integrable U μ := Integrable.of_bound hUm θ (by
    filter_upwards [hV0, hVU, hU] with ω h1 h2 h3
    rw [Real.norm_of_nonneg (h1.trans h2)]
    exact h3)
  have hθ0 : 0 ≤ θ := by
    obtain ⟨ω, h1, h2, h3⟩ := (hV0.and (hVU.and hU)).exists
    exact h1.trans (h2.trans h3)
  refine (lintegral_iSup_range_rpow_le_rosenthal hZm hZ2 hZd (by norm_num) N).trans ?_
  gcongr
  have h1 : ∫⁻ ω, ENNReal.ofReal (V ω ^ ((4 : ℝ) / 2)) ∂μ ≤ ENNReal.ofReal (θ * ∫ ω, U ω ∂μ) := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hUi.const_mul θ) (by
      filter_upwards [hV0, hVU] with ω h1 h2 using mul_nonneg hθ0 (h1.trans h2))]
    refine lintegral_mono_ae ?_
    filter_upwards [hV0, hVU, hU] with ω h1 h2 h3
    refine ENNReal.ofReal_le_ofReal ?_
    have : V ω ^ ((4 : ℝ) / 2) = V ω ^ 2 := by
      rw [← Real.rpow_natCast]; norm_num
    rw [this]
    have h4 : U ω ≤ θ := h3
    nlinarith
  have h2 : ∑ j ∈ Finset.range N, ∫⁻ ω, ‖Z j ω‖ₑ ^ (4 : ℝ) ∂μ ≤
      ENNReal.ofReal (b ^ 2 * ∫ ω, U ω ∂μ) := by
    have h3 : ∀ j, ∫⁻ ω, ‖Z j ω‖ₑ ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (b ^ 2 * ∫ ω, Z j ω ^ 2 ∂μ) :=
        fun j => by
      rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal
        ((hZ2 j).integrable_sq.const_mul _) (ae_of_all _ fun ω => by positivity)]
      refine lintegral_mono_ae ?_
      filter_upwards [hYb] with ω h
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : ‖Z j ω‖ ^ (4 : ℝ) = Z j ω ^ 2 * Z j ω ^ 2 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
          ← sq_abs (Z j ω)]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h5 : |Z j ω| ≤ b := by
        have := norm_indicator_le_norm_self (s := A j) (Y j) ω
        exact this.trans (h j)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h5 2
    refine (Finset.sum_le_sum fun j _ => h3 j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h4 : ∑ j ∈ Finset.range N, ∫ ω, Z j ω ^ 2 ∂μ = ∫ ω, V ω ∂μ := by
      rw [hV]
      unfold compensator
      rw [integral_finsetSum _ fun j _ => integrable_condExp]
      exact Finset.sum_congr rfl fun j _ => (integral_condExp (ℱ.le j)).symm
    rw [h4]
    exact integral_mono_ae (integrable_compensator N) hUi hVU
  have hU0 : 0 ≤ ∫ ω, U ω ∂μ := integral_nonneg_of_ae (by
    filter_upwards [hV0, hVU] with ω h1 h2 using h1.trans h2)
  rw [add_mul, ENNReal.ofReal_add (mul_nonneg hθ0 hU0) (mul_nonneg (sq_nonneg _) hU0)]
  exact add_le_add h1 h2

/-- **Oscillation of a bounded martingale over blocks.** Let `|Y j| ≤ b` be martingale differences
with conditional variances at most `v j`, a predictable sequence, and let `N 0 ≤ ⋯ ≤ N m` be bounded stopping times. The
probability that the partial sums move by `ε` or more within some block `[N r, N (r + 1)]` is at
most the probability that `v` has total above `M` or a block total above `θ`, plus
`C (θ + b²) M / ε⁴`. -/
theorem measure_exists_block_le (hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j))
    (hYb : ∀ᵐ ω ∂μ, ∀ j, |Y j ω| ≤ b) (hmd : ∀ j, μ[Y j | ℱ j] =ᵐ[μ] 0)
    (hvm : ∀ j, StronglyMeasurable[ℱ j] (v j))
    (hv : ∀ᵐ ω ∂μ, ∀ j, (μ[fun ω => Y j ω ^ 2 | ℱ j]) ω ≤ v j ω)
    {N : ℕ → Ω → ℕ} (hNm : ∀ r j, MeasurableSet[ℱ j] {ω | N r ω ≤ j})
    (hN : ∀ ω, Monotone fun r => N r ω) (m : ℕ) {B : ℕ} (hNB : ∀ ω, N m ω ≤ B) (hθ : 0 ≤ θ) (hM : 0 ≤ M) (hε : 0 < ε) :
    μ {ω | ∃ r < m, ∃ k, N r ω ≤ k ∧ k ≤ N (r + 1) ω ∧
        ε ≤ |∑ j ∈ Finset.range k, Y j ω - ∑ j ∈ Finset.range (N r ω), Y j ω|} ≤
      μ {ω | M < ∑ j ∈ Finset.range (N m ω), v j ω} +
      μ {ω | ∃ r < m, θ < ∑ j ∈ Finset.range (N (r + 1) ω), v j ω -
        ∑ j ∈ Finset.range (N r ω), v j ω} +
      rosenthalConst 4 * ENNReal.ofReal ((θ + b ^ 2) * M) / ENNReal.ofReal (ε ^ 4) := by
  classical
  set V : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, v j ω with hV
  have hVm : ∀ {k j}, k ≤ j + 1 → StronglyMeasurable[ℱ j] (V k) := fun h =>
    Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      (hvm i).mono (ℱ.mono (by have := Finset.mem_range.1 hi; omega))
  have hv0 : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ v j ω := by
    filter_upwards [hv, ae_condExp_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => Y j ω ^ 2)
      fun _ _ => sq_nonneg _] with ω h1 h2 j using (h2 j).trans (h1 j)
  -- the conditional variance after the time `N r`
  set G : ℕ → ℕ → Ω → ℝ := fun r k ω =>
    ∑ i ∈ Finset.range k, {ω | N r ω ≤ i}.indicator (v i) ω with hG
  have hGm : ∀ r j, StronglyMeasurable[ℱ j] (G r (j + 1)) := fun r j =>
    Finset.stronglyMeasurable_fun_sum _ fun i hi =>
      ((hvm i).indicator (hNm r i)).mono (ℱ.mono (by have := Finset.mem_range.1 hi; omega))
  have hGV : ∀ {r k ω}, N r ω ≤ k → G r k ω = V k ω - V (N r ω) ω := fun {r k ω} h => by
    simp only [hG, hV, indicator_apply, mem_ofPred_eq]
    rw [← Finset.sum_filter, ← Finset.sum_range_add_sum_Ico _ h, add_sub_cancel_left]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp [and_comm]
  set A : ℕ → ℕ → Set Ω := fun r j => ({ω | N r ω ≤ j} ∩ {ω | N (r + 1) ω ≤ j}ᶜ) ∩
    ({ω | V (j + 1) ω ≤ M} ∩ {ω | G r (j + 1) ω ≤ θ}) with hA
  have hAm : ∀ r j, MeasurableSet[ℱ j] (A r j) := fun r j =>
    ((hNm r j).inter (hNm (r + 1) j).compl).inter
      (((hVm le_rfl).measurable measurableSet_Iic).inter ((hGm r j).measurable measurableSet_Iic))
  have hAmem : ∀ {r j ω}, ω ∈ A r j → (N r ω ≤ j ∧ j < N (r + 1) ω) ∧ V (j + 1) ω ≤ M ∧
      G r (j + 1) ω ≤ θ := fun h => ⟨⟨h.1.1, not_le.1 h.1.2⟩, h.2.1, h.2.2⟩
  have hAin : ∀ {r j ω}, N r ω ≤ j → j < N (r + 1) ω → V (j + 1) ω ≤ M →
      V (j + 1) ω - V (N r ω) ω ≤ θ → ω ∈ A r j := fun h1 h2 h3 h4 =>
    ⟨⟨h1, not_le.2 h2⟩, h3, (hGV (h1.trans (Nat.le_succ _))).le.trans h4⟩
  -- the stopped conditional variance of one block, and of all blocks
  have hU : ∀ r, ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range B, (A r j).indicator (v j) ω ≤ θ := fun r => by
    filter_upwards [hv0] with ω h0
    set w : ℕ → ℝ := fun j => {ω | N r ω ≤ j}.indicator (v j) ω with hw
    have hw0 : ∀ j, 0 ≤ w j := fun j => indicator_apply_nonneg fun _ => h0 j
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_ite_succ_le hw0 hθ B)
    by_cases h : ω ∈ A r j
    · obtain ⟨⟨h1, -⟩, -, h2⟩ := hAmem h
      have h3 : ∑ i ∈ Finset.range (j + 1), w i ≤ θ := h2
      rw [indicator_of_mem h, ite_eq_left h3]
      exact (indicator_of_mem (s := {ω | N r ω ≤ j}) h1 (v j)).ge
    · rw [indicator_of_notMem h]
      split_ifs
      exacts [hw0 j, le_rfl]
  have hUM : ∀ᵐ ω ∂μ, ∑ r ∈ Finset.range m,
      ∑ j ∈ Finset.range B, (A r j).indicator (v j) ω ≤ M := by
    filter_upwards [hv0] with ω h0
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_ite_succ_le h0 hM B)
    by_cases h : ∃ r ∈ Finset.range m, ω ∈ A r j
    · obtain ⟨r, hr, h⟩ := h
      obtain ⟨⟨h1, h2⟩, h3, -⟩ := hAmem h
      rw [Finset.sum_eq_single_of_mem r hr fun r' _ hne => indicator_of_notMem (fun h' => ?_) _,
        indicator_of_mem h, ite_eq_left h3]
      obtain ⟨⟨h4, h5⟩, -⟩ := hAmem h'
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have := hN ω (Nat.succ_le_of_lt hlt); simp only [Nat.succ_eq_add_one] at this; omega
      · have := hN ω (Nat.succ_le_of_lt hlt); simp only [Nat.succ_eq_add_one] at this; omega
    · push Not at h
      rw [Finset.sum_eq_zero fun r hr => indicator_of_notMem (h r hr) _]
      split_ifs
      exacts [h0 j, le_rfl]
  -- inclusion
  set S : ℕ → Ω → ℝ≥0∞ := fun r ω =>
    ⨆ k ∈ Finset.range (B + 1), ‖∑ j ∈ Finset.range k, (A r j).indicator (Y j) ω‖ₑ with hS
  have hSm : ∀ r, Measurable (S r) := fun r =>
    Measurable.biSup _ (Finset.countable_toSet _) fun k _ =>
      (Finset.measurable_fun_sum _ fun j _ => (((hYm j).mono (ℱ.le _)).indicator
        (ℱ.le j _ (hAm r j))).measurable).eNorm
  have hincl : ∀ᵐ ω ∂μ, (∃ r < m, ∃ k, N r ω ≤ k ∧ k ≤ N (r + 1) ω ∧
      ε ≤ |∑ j ∈ Finset.range k, Y j ω - ∑ j ∈ Finset.range (N r ω), Y j ω|) →
      (M < V (N m ω) ω ∨ ∃ r < m, θ < V (N (r + 1) ω) ω - V (N r ω) ω) ∨
        ∃ r ∈ Finset.range m, ENNReal.ofReal (ε ^ 4) ≤ S r ω ^ (4 : ℝ) := by
    filter_upwards [hv0] with ω h0
    rintro ⟨r, hr, k, hk1, hk2, hk⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    refine absurd (h3 r (Finset.mem_range.2 hr)) (not_lt.2 ?_)
    have hVmono : Monotone fun k => V k ω := sum_range_mono_of_nonneg h0
    have hrm : N (r + 1) ω ≤ N m ω := hN ω hr
    have e : ∑ j ∈ Finset.range k, (A r j).indicator (Y j) ω =
        ∑ j ∈ Finset.range k, Y j ω - ∑ j ∈ Finset.range (N r ω), Y j ω := by
      rw [← Finset.sum_range_add_sum_Ico _ hk1, ← Finset.sum_range_add_sum_Ico _ hk1,
        add_sub_cancel_left, Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun h =>
          absurd (hAmem h).1.1 (not_le.2 (Finset.mem_range.1 hj))) _, zero_add]
      refine Finset.sum_congr rfl fun j hj => indicator_of_mem ?_ _
      obtain ⟨h4, h5⟩ := Finset.mem_Ico.1 hj
      have h6 : V (j + 1) ω ≤ V (N (r + 1) ω) ω := hVmono (h5.trans_le hk2)
      exact hAin h4 (h5.trans_le hk2) (h6.trans ((hVmono hrm).trans h1))
        (by linarith [h2 r hr])
    have h7 : ENNReal.ofReal ε ≤ S r ω := by
      refine le_trans ?_ (le_iSup₂ (f := fun k (_ : k ∈ Finset.range (B + 1)) =>
        ‖∑ j ∈ Finset.range k, (A r j).indicator (Y j) ω‖ₑ) k
        (Finset.mem_range.2 (Nat.lt_succ_of_le ((hk2.trans hrm).trans (hNB ω)))))
      rw [e, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hk
    calc ENNReal.ofReal (ε ^ 4) = ENNReal.ofReal ε ^ (4 : ℝ) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hε.le (by norm_num),
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ _ := ENNReal.rpow_le_rpow h7 (by norm_num)
  have hε4 : 0 < ε ^ 4 := by positivity
  have hsum : ∑ r ∈ Finset.range m, μ {ω | ENNReal.ofReal (ε ^ 4) ≤ S r ω ^ (4 : ℝ)} ≤
      rosenthalConst 4 * ENNReal.ofReal ((θ + b ^ 2) * M) / ENNReal.ofReal (ε ^ 4) := by
    have hI0 : ∀ r, 0 ≤ ∫ ω, ∑ j ∈ Finset.range B, (A r j).indicator (v j) ω ∂μ := fun r =>
      integral_nonneg_of_ae (by
        filter_upwards [hv0] with ω h0
        exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => h0 j) _ )
    have hUi : ∀ r, Integrable (fun ω => ∑ j ∈ Finset.range B, (A r j).indicator (v j) ω) μ :=
      fun r => Integrable.of_bound (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        ((hvm j).mono (ℱ.le j)).indicator (ℱ.le j _ (hAm r j))).aestronglyMeasurable θ (by
          filter_upwards [hv0, hU r] with ω h0 h1
          rwa [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ =>
            indicator_apply_nonneg fun _ => h0 j)])
    calc _ ≤ ∑ r ∈ Finset.range m, (rosenthalConst 4 * ENNReal.ofReal ((θ + b ^ 2) *
          ∫ ω, ∑ j ∈ Finset.range B, (A r j).indicator (v j) ω ∂μ)) / ENNReal.ofReal (ε ^ 4) := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine (meas_ge_le_lintegral_div ((hSm r).pow_const _).aemeasurable
            (ENNReal.ofReal_pos.2 hε4).ne' ENNReal.ofReal_ne_top).trans ?_
          exact ENNReal.div_le_div_right (lintegral_block_le hYm hYb hmd hvm hv (hAm r) _ (hU r)) _
      _ = rosenthalConst 4 * ENNReal.ofReal ((θ + b ^ 2) * ∑ r ∈ Finset.range m,
          ∫ ω, ∑ j ∈ Finset.range B, (A r j).indicator (v j) ω ∂μ) / ENNReal.ofReal (ε ^ 4) := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.mul_sum (Finset.range m) _ (θ + b ^ 2),
            ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (by positivity) (hI0 r)]
      _ ≤ _ := by
          gcongr
          rw [← integral_finsetSum _ fun r _ => hUi r]
          refine (integral_mono_ae (integrable_finsetSum _ fun r _ => hUi r)
            (integrable_const M) hUM).trans (by simp)
  refine le_trans (measure_mono_ae (t := ({ω | M < V (N m ω) ω} ∪
    {ω | ∃ r < m, θ < V (N (r + 1) ω) ω - V (N r ω) ω}) ∪
      ⋃ r ∈ Finset.range m, {ω | ENNReal.ofReal (ε ^ 4) ≤ S r ω ^ (4 : ℝ)}) ?_) ?_
  · filter_upwards [hincl] with ω h hω
    rcases h hω with h1 | ⟨r, hr, h1⟩
    · exact Or.inl h1
    · exact Or.inr (mem_biUnion hr h1)
  · exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _)
      ((measure_biUnion_finset_le _ _).trans hsum))

end Blocks

/-! ### Interpolated partial sums -/

section Polygon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The partial sums of `x 0, …, x (K - 1)`, interpolated linearly and evaluated at `u ∈ [0, K]`:
the sum of the first `⌊u⌋` terms and the fraction `u - ⌊u⌋` of the next one. -/
noncomputable def interpolatedSum (x : ℕ → E) (K : ℕ) (u : ℝ) : E :=
  ∑ j ∈ Finset.range K, max 0 (min 1 (u - j)) • x j

theorem continuous_interpolatedSum (x : ℕ → E) (K : ℕ) : Continuous (interpolatedSum x K) := by
  unfold interpolatedSum
  fun_prop

theorem interpolatedSum_eq (x : ℕ → E) {K : ℕ} {u : ℝ} (h0 : 0 ≤ u) (hK : u ≤ K) :
    interpolatedSum x K u = ∑ j ∈ Finset.range ⌊u⌋₊, x j +
      if ⌊u⌋₊ < K then (u - ⌊u⌋₊) • x ⌊u⌋₊ else 0 := by
  have h1 : ⌊u⌋₊ ≤ K := Nat.floor_le_of_le hK
  have h2 := Nat.floor_le h0
  have h3 := Nat.lt_floor_add_one u
  unfold interpolatedSum
  rw [← Finset.sum_range_add_sum_Ico _ h1]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    have h4 : (j : ℝ) + 1 ≤ ⌊u⌋₊ := by exact_mod_cast Finset.mem_range.1 hj
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, one_smul]
  · split_ifs with h
    · rw [Finset.sum_eq_sum_Ico_succ_bot h, min_eq_right (by linarith), max_eq_right (by linarith),
        Finset.sum_eq_zero, add_zero]
      intro j hj
      have h4 : (⌊u⌋₊ : ℝ) + 1 ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
      rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_smul]
    · rw [Finset.Ico_eq_empty (not_lt.2 (not_lt.1 h)), Finset.sum_empty]

theorem norm_interpolatedSum_sub_le {x : ℕ → E} {K : ℕ} {u ρ : ℝ} (h0 : 0 ≤ u) (hK : u ≤ K)
    (hρ : 0 ≤ ρ) (hx : ∀ j < K, ‖x j‖ ≤ ρ) :
    ‖interpolatedSum x K u - ∑ j ∈ Finset.range ⌊u⌋₊, x j‖ ≤ ρ := by
  rw [interpolatedSum_eq x h0 hK, add_sub_cancel_left]
  split_ifs with h
  · have h2 := Nat.floor_le h0
    have h3 := Nat.lt_floor_add_one u
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
    calc (u - ⌊u⌋₊) * ‖x ⌊u⌋₊‖ ≤ 1 * ρ :=
          mul_le_mul (by linarith) (hx _ h) (norm_nonneg _) zero_le_one
      _ = ρ := one_mul _
  · simpa using hρ

/-- The grid point `min (r / m) 1` of the unit interval. -/
noncomputable def gridPoint (m r : ℕ) : unitInterval :=
  projIcc 0 1 zero_le_one ((r : ℝ) / m)

theorem monotone_gridPoint (m : ℕ) : Monotone (gridPoint m) := fun a b h =>
  monotone_projIcc _ (by gcongr)

theorem gridPoint_le {m : ℕ} (hm : 0 < m) (t : unitInterval) : gridPoint m ⌊(t : ℝ) * m⌋₊ ≤ t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((⌊(t : ℝ) * m⌋₊ : ℝ)) / m ≤ t := by
    rw [div_le_iff₀ hm']
    exact Nat.floor_le (mul_nonneg t.2.1 hm'.le)
  calc _ ≤ projIcc 0 1 zero_le_one (t : ℝ) := monotone_projIcc _ h1
    _ = t := projIcc_val _ t

theorem le_gridPoint {m : ℕ} (hm : 0 < m) (t : unitInterval) :
    t ≤ gridPoint m (⌊(t : ℝ) * m⌋₊ + 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (t : ℝ) ≤ ((⌊(t : ℝ) * m⌋₊ + 1 : ℕ) : ℝ) / m := by
    rw [le_div_iff₀ hm']
    push_cast
    exact (Nat.lt_floor_add_one _).le
  calc t = projIcc 0 1 zero_le_one (t : ℝ) := (projIcc_val _ t).symm
    _ ≤ _ := monotone_projIcc _ h1

omit [NormedSpace ℝ E] in
/-- Small oscillations within grid blocks bound the modulus of continuity of the partial sums run by
an increasing clock. -/
theorem dist_partialSum_le {x : ℕ → E} {T : unitInterval → ℕ} (hT : Monotone T) {m : ℕ}
    (hm : 0 < m) {ρ : ℝ}
    (hb : ∀ r < m + 1, ∀ k, T (gridPoint m r) ≤ k → k ≤ T (gridPoint m (r + 1)) →
      ‖∑ j ∈ Finset.range k, x j - ∑ j ∈ Finset.range (T (gridPoint m r)), x j‖ ≤ ρ)
    {s t : unitInterval} (hst : dist s t < 1 / m) :
    dist (∑ j ∈ Finset.range (T s), x j) (∑ j ∈ Finset.range (T t), x j) ≤ 3 * ρ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  wlog hle : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this (by rwa [dist_comm]) (le_of_not_ge hle)
  set r : unitInterval → ℕ := fun t => ⌊(t : ℝ) * m⌋₊ with hr
  set P : ℕ → E := fun k => ∑ j ∈ Finset.range k, x j with hP
  have hrm : ∀ t, r t < m + 1 := fun t => by
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    nlinarith [t.2.2]
  have h2 : ∀ t, ‖P (T t) - P (T (gridPoint m (r t)))‖ ≤ ρ := fun t =>
    hb (r t) (hrm t) _ (hT (gridPoint_le hm t)) (hT (le_gridPoint hm t))
  have h3 : ‖P (T (gridPoint m (r t))) - P (T (gridPoint m (r s)))‖ ≤ ρ := by
    have hrs : r s ≤ r t := Nat.floor_mono (mul_le_mul_of_nonneg_right hle hm'.le)
    have hrt : r t ≤ r s + 1 := by
      refine Nat.lt_succ_iff.1 ((Nat.floor_lt (mul_nonneg t.2.1 hm'.le)).2 ?_)
      have h4 : (t : ℝ) - s < 1 / m := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hst
        exact (le_abs_self _).trans_lt hst
      rw [lt_div_iff₀ hm'] at h4
      have h5 := Nat.lt_floor_add_one ((s : ℝ) * m)
      push_cast
      change (t : ℝ) * m < (⌊(s : ℝ) * m⌋₊ : ℝ) + 1 + 1
      linarith
    exact hb (r s) (hrm s) _ (hT (monotone_gridPoint m hrs)) (hT (monotone_gridPoint m hrt))
  rw [dist_eq_norm]
  have e : P (T s) - P (T t) = (P (T s) - P (T (gridPoint m (r s)))) -
      (P (T (gridPoint m (r t))) - P (T (gridPoint m (r s)))) -
      (P (T t) - P (T (gridPoint m (r t)))) := by abel
  change ‖P (T s) - P (T t)‖ ≤ _
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  linarith [h2 s, h2 t, h3]

end Polygon

/-! ### Asymptotic equicontinuity -/

section Equicontinuity

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ} {X : ι → ℕ → Ω → ℝ}

/-- A process with continuous paths on `[0, 1]` has small increments over a fine grid, with high
probability. -/
theorem tendsto_measure_exists_grid {C : unitInterval → Ω → ℝ} (hCm : ∀ t, Measurable (C t))
    (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun m : ℕ => μ {ω | ∃ r < m + 1,
      θ ≤ |C (gridPoint m (r + 1)) ω - C (gridPoint m r) ω|}) atTop (𝓝 0) := by
  have hm : ∀ m : ℕ, MeasurableSet {ω | ∃ r < m + 1,
      θ ≤ |C (gridPoint m (r + 1)) ω - C (gridPoint m r) ω|} := fun m => by
    have : {ω | ∃ r < m + 1, θ ≤ |C (gridPoint m (r + 1)) ω - C (gridPoint m r) ω|} =
        ⋃ r ∈ Finset.range (m + 1),
          {ω | θ ≤ |C (gridPoint m (r + 1)) ω - C (gridPoint m r) ω|} := by
      ext ω; simp
    rw [this]
    refine Finset.measurableSet_biUnion _ fun r _ => ?_
    exact measurableSet_le measurable_const
      (continuous_abs.measurable.comp ((hCm _).sub (hCm _)))
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := μ) atTop
    (A := ∅) MeasurableSet.empty hm (by
      filter_upwards [hCc] with ω hω
      obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1
        (CompactSpace.uniformContinuous_of_continuous hω) θ hθ
      filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hδ]
        with m hm'
      refine iff_of_false ?_ (notMem_empty _)
      rintro ⟨r, -, hr⟩
      refine absurd (hu (a := gridPoint m (r + 1)) (b := gridPoint m r) ?_) (not_lt.2 ?_)
      · refine lt_of_le_of_lt ?_ hm'
        have h1 := (LipschitzWith.projIcc (zero_le_one (α := ℝ))).dist_le_mul
          (((r + 1 : ℕ) : ℝ) / m) ((r : ℝ) / m)
        refine h1.trans (le_of_eq ?_)
        rw [NNReal.coe_one, one_mul, Real.dist_eq, ← sub_div]
        push_cast
        rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
      · exact hr)
  simpa using h

omit [IsProbabilityMeasure μ] in
/-- The sum up to a random time, as a sum of indicators. -/
theorem sum_indicator_lt {M : Type*} [AddCommMonoid M] (f : ℕ → Ω → M) {T : Ω → ℕ} {k : ℕ} {ω : Ω}
    (h : T ω ≤ k) :
    ∑ j ∈ Finset.range k, {ω | j < T ω}.indicator (f j) ω = ∑ j ∈ Finset.range (T ω), f j ω := by
  classical
  simp only [indicator_apply, mem_ofPred_eq]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h' => ⟨h'.trans_le h, h'⟩⟩

omit [IsProbabilityMeasure μ] in
theorem measurableSet_lt_of_le {m : ℕ → MeasurableSpace Ω} {T : Ω → ℕ}
    (hT : ∀ j, MeasurableSet[m j] {ω | T ω ≤ j}) (j : ℕ) : MeasurableSet[m j] {ω | j < T ω} := by
  have e : {ω | j < T ω} = {ω | T ω ≤ j}ᶜ := by ext; simp
  rw [e]
  exact (hT j).compl

omit [IsProbabilityMeasure μ] in
/-- The compensator of a stopped sum. -/
theorem ae_compensator_indicator_lt {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ j, Integrable (Z j) μ) {T : Ω → ℕ} (hT : ∀ j, MeasurableSet[ℱ j] {ω | T ω ≤ j}) {k : ℕ}
    (hTk : ∀ ω, T ω ≤ k) : ∀ᵐ ω ∂μ, compensator (fun j => {ω | j < T ω}.indicator (Z j)) ℱ μ k ω =
      ∑ j ∈ Finset.range (T ω), (μ[Z j | ℱ j]) ω := by
  filter_upwards [ae_all_iff.2 fun j => condExp_indicator (hZ j) (measurableSet_lt_of_le hT j)]
    with ω h
  refine (Finset.sum_congr rfl fun j _ => h j).trans ?_
  exact sum_indicator_lt (fun j => μ[Z j | ℱ j]) (hTk ω)

/-- **Asymptotic equicontinuity of martingales run by random clocks.** Let `X n j` be integrable real
martingale differences that satisfy the conditional `L¹` Lindeberg condition, let `T n t ≤ K n` be
stopping times that increase with `t`, and let `∑_{j < T n t} X n j ^ 2 → C t` in probability for
every `t`, where the process `C` has continuous paths and may be random. Then the partial sums up to
`T n t` are asymptotically equicontinuous in probability. -/
theorem asympEquicontinuousInMeasure_sum_stopping
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {T : ι → unitInterval → Ω → ℕ} (hTm : ∀ n t j, MeasurableSet[ℱ n j] {ω | T n t ω ≤ j})
    (hT : ∀ n ω, Monotone fun t => T n t ω) (hTK : ∀ n ω, T n 1 ω ≤ K n)
    {C : unitInterval → Ω → ℝ} (hCm : ∀ t, Measurable (C t))
    (hCc : ∀ᵐ ω ∂μ, Continuous fun t => C t ω)
    (hC : ∀ t, TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (T n t ω), X n j ω ^ 2) l (C t)) :
    AsympEquicontinuousInMeasure μ
      (fun n ω t => ∑ j ∈ Finset.range (T n t ω), X n j ω) l := by
  intro ε hε η hη
  have hNK : ∀ n t ω, T n t ω ≤ K n := fun n t ω => (hT n ω t.2.2).trans (hTK n ω)
  set ρ : ℝ := ε / 6 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hη6 : 0 < η / 6 := ENNReal.div_pos hη.ne' (by norm_num)
  have hmax : ∀ ε > 0, Tendsto (fun n => μ.real {ω | ∃ j < K n, ε < ‖X n j ω‖}) l (𝓝 0) :=
    fun ε hε => hL.tendsto_max hX hε
  have hTs := hTm
  clear hTm
  -- conditional second moments of the truncated array
  let v : ℝ → ι → ℕ → Ω → ℝ := fun a n j => μ[fun ω => normTruncation a (X n j) ω ^ 2 | ℱ n j]
  have hTm : ∀ a n j, StronglyMeasurable[ℱ n (j + 1)] (normTruncation a (X n j)) := fun a n j =>
    stronglyMeasurable_normTruncation (hXm n j) a
  have hT2 : ∀ {a}, 0 ≤ a → ∀ n j, MemLp (normTruncation a (X n j)) 2 μ := fun ha n j =>
    MemLp.of_bound ((hTm _ n j).mono ((ℱ n).le _)).aestronglyMeasurable _
      (ae_of_all _ (norm_normTruncation_le ha _))
  have hv : ∀ {a}, 0 < a → ∀ t, TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (T n t ω), v a n j ω) l (C t) := fun {a} ha t => by
    set Z : ι → ℕ → Ω → ℝ := fun n j => {ω | j < T n t ω}.indicator (normTruncation a (X n j)) with hZ
    have hZ2 : ∀ n j, (fun ω => Z n j ω ^ 2) =
        {ω | j < T n t ω}.indicator fun ω => normTruncation a (X n j) ω ^ 2 := fun n j => by
      funext ω
      by_cases h : j < T n t ω <;> simp [hZ, indicator, h]
    have hZle : ∀ n j ω, ‖Z n j ω‖ ≤ ‖normTruncation a (X n j) ω‖ := fun n j ω =>
      norm_indicator_le_norm_self _ _
    have h0 := tendstoInMeasure_compensator_sq (Z := Z) (ℱ := ℱ) (K := K) (μ := μ) (l := l)
      (a := a) (Q := C t) (fun n j => (hTm a n j).indicator ((ℱ n).mono j.le_succ _
        (measurableSet_lt_of_le (hTs n t) j)))
      (fun n j ω => (hZle n j ω).trans (norm_normTruncation_le ha.le (X n j) ω)) (fun ε hε => ?_)
      (hCm t).aemeasurable ?_
    · refine h0.congr' (Eventually.of_forall fun n => ?_) (ae_of_all _ fun _ => rfl)
      have e : (fun j ω => Z n j ω ^ 2) =
          fun j => {ω | j < T n t ω}.indicator fun ω => normTruncation a (X n j) ω ^ 2 := funext (hZ2 n)
      rw [e]
      exact ae_compensator_indicator_lt (fun j => (hT2 ha.le n j).integrable_sq) (hTs n t) (hNK n t)
    · refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_) (hmax ε hε)
      rintro ω ⟨j, hj, h⟩
      exact ⟨j, hj, (h.trans_le (hZle n j ω)).trans_le (norm_normTruncation_le_norm a (X n j) ω)⟩
    · have h1 : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (T n t ω),
          (normTruncation a (X n j) ω ^ 2 - X n j ω ^ 2)) l 0 := by
        refine tendstoInMeasure_zero_of_eq_zero_off (hmax a ha) fun n ω hω => ?_
        refine Finset.sum_eq_zero fun j hj => ?_
        have h2 : ‖X n j ω‖ ≤ a := not_lt.1 fun h =>
          hω ⟨j, (Finset.mem_range.1 hj).trans_le (hNK n t ω), h⟩
        rw [normTruncation_of_le h2, sub_self]
      have h2 := h1.add (hC t)
      simp only [Finset.sum_sub_distrib, sub_add_cancel, Pi.zero_apply, zero_add] at h2
      refine h2.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
        (ae_of_all _ fun _ => rfl)
      change _ = ∑ j ∈ Finset.range (K n), Z n j ω ^ 2
      rw [← sum_indicator_lt (fun j ω => normTruncation a (X n j) ω ^ 2) (hNK n t ω)]
      exact Finset.sum_congr rfl fun j _ => (congrFun (hZ2 n j) ω).symm
  -- a bound for the total variance that does not depend on the truncation level
  have hη₁ : 0 < (min (η / 6) 1).toReal :=
    ENNReal.toReal_pos (lt_min hη6 one_pos).ne' (min_lt_of_right_lt ENNReal.one_lt_top).ne
  obtain ⟨M, hM, hMn⟩ := (hv one_pos 1).boundedAbove (hCm 1).aemeasurable _ hη₁
  have hvM : ∀ {a}, 0 < a → a ≤ 1 → ∀ᶠ n in l,
      μ {ω | M < ∑ j ∈ Finset.range (T n 1 ω), v a n j ω} ≤ η / 6 := fun {a} ha ha1 => by
    filter_upwards [hMn] with n hn
    have h1 : μ {ω | M < ∑ j ∈ Finset.range (T n 1 ω), v a n j ω} ≤
        μ {ω | M < ∑ j ∈ Finset.range (T n 1 ω), v 1 n j ω} := by
      refine measure_mono_ae ?_
      filter_upwards [ae_all_iff.2 fun k => ae_compensator_mono (μ := μ) (ℱ := ℱ n)
        (Z := fun j ω => normTruncation a (X n j) ω ^ 2) (Z' := fun j ω => normTruncation 1 (X n j) ω ^ 2)
        (fun j => (hT2 ha.le n j).integrable_sq) (fun j => (hT2 zero_le_one n j).integrable_sq)
        (fun j ω => by
          by_cases h : ‖X n j ω‖ ≤ a
          · rw [normTruncation_of_le h, normTruncation_of_le (h.trans ha1)]
          · have : normTruncation a (X n j) ω = 0 := indicator_of_notMem h _
            rw [this]
            simpa using sq_nonneg (normTruncation 1 (X n j) ω)) k] with ω h1 (h2 : M < _)
      exact h2.trans_le (h1 (T n 1 ω))
    refine h1.trans ?_
    rw [← ofReal_measureReal]
    refine (ENNReal.ofReal_le_ofReal hn).trans ?_
    rw [ENNReal.ofReal_toReal (min_lt_of_right_lt ENNReal.one_lt_top).ne]
    exact min_le_left _ _
  -- choice of the truncation level
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ : ∃ a : ℝ, (0 < a ∧ a ≤ 1) ∧
      rosenthalConst 4 * ENNReal.ofReal ((a ^ 2 + (2 * a) ^ 2) * M) /
        ENNReal.ofReal ((ρ / 2) ^ 4) ≤ η / 6 := by
    have h1 : Tendsto (fun a : ℝ => rosenthalConst 4 *
        ENNReal.ofReal ((a ^ 2 + (2 * a) ^ 2) * M) / ENNReal.ofReal ((ρ / 2) ^ 4)) (𝓝[>] 0)
        (𝓝 0) := by
      have h2 : Tendsto (fun a : ℝ => (a ^ 2 + (2 * a) ^ 2) * M) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous fun a : ℝ => (a ^ 2 + (2 * a) ^ 2) * M := by fun_prop
        simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
      have h3 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h2)
        (Or.inr (rosenthalConst_ne_top 4))) (b := ENNReal.ofReal ((ρ / 2) ^ 4))
          (Or.inr (ENNReal.ofReal_pos.2 (by positivity)).ne')
      simpa using h3
    have h2 : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ a ≤ 1 := by
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with a ha using ha
    obtain ⟨a, h3, h4⟩ := (h2.and (h1.eventually_lt_const hη6)).exists
    exact ⟨a, h3, h4.le⟩
  set θ : ℝ := a ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  -- choice of the grid
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℕ, 0 < m ∧ μ {ω | ∃ r < m + 1,
      θ / 2 ≤ |C (gridPoint m (r + 1)) ω - C (gridPoint m r) ω|} ≤ η / 6 := by
    obtain ⟨m, h1, h2⟩ := ((eventually_gt_atTop 0).and
      ((tendsto_measure_exists_grid hCm hCc (show 0 < θ / 2 by positivity)).eventually_lt_const
        hη6)).exists
    exact ⟨m, h1, h2.le⟩
  have hgrid : ∀ᶠ n in l, μ {ω | ∃ r < m + 1,
      θ / 2 ≤ |(∑ j ∈ Finset.range (T n (gridPoint m (r + 1)) ω), v a n j ω -
        ∑ j ∈ Finset.range (T n (gridPoint m r) ω), v a n j ω) -
          (C (gridPoint m (r + 1)) ω - C (gridPoint m r) ω)|} ≤ η / 6 := by
    have h0 := Finset.sum_const_zero (s := Finset.range (m + 1)) (M := ℝ≥0∞)
    have h1 : Tendsto (fun n => ∑ r ∈ Finset.range (m + 1), μ {ω |
        θ / 2 ≤ |(∑ j ∈ Finset.range (T n (gridPoint m (r + 1)) ω), v a n j ω -
          ∑ j ∈ Finset.range (T n (gridPoint m r) ω), v a n j ω) -
            (C (gridPoint m (r + 1)) ω - C (gridPoint m r) ω)|}) l
              (𝓝 (∑ _r ∈ Finset.range (m + 1), 0)) := by
      refine tendsto_finsetSum _ fun r _ => ?_
      have h2 := (hv ha0 (gridPoint m (r + 1))).sub (hv ha0 (gridPoint m r))
      rw [tendstoInMeasure_iff_norm] at h2
      exact h2 (θ / 2) (by positivity)
    rw [h0] at h1
    filter_upwards [h1.eventually_lt_const hη6] with n hn
    refine le_trans (le_trans (measure_mono ?_) (measure_biUnion_finset_le _ _)) hn.le
    rintro ω ⟨r, hr, h⟩
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hr)) h
  -- the centered truncated array
  let Y : ι → ℕ → Ω → ℝ := fun n j ω => normTruncation a (X n j) ω - (μ[normTruncation a (X n j) | ℱ n j]) ω
  have hTi : ∀ n j, Integrable (normTruncation a (X n j)) μ := fun n j =>
    (hT2 ha0.le n j).integrable one_le_two
  have hYm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (Y n j) := fun n j =>
    (hTm a n j).sub (stronglyMeasurable_condExp.mono ((ℱ n).mono j.le_succ))
  have hYb : ∀ n, ∀ᵐ ω ∂μ, ∀ j, |Y n j ω| ≤ 2 * a := fun n => ae_all_iff.2 fun j => by
    filter_upwards [ae_norm_condExp_le_of_abs_le (μ := μ) (m := ℱ n j)
      (norm_normTruncation_le ha0.le (X n j))] with ω h
    have h1 := norm_normTruncation_le ha0.le (X n j) ω
    rw [Real.norm_eq_abs] at h1
    exact (abs_sub _ _).trans (by linarith)
  have hYd : ∀ n j, μ[Y n j | ℱ n j] =ᵐ[μ] 0 := fun n j => by
    have h1 := condExp_sub (hTi n j) (integrable_condExp (μ := μ) (m := ℱ n j)
      (f := normTruncation a (X n j))) (ℱ n j)
    have h2 : μ[μ[normTruncation a (X n j) | ℱ n j] | ℱ n j] = μ[normTruncation a (X n j) | ℱ n j] :=
      condExp_of_stronglyMeasurable ((ℱ n).le j) stronglyMeasurable_condExp integrable_condExp
    rw [h2, sub_self] at h1
    exact h1
  have hYv : ∀ n, ∀ᵐ ω ∂μ, ∀ j, (μ[fun ω => Y n j ω ^ 2 | ℱ n j]) ω ≤ v a n j ω := fun n =>
    ae_all_iff.2 fun j => condVar_ae_le_condExp_sq ((ℱ n).le j) (hT2 ha0.le n j)
  -- what the truncation removes
  have hD : TendstoInMeasure μ (fun n ω => ∑ j ∈ Finset.range (K n), |X n j ω - Y n j ω|) l 0 := by
    have h1 := tendstoInMeasure_sum_of_compensator
      (fun n j => integrable_indicator_norm (hX n j) a)
      (fun n j ω => indicator_nonneg (fun ω _ => norm_nonneg _) ω) (hL a ha0)
    have h2 := h1.add (hL a ha0)
    simp only [Pi.zero_apply, add_zero] at h2
    refine tendstoInMeasure_zero_of_le h2 (Eventually.of_forall fun n => ?_)
    filter_upwards [ae_all_iff.2 fun j => ae_norm_condExp_normTruncation_le (hX n j) (hmd n j) a] with ω h
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    simp only [compensator]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have e : X n j ω - Y n j ω = {ω | a < ‖X n j ω‖}.indicator (X n j) ω +
        (μ[normTruncation a (X n j) | ℱ n j]) ω := by
      rw [← sub_normTruncation]
      simp only [Y, Pi.sub_apply]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) (h j))
    exact norm_indicator_eq_indicator_norm (X n j) ω
  rw [tendstoInMeasure_iff_norm] at hD
  have hD' := (hD (ρ / 4) (by positivity)).eventually_lt_const hη6
  refine ⟨1 / m, by positivity, ?_⟩
  filter_upwards [hD', hvM ha0 ha1, hgrid] with n hn2 hn3 hn4
  -- the martingale inequality for the centered truncated array
  have hblock := measure_exists_block_le (N := fun r => T n (gridPoint m r)) (hYm n) (hYb n)
    (hYd n) (fun j => stronglyMeasurable_condExp) (hYv n)
    (fun r => hTs n (gridPoint m r)) (fun ω r r' h => hT n ω (monotone_gridPoint m h)) (m + 1)
    (hNK n (gridPoint m (m + 1))) hθ0.le hM
    (show 0 < ρ / 2 by positivity)
  have hg1 : gridPoint m (m + 1) = 1 := by
    refine projIcc_of_right_le _ ?_
    rw [le_div_iff₀ (by exact_mod_cast hm0)]
    push_cast; linarith
  have hb2 : μ {ω | ∃ r < m + 1, θ < ∑ j ∈ Finset.range (T n (gridPoint m (r + 1)) ω), v a n j ω -
      ∑ j ∈ Finset.range (T n (gridPoint m r) ω), v a n j ω} ≤ η / 6 + η / 6 := by
    refine le_trans (le_trans (measure_mono ?_) (measure_union_le _ _)) (add_le_add hm hn4)
    rintro ω ⟨r, hr, h⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    have h1 := (abs_lt.1 (hcon.1 r hr)).2
    have h2 := (abs_lt.1 (hcon.2 r hr)).2
    linarith
  set B : Set Ω := {ω | ∃ r < m + 1, ∃ k, (T n (gridPoint m r) ω) ≤ k ∧
    k ≤ (T n (gridPoint m (r + 1)) ω) ∧ ρ / 2 ≤ |∑ j ∈ Finset.range k, Y n j ω -
      ∑ j ∈ Finset.range (T n (gridPoint m r) ω), Y n j ω|} with hB
  have hB5 : μ B ≤ η / 6 + (η / 6 + η / 6) + η / 6 := by
    refine hblock.trans (add_le_add (add_le_add ?_ hb2) ha)
    simp only [hg1]
    exact hn3
  have hsub : {ω | ∃ s t, dist s t < 1 / (m : ℝ) ∧
      ε ≤ dist (∑ j ∈ Finset.range (T n s ω), X n j ω) (∑ j ∈ Finset.range (T n t ω), X n j ω)} ⊆
      {ω | ρ / 4 ≤ ‖∑ j ∈ Finset.range (K n), |X n j ω - Y n j ω| - (0 : Ω → ℝ) ω‖} ∪ B := by
    rintro ω ⟨s, t, hst, h⟩
    by_contra hcon
    rw [mem_union, not_or] at hcon
    obtain ⟨h2, h3⟩ := hcon
    have h2' : ∑ j ∈ Finset.range (K n), |X n j ω - Y n j ω| < ρ / 4 := by
      have : ‖∑ j ∈ Finset.range (K n), |X n j ω - Y n j ω| - (0 : Ω → ℝ) ω‖ < ρ / 4 :=
        lt_of_not_ge h2
      rwa [Pi.zero_apply, sub_zero, Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at this
    have hpart : ∀ k ≤ K n, |∑ j ∈ Finset.range k, X n j ω - ∑ j ∈ Finset.range k, Y n j ω| <
        ρ / 4 := fun k hk => by
      rw [← Finset.sum_sub_distrib]
      refine ((Finset.abs_sum_le_sum_abs _ _).trans ?_).trans_lt h2'
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ => abs_nonneg _
    have h4 := dist_partialSum_le (x := fun j => X n j ω) (hT n ω) hm0 (ρ := ρ)
      (fun r hr k hk1 hk2 => by
        have h5 : |∑ j ∈ Finset.range k, Y n j ω -
            ∑ j ∈ Finset.range (T n (gridPoint m r) ω), Y n j ω| < ρ / 2 :=
          not_le.1 fun h => h3 ⟨r, hr, k, hk1, hk2, h⟩
        have h6 := abs_lt.1 (hpart k (hk2.trans (hNK n _ ω)))
        have h7 := abs_lt.1 (hpart _ (hNK n (gridPoint m r) ω))
        have h8 := abs_lt.1 h5
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]) hst
    have : 3 * ρ < ε := by rw [hρ]; linarith
    linarith
  calc _ ≤ η / 6 + (η / 6 + (η / 6 + η / 6) + η / 6) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hn2.le hB5))
    _ ≤ η / 6 + (η / 6 + (η / 6 + (η / 6 + η / 6) + η / 6)) := le_add_self
    _ = 6 * (η / 6) := by ring
    _ = η := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end Equicontinuity

/-! ### The functional central limit theorem -/

section Functional

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : Filter ι} {ℱ : ι → Filtration ℕ mΩ} {K : ι → ℕ}

omit [IsProbabilityMeasure μ] in
/-- Finitely many asymptotically equicontinuous families control any process whose increments they
dominate. -/
theorem AsympEquicontinuousInMeasure.of_dist_le_sum {T E J : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace E] [Fintype J] {Z : J → ι → Ω → T → ℝ} {X : ι → Ω → T → E}
    (h : ∀ i, AsympEquicontinuousInMeasure μ (Z i) l)
    (hX : ∀ n ω s t, dist (X n ω s) (X n ω t) ≤ ∑ i, dist (Z i n ω s) (Z i n ω t)) :
    AsympEquicontinuousInMeasure μ X l := by
  intro ε hε η hη
  set c : ℝ := Fintype.card J + 1 with hc
  have hc0 : 0 < c := by positivity
  have hη' : 0 < η / (Fintype.card J + 1 : ℕ) := ENNReal.div_pos hη.ne' (ENNReal.natCast_ne_top _)
  have h1 : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in l,
      μ {ω | ∃ s t, dist s t < δ ∧ ε / c ≤ dist (Z i n ω s) (Z i n ω t)} ≤
        η / (Fintype.card J + 1 : ℕ) := fun i => by
    obtain ⟨δ, hδ, h2⟩ := h i (ε / c) (by positivity) _ hη'
    filter_upwards [Ioc_mem_nhdsGT hδ] with δ' hδ'
    filter_upwards [h2] with n hn
    refine le_trans (measure_mono ?_) hn
    rintro ω ⟨s, t, hst, h3⟩
    exact ⟨s, t, hst.trans_le hδ'.2, h3⟩
  obtain ⟨δ, h2, hδ⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventually_all.2 h2] with n hn
  calc _ ≤ μ (⋃ i ∈ (Finset.univ : Finset J),
        {ω | ∃ s t, dist s t < δ ∧ ε / c ≤ dist (Z i n ω s) (Z i n ω t)}) := by
        refine measure_mono ?_
        rintro ω ⟨s, t, hst, h3⟩
        by_contra hcon
        simp only [mem_iUnion, Finset.mem_univ, exists_true_left, mem_ofPred_eq, not_exists,
          not_and, not_le] at hcon
        have h4 : ∑ i, dist (Z i n ω s) (Z i n ω t) ≤ ∑ _i : J, ε / c :=
          Finset.sum_le_sum fun i _ => (hcon i s t hst).le
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc] at h4
        have h5 : (Fintype.card J : ℝ) * ε / c < ε := by
          rw [div_lt_iff₀ hc0, hc]; nlinarith
        linarith [hX n ω s t]
    _ ≤ ∑ _i : J, η / (Fintype.card J + 1 : ℕ) :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => hn i)
    _ ≤ (Fintype.card J + 1 : ℕ) * (η / (Fintype.card J + 1 : ℕ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        gcongr
        exact Nat.le_succ _
    _ = η := ENNReal.mul_div_cancel (by simp) (ENNReal.natCast_ne_top _)

omit [IsProbabilityMeasure μ] in
/-- The conditional `L¹` Lindeberg condition passes to arrays that are dominated up to a
constant. -/
theorem CondLindebergL1.of_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {X : ι → ℕ → Ω → E} {Z : ι → ℕ → Ω → F} (h : CondLindebergL1 X ℱ K μ l)
    (hX : ∀ n j, Integrable (X n j) μ) (hZ : ∀ n j, Integrable (Z n j) μ) {c : ℝ} (hc : 0 < c)
    (hZX : ∀ n j ω, ‖Z n j ω‖ ≤ c * ‖X n j ω‖) : CondLindebergL1 Z ℱ K μ l := by
  intro ε hε
  have h1 := (h (ε / c) (by positivity)).const_mul c
  simp only [Pi.zero_apply, mul_zero] at h1
  refine tendstoInMeasure_zero_of_le h1 (Eventually.of_forall fun n => ?_)
  have h2 := ae_compensator_mono (μ := μ) (ℱ := ℱ n)
    (Z := fun j => {ω | ε < ‖Z n j ω‖}.indicator fun ω => ‖Z n j ω‖)
    (Z' := fun j => c • {ω | ε / c < ‖X n j ω‖}.indicator fun ω => ‖X n j ω‖)
    (fun j => integrable_indicator_norm (hZ n j) ε)
    (fun j => (integrable_indicator_norm (hX n j) _).smul c) (fun j ω => by
      by_cases h : ε < ‖Z n j ω‖
      · have h3 : ε / c < ‖X n j ω‖ := by
          rw [div_lt_iff₀ hc, mul_comm]; exact h.trans_le (hZX n j ω)
        simpa [indicator, h, h3] using hZX n j ω
      · have h4 : 0 ≤ {ω | ε / c < ‖X n j ω‖}.indicator (fun ω => ‖X n j ω‖) ω :=
          indicator_nonneg (fun _ _ => norm_nonneg _) ω
        simpa [indicator, h] using mul_nonneg hc.le h4) (K n)
  have h3 : ∀ᵐ ω ∂μ, ∀ j, (μ[c • {ω | ε / c < ‖X n j ω‖}.indicator fun ω => ‖X n j ω‖ | ℱ n j]) ω =
      c * (μ[{ω | ε / c < ‖X n j ω‖}.indicator fun ω => ‖X n j ω‖ | ℱ n j]) ω :=
    ae_all_iff.2 fun j => condExp_smul _ _ _
  filter_upwards [h2, h3, ae_compensator_nonneg (μ := μ) (ℱ := ℱ n)
    (Z := fun j => {ω | ε < ‖Z n j ω‖}.indicator fun ω => ‖Z n j ω‖)
    (fun j ω => indicator_nonneg (fun _ _ => norm_nonneg _) _) (K n)] with ω h4 h5 h6
  rw [Real.norm_of_nonneg h6]
  refine h4.trans (le_of_eq ?_)
  simp only [compensator, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => h5 j

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [mE : MeasurableSpace E] [BorelSpace E]

/-- The interpolated partial sums run by the clock `u`, as a continuous function on `[0, 1]`. -/
noncomputable def interpolatedProcess (x : ℕ → E) (K : ℕ) (u : C(unitInterval, ℝ)) :
    C(unitInterval, E) :=
  ⟨fun t => interpolatedSum x K (u t), (continuous_interpolatedSum x K).comp u.continuous⟩

theorem measurable_interpolatedProcess {X : ℕ → Ω → E} (hX : ∀ j, Measurable (X j)) (K : ℕ)
    (u : C(unitInterval, ℝ)) : Measurable fun ω => interpolatedProcess (fun j => X j ω) K u := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  let w : ℕ → E → C(unitInterval, E) := fun j x =>
    ⟨fun t => max 0 (min 1 (u t - j)) • x, by fun_prop⟩
  have hw : ∀ j, Continuous (w j) := fun j =>
    ContinuousMap.continuous_of_continuous_uncurry _ (by
      change Continuous fun p : E × unitInterval => max 0 (min 1 (u p.2 - j)) • p.1
      fun_prop)
  have e : (fun ω => interpolatedProcess (fun j => X j ω) K u) =
      fun ω => ∑ j ∈ Finset.range K, w j (X j ω) := by
    funext ω
    ext t
    simp [interpolatedProcess, interpolatedSum, w]
  rw [e]
  exact Finset.measurable_fun_sum _ fun j _ => (hw j).measurable.comp (hX j)

/-- The covariance form of a family of quadratic forms, by polarization. -/
noncomputable def polarization (Q : E → ℝ) (v w : E) : ℝ := (Q (v + w) - Q (v - w)) / 4

/-- Under the kernel `κ`, for almost every `ω`, the coordinate process on `C([0, 1], E)` is centered
Gaussian, and the covariance of `⟪x s, v⟫` and `⟪x t, w⟫` is that of the quadratic form
`Q (min s t) · ω`. This is the law of a Gaussian martingale with the variance process `Q · · ω`; for
real `E` it is the law of a Brownian motion run by the clock `Q · 1 ω`. -/
def IsGaussianMartingaleKernel {m₀ : MeasurableSpace Ω} (μ : Measure[mΩ] Ω)
    (κ : Kernel[m₀, ContinuousMap.measurableSpace] Ω C(unitInterval, E))
    (Q : unitInterval → E → Ω → ℝ) : Prop :=
  ∀ (N : Finset unitInterval) (v : N → E), ∀ᵐ ω ∂μ,
    ∫ x, Complex.exp ((∑ i : N, ⟪x i, v i⟫ : ℝ) * Complex.I) ∂(κ ω) =
      Complex.exp (-((∑ i : N, ∑ k : N, polarization (fun w => Q (min (i : unitInterval) k) w ω) (v i) (v k) : ℝ) :
        ℂ) / 2)

variable {X : ι → ℕ → Ω → E}

omit [IsProbabilityMeasure μ] in
/-- Asymptotic equicontinuity passes to processes that are uniformly close in probability. -/
theorem AsympEquicontinuousInMeasure.congr_of_dist {T E : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace E] {X X' : ι → Ω → T → E} (h : AsympEquicontinuousInMeasure μ X l)
    (hX : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ t, ε ≤ dist (X' n ω t) (X n ω t)}) l (𝓝 0)) :
    AsympEquicontinuousInMeasure μ X' l := by
  intro ε hε η hη
  obtain ⟨δ, hδ, h1⟩ := h (ε / 3) (by positivity) (η / 2) (ENNReal.half_pos hη.ne')
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, (hX (ε / 3) (by positivity)).eventually_lt_const (ENNReal.half_pos hη.ne')]
    with n h2 h3
  calc _ ≤ μ ({ω | ∃ s t, dist s t < δ ∧ ε / 3 ≤ dist (X n ω s) (X n ω t)} ∪
        {ω | ∃ t, ε / 3 ≤ dist (X' n ω t) (X n ω t)}) := by
        refine measure_mono ?_
        rintro ω ⟨s, t, hst, h4⟩
        by_contra hcon
        simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
        have h5 := dist_triangle4 (X' n ω s) (X n ω s) (X n ω t) (X' n ω t)
        rw [dist_comm (X n ω t)] at h5
        linarith [hcon.1 s t hst, hcon.2 s, hcon.2 t]
    _ ≤ η / 2 + η / 2 := (measure_union_le _ _).trans (add_le_add h2 h3.le)
    _ = η := ENNReal.add_halves η

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] mE in
private theorem norm_toLp_le {N : Type*} [Fintype N] (y : PiLp 2 fun _ : N => E) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hy : ∀ i, ‖y i‖ ≤ ρ) : ‖y‖ ≤ (Fintype.card N + 1) * ρ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i, ‖y i‖ ^ 2 ≤ ∑ _i : N, ρ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hy i) 2
    _ = Fintype.card N * ρ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((Fintype.card N + 1) * ρ) ^ 2 := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        have : (0 : ℝ) ≤ Fintype.card N := by positivity
        nlinarith

/-- Finite-dimensional convergence of the partial sums run by random clocks. -/
theorem stableTendsto_fidi_stopping [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {T : ι → unitInterval → Ω → ℕ} (hTm : ∀ n t j, MeasurableSet[ℱ n j] {ω | T n t ω ≤ j})
    (hT : ∀ n ω, Monotone fun t => T n t ω) (hTK : ∀ n ω, T n 1 ω ≤ K n)
    {Q : unitInterval → E → Ω → ℝ} (hQm : ∀ t v, StronglyMeasurable[limitSigmaAlgebra ℱ l] (Q t v))
    (hQ : ∀ t v, TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (T n t ω), ⟪X n j ω, v⟫ ^ 2) l (Q t v))
    {κ : Kernel[limitSigmaAlgebra ℱ l, ContinuousMap.measurableSpace] Ω C(unitInterval, E)}
    [IsMarkovKernel κ] (hκ : IsGaussianMartingaleKernel μ κ Q) (N : Finset unitInterval) :
    StableTendsto μ (fun n ω (i : N) => ∑ j ∈ Finset.range (T n i ω), X n j ω) l
      (κ.map fun (x : C(unitInterval, E)) (i : N) => x i) := by
  classical
  have hNK : ∀ n t ω, T n t ω ≤ K n := fun n t ω => (hT n ω t.2.2).trans (hTK n ω)
  have hTs : ∀ n t j, MeasurableSet[ℱ n j] {ω | j < T n t ω} := fun n t =>
    measurableSet_lt_of_le (hTm n t)
  let F := PiLp 2 fun _ : N => E
  let J : N → E →L[ℝ] F := fun i =>
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : N => E).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.single ℝ (fun _ : N => E) i)
  have hJ : ∀ i x k, J i x k = if k = i then x else 0 := fun i x k => by
    change Pi.single (M := fun _ : N => E) i x k = _
    simp [Pi.single_apply]
  let Z : ι → ℕ → Ω → F := fun n j ω => ∑ i : N, {ω | j < T n i ω}.indicator (fun ω => J i (X n j ω)) ω
  have hZa : ∀ n j ω (i : N), Z n j ω i = {ω | j < T n i ω}.indicator (X n j) ω := fun n j ω i => by
    simp only [Z]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · by_cases h : j < T n i ω <;> simp [indicator, h, hJ]
    · intro k _ hk
      by_cases h : j < T n k ω <;> simp [indicator, h, hJ, hk.symm]
    · simp
  have hJi : ∀ n j i, Integrable (fun ω => J i (X n j ω)) μ := fun n j i =>
    (J i).integrable_comp (hX n j)
  have hZi : ∀ n j, Integrable (Z n j) μ := fun n j => integrable_finsetSum _ fun i _ =>
    (hJi n j i).indicator ((ℱ n).le j _ (hTs n i j))
  have hev : Continuous fun (x : C(unitInterval, E)) (i : N) => x i :=
    continuous_pi fun i => continuous_eval_const (i : unitInterval)
  have hto : Continuous (WithLp.toLp 2 : (N → E) → F) := PiLp.continuous_toLp 2 _
  have hof : Continuous (WithLp.ofLp : F → N → E) := PiLp.continuous_ofLp 2 _
  let g : C(unitInterval, E) → F := fun x => WithLp.toLp 2 fun i : N => x i
  have hg : Continuous g := hto.comp hev
  have hMk : IsMarkovKernel (κ.map g) := Kernel.IsMarkovKernel.map _ hg.measurable
  -- the central limit theorem for the array of all increments
  have h1 : StableTendsto μ (fun n ω => ∑ j ∈ Finset.range (K n), Z n j ω) l (κ.map g) := by
    refine stableTendsto_of_condLindebergL1 (Q := fun w ω => ∑ i : N, ∑ k : N,
        polarization (fun v => Q (min (i : unitInterval) k) v ω) (w i) (w k))
      (fun n j => Finset.stronglyMeasurable_fun_sum _ fun i _ =>
        ((J i).continuous.comp_stronglyMeasurable (hXm n j)).indicator
          ((ℱ n).mono j.le_succ _ (hTs n i j))) hZi (fun n j => ?_)
      (hL.of_norm_le hX hZi (c := Fintype.card N + 1) (by positivity) fun n j ω =>
        norm_toLp_le _ (norm_nonneg _) fun i => ?_) (fun w => ?_) (fun w => ?_) fun w => ?_
    · have h2 : ∀ i : N, μ[{ω | j < T n i ω}.indicator (fun ω => J i (X n j ω)) | ℱ n j] =ᵐ[μ] 0 :=
          fun i => by
        filter_upwards [condExp_indicator (hJi n j i) (hTs n i j),
          (J i).comp_condExp_comm (m := ℱ n j) (hX n j), hmd n j] with ω h2 h3 h4
        have h5 : (μ[fun ω => J i (X n j ω) | ℱ n j]) ω = 0 := by
          change (μ[(J i) ∘ X n j | ℱ n j]) ω = 0
          rw [← h3, Function.comp_apply, h4]
          exact map_zero _
        rw [h2, indicator_apply, h5, ite_self]
        rfl
      have h3 := condExp_finsetSum (μ := μ) (s := (Finset.univ : Finset N))
        (f := fun i => {ω | j < T n i ω}.indicator fun ω => J i (X n j ω))
        (fun i _ => (hJi n j i).indicator ((ℱ n).le j _ (hTs n i j))) (ℱ n j)
      have e : Z n j = ∑ i : N, {ω | j < T n i ω}.indicator fun ω => J i (X n j ω) := by
        funext ω; simp [Z, Finset.sum_apply]
      change μ[Z n j | ℱ n j] =ᵐ[μ] 0
      rw [e]
      filter_upwards [h3, ae_all_iff.2 h2] with ω h3 h4
      rw [h3, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ => h4 i
    · rw [hZa]
      exact norm_indicator_le_norm_self _ _
    · refine Finset.stronglyMeasurable_fun_sum _ fun i _ =>
        Finset.stronglyMeasurable_fun_sum _ fun k _ => ?_
      simp only [polarization, div_eq_mul_inv]
      exact ((hQm _ _).sub (hQm _ _)).mul_const _
    · have h2 : TendstoInMeasure μ (fun n ω => ∑ i : N, ∑ k : N, (4 : ℝ)⁻¹ *
          (∑ j ∈ Finset.range (T n (min (i : unitInterval) k) ω), ⟪X n j ω, w i + w k⟫ ^ 2 -
            ∑ j ∈ Finset.range (T n (min (i : unitInterval) k) ω), ⟪X n j ω, w i - w k⟫ ^ 2)) l
          (fun ω => ∑ i : N, ∑ k : N, (4 : ℝ)⁻¹ *
            (Q (min (i : unitInterval) k) (w i + w k) ω -
              Q (min (i : unitInterval) k) (w i - w k) ω)) :=
        TendstoInMeasure.finsetSum _ fun i _ => TendstoInMeasure.finsetSum _ fun k _ =>
          ((hQ _ _).sub (hQ _ _)).const_mul _
      refine h2.congr' (Eventually.of_forall fun n => ae_of_all _ fun ω => ?_)
        (ae_of_all _ fun ω => ?_)
      · have h3 : ∀ j, ⟪Z n j ω, w⟫ ^ 2 = ∑ i : N, ∑ k : N,
            if j < (T n (min (i : unitInterval) k) ω) then
              (4 : ℝ)⁻¹ * (⟪X n j ω, w i + w k⟫ ^ 2 - ⟪X n j ω, w i - w k⟫ ^ 2) else 0 := fun j => by
          rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          have h4 : (j < (T n (min (i : unitInterval) k) ω)) ↔
              j < T n i ω ∧ j < T n k ω := by
            rw [(hT n ω).map_min, lt_min_iff]
          change ⟪Z n j ω i, w i⟫ * ⟪Z n j ω k, w k⟫ = _
          rw [hZa, hZa]
          simp only [indicator_apply, mem_ofPred_eq]
          by_cases h5 : j < T n i ω <;> by_cases h6 : j < T n k ω <;>
            simp only [h4, h5, h6, and_true, and_false, ite_true, ite_false, inner_zero_left,
              zero_mul, mul_zero, inner_add_right, inner_sub_right]
          ring
        symm
        refine (Finset.sum_congr rfl fun j _ => h3 j).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, ← Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
          Finset.mul_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨h.trans_le (hNK n _ ω), h⟩⟩
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [polarization]
        ring
    · filter_upwards [hκ N fun i => w i] with ω h2
      rw [Kernel.map_apply _ hg.measurable, charFun_apply,
        integral_map hg.measurable.aemeasurable (by fun_prop), ← h2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      rfl
  have h3 := h1.continuous_comp hof
  rw [← Kernel.map_comp_right _ hg.measurable hof.measurable] at h3
  have e : (fun n ω (i : N) => ∑ j ∈ Finset.range (T n i ω), X n j ω) =
      fun n ω => WithLp.ofLp (∑ j ∈ Finset.range (K n), Z n j ω) := by
    funext n ω i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [hZa]
    exact (sum_indicator_lt (fun j => X n j) (hNK n i ω)).symm
  rw [e]
  exact h3

/-- **Stable functional martingale central limit theorem with random clocks.** Let `X n j` be
integrable martingale differences with values in a finite-dimensional inner product space `E` that
satisfy the conditional `L¹` Lindeberg condition, and let `T n t ≤ K n` be stopping times that
increase with `t ∈ [0, 1]`. Suppose that `∑_{j < T n t} ⟪X n j, v⟫² → Q t v` in probability for all
`t` and `v`, where the variance process `Q` may be random and has continuous paths. Then every
continuous process that is uniformly close in probability to `t ↦ ∑_{j < T n t} X n j` converges in
`C([0, 1], E)`, stably relative to the limit σ-field, to the Gaussian martingale with variance
process `Q`.

The kernel `κ` of that Gaussian martingale is an argument. For real martingales
`MartingaleLimit.FunctionalBrownian` constructs it from a Brownian motion. For `E` of higher dimension
the library does not construct it. -/
theorem stableTendsto_of_stopping [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {T : ι → unitInterval → Ω → ℕ} (hTm : ∀ n t j, MeasurableSet[ℱ n j] {ω | T n t ω ≤ j})
    (hT : ∀ n ω, Monotone fun t => T n t ω) (hTK : ∀ n ω, T n 1 ω ≤ K n)
    {Q : unitInterval → E → Ω → ℝ} (hQm : ∀ t v, StronglyMeasurable[limitSigmaAlgebra ℱ l] (Q t v))
    (hQc : ∀ v, ∀ᵐ ω ∂μ, Continuous fun t => Q t v ω)
    (hQ : ∀ t v, TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range (T n t ω), ⟪X n j ω, v⟫ ^ 2) l (Q t v))
    {κ : Kernel[limitSigmaAlgebra ℱ l, ContinuousMap.measurableSpace] Ω C(unitInterval, E)}
    [IsMarkovKernel κ] (hκ : IsGaussianMartingaleKernel μ κ Q)
    {S : ι → Ω → C(unitInterval, E)} (hSm : ∀ n, AEMeasurable (S n) μ)
    (hS : ∀ ε > 0, Tendsto (fun n => μ {ω | ∃ t, ε ≤
      dist (S n ω t) (∑ j ∈ Finset.range (T n t ω), X n j ω)}) l (𝓝 0)) :
    StableTendsto μ S l κ := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  have hNK : ∀ n t ω, T n t ω ≤ K n := fun n t ω => (hT n ω t.2.2).trans (hTK n ω)
  have hXms : ∀ n j, Measurable (X n j) := fun n j => ((hXm n j).mono ((ℱ n).le _)).measurable
  have hPm : ∀ n t, Measurable fun ω => ∑ j ∈ Finset.range (T n t ω), X n j ω := fun n t => by
    simp_rw [← sum_indicator_lt (fun j => X n j) (hNK n t _)]
    exact Finset.measurable_fun_sum _ fun j _ =>
      (hXms n j).indicator ((ℱ n).le j _ (measurableSet_lt_of_le (hTm n t) j))
  refine stableTendsto_continuousMap limitSigmaAlgebra_le hSm (fun N => ?_) ?_
  · -- finite-dimensional convergence
    let F := PiLp 2 fun _ : N => E
    have hev : Continuous fun (x : C(unitInterval, E)) (i : N) => x i :=
      continuous_pi fun i => continuous_eval_const (i : unitInterval)
    have hto : Continuous (WithLp.toLp 2 : (N → E) → F) := PiLp.continuous_toLp 2 _
    have hof : Continuous (WithLp.ofLp : F → N → E) := PiLp.continuous_ofLp 2 _
    have h1 := (stableTendsto_fidi_stopping hXm hX hmd hL hTm hT hTK hQm hQ hκ N).continuous_comp hto
    have hMk : IsMarkovKernel (κ.map fun (x : C(unitInterval, E)) (i : N) => x i) :=
      Kernel.IsMarkovKernel.map _ hev.measurable
    have hMk' := Kernel.IsMarkovKernel.map
      (κ.map fun (x : C(unitInterval, E)) (i : N) => x i) hto.measurable
    have h2 : StableTendsto μ (fun n ω => (WithLp.toLp 2 fun i : N => S n ω i : F)) l
        ((κ.map fun (x : C(unitInterval, E)) (i : N) => x i).map (WithLp.toLp 2)) := by
      refine h1.congr_of_tendstoInMeasure_sub limitSigmaAlgebra_le (fun n => ?_) (fun n => ?_) ?_
      · exact (hto.measurable.comp (measurable_pi_iff.2 fun i => hPm n i)).aemeasurable
      · exact (hto.comp hev).measurable.comp_aemeasurable (hSm n)
      · rw [tendstoInMeasure_iff_norm]
        intro ε hε
        have hc : 0 < ε / (2 * (Fintype.card N + 1)) := by positivity
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hS _ hc)
          (fun _ => zero_le) fun n => measure_mono ?_
        intro ω (hω : ε ≤ ‖_ - (0 : F)‖)
        by_contra hcon
        simp only [mem_ofPred_eq, not_exists, not_le] at hcon
        rw [sub_zero] at hω
        have h3 := norm_toLp_le ((WithLp.toLp 2 fun i : N => S n ω i : F) -
          WithLp.toLp 2 fun i : N => ∑ j ∈ Finset.range (T n i ω), X n j ω) hc.le fun i => by
            have := (hcon i).le
            rwa [dist_eq_norm] at this
        have h4 : ((Fintype.card N : ℝ) + 1) * (ε / (2 * (Fintype.card N + 1))) = ε / 2 := by
          field_simp
        rw [h4] at h3
        linarith
    have h3 := h2.continuous_comp hof
    rw [← Kernel.map_comp_right _ hto.measurable hof.measurable] at h3
    have e : (WithLp.ofLp ∘ WithLp.toLp 2 : (N → E) → N → E) = id := rfl
    rwa [e, Kernel.map_id] at h3
  · -- asymptotic equicontinuity
    refine AsympEquicontinuousInMeasure.congr_of_dist
      (X := fun n ω t => ∑ j ∈ Finset.range (T n t ω), X n j ω) ?_ hS
    let b := stdOrthonormalBasis ℝ E
    refine AsympEquicontinuousInMeasure.of_dist_le_sum
      (Z := fun i n ω t => ∑ j ∈ Finset.range (T n t ω), ⟪X n j ω, b i⟫) (fun i => ?_)
      fun n ω s t => ?_
    · have hin : ∀ n j, Integrable (fun ω => ⟪X n j ω, b i⟫) μ := fun n j => (hX n j).inner_const _
      refine asympEquicontinuousInMeasure_sum_stopping (C := fun t => Q t (b i)) (ℱ := ℱ)
        (X := fun n j ω => ⟪X n j ω, b i⟫)
        (fun n j => (hXm n j).inner stronglyMeasurable_const) hin (fun n j => ?_)
        (hL.of_norm_le hX hin one_pos fun n j ω => ?_) hTm hT hTK
        (fun t => ((hQm t _).mono limitSigmaAlgebra_le).measurable) (hQc _) fun t => hQ t _
      · have h := (innerSL ℝ (b i)).comp_condExp_comm (m := ℱ n j) (hX n j)
        have e : (innerSL ℝ (b i)) ∘ X n j = fun ω => ⟪X n j ω, b i⟫ := by
          funext ω
          simp [real_inner_comm]
        rw [e] at h
        filter_upwards [h, hmd n j] with ω h1 h2
        rw [← h1, Function.comp_apply, h2]
        exact map_zero _
      · refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
        rw [b.norm_eq_one, mul_one, one_mul]
    · simp_rw [← sum_inner, Real.dist_eq, ← inner_sub_left]
      rw [dist_eq_norm]
      set y := ∑ j ∈ Finset.range (T n s ω), X n j ω - ∑ j ∈ Finset.range (T n t ω), X n j ω
      calc ‖y‖ = ‖∑ i, ⟪b i, y⟫ • b i‖ := by rw [b.sum_repr']
        _ ≤ ∑ i, ‖⟪b i, y⟫ • b i‖ := norm_sum_le _ _
        _ = ∑ i, |⟪y, b i⟫| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs, real_inner_comm]

/-- **Stable functional martingale central limit theorem.** Let `X n j` be integrable martingale
differences with values in a finite-dimensional inner product space `E` that satisfy the conditional
`L¹` Lindeberg condition, and let `u n : [0, 1] → [0, K n]` be continuous increasing clocks, such as
`u n t = K n * t`. Suppose that `∑_{j < ⌊u n t⌋} ⟪X n j, v⟫² → Q t v` in probability for all `t` and
`v`, where the variance process `Q` may be random and has continuous paths. Then the interpolated
partial sums converge in `C([0, 1], E)`, stably relative to the limit σ-field, to the Gaussian
martingale with variance process `Q`.

The kernel `κ` of that Gaussian martingale is an argument. For real martingales
`MartingaleLimit.FunctionalBrownian` constructs it from a Brownian motion. For `E` of higher dimension
the library does not construct it. -/
theorem stableTendsto_interpolatedProcess [l.IsCountablyGenerated]
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, Integrable (X n j) μ)
    (hmd : ∀ n j, μ[X n j | ℱ n j] =ᵐ[μ] 0) (hL : CondLindebergL1 X ℱ K μ l)
    {u : ι → C(unitInterval, ℝ)} (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0)
    (huK : ∀ n, u n 1 ≤ K n) {Q : unitInterval → E → Ω → ℝ}
    (hQm : ∀ t v, StronglyMeasurable[limitSigmaAlgebra ℱ l] (Q t v))
    (hQc : ∀ v, ∀ᵐ ω ∂μ, Continuous fun t => Q t v ω)
    (hQ : ∀ t v, TendstoInMeasure μ
      (fun n ω => ∑ j ∈ Finset.range ⌊u n t⌋₊, ⟪X n j ω, v⟫ ^ 2) l (Q t v))
    {κ : Kernel[limitSigmaAlgebra ℱ l, ContinuousMap.measurableSpace] Ω C(unitInterval, E)}
    [IsMarkovKernel κ] (hκ : IsGaussianMartingaleKernel μ κ Q) :
    StableTendsto μ (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l κ := by
  have hXms : ∀ n j, Measurable (X n j) := fun n j => ((hXm n j).mono ((ℱ n).le _)).measurable
  refine stableTendsto_of_stopping (T := fun n t _ => ⌊u n t⌋₊) hXm hX hmd hL
    (fun n t j => @MeasurableSet.const Ω (ℱ n j) _) (fun n _ s t h => Nat.floor_mono (hu n h))
    (fun n _ => Nat.floor_le_of_le (huK n)) hQm hQc hQ hκ
    (fun n => (measurable_interpolatedProcess (hXms n) _ _).aemeasurable) fun ε hε => ?_
  have h1 := (ENNReal.tendsto_toReal_zero_iff fun _ => measure_ne_top _ _).1
    (hL.tendsto_max hX (show 0 < ε / 2 by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => measure_mono ?_
  rintro ω ⟨t, ht⟩
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  have h2 := norm_interpolatedSum_sub_le (x := fun j => X n j ω) ((hu0 n).trans (hu n t.2.1))
    ((hu n t.2.2).trans (huK n)) (by positivity) hcon
  rw [dist_eq_norm] at ht
  exact absurd (ht.trans h2) (by linarith)

end Functional

end MartingaleLimit
