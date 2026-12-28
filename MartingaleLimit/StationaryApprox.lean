/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Stationary

/-!
# Martingale approximation of stationary sequences

Let `T` preserve the probability measure `μ`, let `F₀ ≤ T⁻¹ F₀`, and write
`S n = ∑_{j < n} f ∘ T^j`. If `f` is square-integrable and `F₀`-measurable and the condition of
Maxwell and Woodroofe (2000), "Central limit theorems for additive functionals of Markov chains",
*Annals of Probability* 28, holds,
`∑_n n ^ (-3 / 2) ‖E[S n | F₀]‖₂ < ∞`,
then there is a stationary sequence of square-integrable martingale differences `D ∘ T^j` with
`‖max_{k ≤ n} |S k - ∑_{j < k} D ∘ T^j|‖₂ = o(√n)`. Ergodicity is not assumed. The condition is also
the one of Peligrad and Utev (2005).

## Main definitions

* `IsMartingaleApprox`: `D` generates stationary martingale differences whose sums approximate
  those of `f`, uniformly over the partial sums and in `L²`.

## Main results

* `tendsto_eLpNorm_iSup_comp_iterate`: `‖max_{k ≤ n} |h ∘ T^k|‖₂ = o(√n)` for `h ∈ L²`.
* `eLpNorm_birkhoffSum_of_condExp_eq_zero`: `‖∑_{j < n} D ∘ T^j‖₂ = √n ‖D‖₂`.
* `maxwellWoodroofeNorm_ne_top`: the usual condition implies the dyadic one.
* `maxwellWoodroofeNorm_ne_top_of_condExp`: a sufficient condition on `‖E[f ∘ T^n | F₀]‖₂`.
* `exists_isMartingaleApprox_of_tendsto`: limits of martingale approximations.
* `exists_isMartingaleApprox`: the martingale approximation under the dyadic condition.
* `IsMartingaleApprox.tendsto_integral_sq`: `E[S n ^ 2] / n → E[D ^ 2]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

variable {Ω : Type*} {F₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {T : Ω → Ω}

/-- `D` is square-integrable and `T⁻¹ F₀`-measurable with `E[D | F₀] = 0`, and the partial sums of
`D ∘ T^j` approximate those of `f ∘ T^j`: the maximum of the first `n` differences is `o(√n)` in
`L²`. -/
structure IsMartingaleApprox (F₀ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (T : Ω → Ω) (f D : Ω → ℝ) : Prop where
  stronglyMeasurable : StronglyMeasurable[F₀.comap T] D
  memLp : MemLp D 2 μ
  condExp_eq_zero : μ[D | F₀] =ᵐ[μ] 0
  tendsto : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
    eLpNorm (maxNormBirkhoffSum T (f - D) n) 2 μ) atTop (𝓝 0)

theorem rpow_neg_half_mul_rpow_half {n : ℕ} (hn : n ≠ 0) :
    (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) = 1 := by
  rw [← ENNReal.rpow_add _ _ (by exact_mod_cast hn) (ENNReal.natCast_ne_top n)]
  simp

theorem tendsto_natCast_rpow_neg_half :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
  have h := (ENNReal.tendsto_rpow_at_top (y := 1 / 2) (by norm_num)).comp ENNReal.tendsto_nat_nhds_top
  have h1 := (continuous_inv.tendsto (∞ : ℝ≥0∞)).comp h
  simpa only [Function.comp_def, ENNReal.rpow_neg, ENNReal.inv_top] using h1

theorem eLpNorm_two_eq_integral {u : Ω → ℝ} (hu : MemLp u 2 μ) :
    eLpNorm u 2 μ = ENNReal.ofReal (∫ ω, u ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hu.integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by simp)]
  norm_num

section Negligible

variable [IsProbabilityMeasure μ]

/-- **The maximum of a stationary square-integrable sequence is of smaller order than `√n`.** -/
theorem tendsto_eLpNorm_iSup_comp_iterate (hT : MeasurePreserving T μ μ) {h : Ω → ℝ}
    (hh : MemLp h 2 μ) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
      eLpNorm (fun ω => ⨆ j ∈ Finset.range (n + 1), ‖h (T^[j] ω)‖ₑ) 2 μ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨M₀, hM⟩ := hh.eLpNorm_indicator_norm_ge_le hε4
  set M : ℝ≥0 := M₀.toNNReal with hM0
  set g : Ω → ℝ := {x | M₀ ≤ ‖h x‖₊}.indicator h with hg
  have hgm : AEStronglyMeasurable g μ :=
    hh.aestronglyMeasurable.indicator₀ (nullMeasurableSet_le aemeasurable_const
      hh.aestronglyMeasurable.norm.aemeasurable)
  have hpt : ∀ ω, ‖h ω‖ₑ ≤ M + ‖g ω‖ₑ := fun ω => by
    by_cases hω : M₀ ≤ ‖h ω‖₊
    · rw [hg, indicator_of_mem (by exact hω)]; exact le_add_self
    · refine le_trans (ENNReal.coe_le_coe.2 ?_) le_self_add
      exact NNReal.le_toNNReal_of_coe_le (not_le.1 hω).le
  have hmaxm : ∀ {u : Ω → ℝ}, AEStronglyMeasurable u μ → ∀ n : ℕ, AEStronglyMeasurable
      (fun ω => ⨆ j ∈ Finset.range (n + 1), ‖u (T^[j] ω)‖ₑ) μ := fun hu n =>
    (AEMeasurable.biSup _ (Finset.range (n + 1)).countable_toSet fun j _ =>
      (hu.comp_measurePreserving (hT.iterate j)).eNorm).aestronglyMeasurable
  have hb : ∀ n : ℕ, eLpNorm (fun ω => ⨆ j ∈ Finset.range (n + 1), ‖h (T^[j] ω)‖ₑ) 2 μ ≤
      M + ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / 2 : ℝ) * (ε / 4) := fun n => by
    refine (eLpNorm_mono_eNorm (g := (fun _ => (M : ℝ≥0∞)) + fun ω =>
      ⨆ j ∈ Finset.range (n + 1), ‖g (T^[j] ω)‖ₑ) (hmaxm hh.aestronglyMeasurable n)
        fun ω => iSup₂_le fun j hj => ?_).trans
      ((eLpNorm_add_le one_le_two).trans (add_le_add ?_ ?_))
    · refine (hpt _).trans (add_le_add le_rfl ?_)
      exact le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range (n + 1)) => ‖g (T^[j] ω)‖ₑ) j hj le_rfl
    · rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero μ)]
      simp
    · exact eLpNorm_iSup_range_le (fun j => hgm.comp_measurePreserving (hT.iterate j))
        (fun j => (eLpNorm_comp_measurePreserving hgm (hT.iterate j)).trans_le hM) (n + 1)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * M) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const tendsto_natCast_rpow_neg_half
      (Or.inr (ENNReal.coe_ne_top (r := M)))
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim (ε / 2) (ENNReal.half_pos hε.ne'),
    eventually_ge_atTop 1] with n hn hn1
  have h2 : ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 2 * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    have h4 : ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (((2 : ℕ) : ℝ≥0∞) ^ (2 : ℝ) * n) ^ (1 / 2 : ℝ) := by
      refine ENNReal.rpow_le_rpow ?_ (by positivity)
      rw [ENNReal.rpow_ofNat]
      exact_mod_cast (by omega : n + 1 ≤ 2 ^ 2 * n)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, Nat.cast_ofNat] at h4
  calc _ ≤ (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (M + 2 * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * (ε / 4)) := by
        gcongr
        exact (hb n).trans (by gcongr)
    _ = (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * M +
          ((n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) * (2 * (ε / 4)) := by ring
    _ ≤ ε / 2 + ε / 2 := by
        rw [rpow_neg_half_mul_rpow_half (by omega), one_mul]
        refine add_le_add hn (le_of_eq ?_)
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, mul_comm 2 ε, mul_assoc]
        congr 1
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ = ε := ENNReal.add_halves ε

/-- **Orthogonality of martingale differences**: `‖∑_{j < n} D ∘ T^j‖₂ = √n ‖D‖₂`. -/
theorem eLpNorm_birkhoffSum_of_condExp_eq_zero (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {d : Ω → ℝ} (hdm : StronglyMeasurable[F₀.comap T] d) (hd : MemLp d 2 μ)
    (hd0 : μ[d | F₀] =ᵐ[μ] 0) (n : ℕ) :
    eLpNorm (birkhoffSum T d n) 2 μ = (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm d 2 μ := by
  have hS := fun k => memLp_birkhoffSum hT hd k
  have key : ∀ k : ℕ, ∫ ω, birkhoffSum T d k ω ^ 2 ∂μ = k * ∫ ω, d ω ^ 2 ∂μ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have hdk : MemLp (d ∘ T^[k]) 2 μ := hd.comp_measurePreserving (hT.iterate k)
      have hle : F₀.comap T^[k] ≤ mΩ := (comapIterateFiltration hm hT.measurable hF).le k
      have hSm : StronglyMeasurable[F₀.comap T^[k]] (birkhoffSum T d k) := by
        rw [birkhoffSum_eq_sum]
        refine Finset.stronglyMeasurable_sum _ fun j hj => ?_
        have h1 : StronglyMeasurable[(F₀.comap T).comap T^[j]] (d ∘ T^[j]) :=
          hdm.comp_measurable (comap_measurable _)
        rw [MeasurableSpace.comap_comp, ← Function.iterate_succ'] at h1
        exact h1.mono (comap_iterate_mono hF (Finset.mem_range.1 hj))
      have hmul : Integrable (birkhoffSum T d k * d ∘ T^[k]) μ := (hS k).integrable_mul hdk
      have hcross : ∫ ω, birkhoffSum T d k ω * d (T^[k] ω) ∂μ = 0 := by
        have h1 := condExp_mul_of_stronglyMeasurable_left hSm hmul (hdk.integrable one_le_two)
        have h2 : μ[d ∘ T^[k] | F₀.comap T^[k]] =ᵐ[μ] 0 :=
          (condExp_comp_comap (hT.iterate k) hm (hd.integrable one_le_two)).trans
            ((hT.iterate k).quasiMeasurePreserving.ae_eq_comp hd0)
        rw [show (fun ω => birkhoffSum T d k ω * d (T^[k] ω)) = birkhoffSum T d k * d ∘ T^[k] from rfl,
          ← integral_condExp hle, integral_congr_ae (h1.trans (h2.mono fun ω hω => by
            rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero] : _ =ᵐ[μ] fun _ => (0 : ℝ)))]
        simp
      have hsq : ∫ ω, d (T^[k] ω) ^ 2 ∂μ = ∫ ω, d ω ^ 2 ∂μ := by
        have := (hT.iterate k).map_eq
        conv_rhs => rw [← this]
        rw [integral_map (hT.iterate k).aemeasurable (by
          rw [this]; exact hd.integrable_sq.aestronglyMeasurable)]
      have hc2 : Integrable (fun ω => 2 * (birkhoffSum T d k ω * d (T^[k] ω))) μ := hmul.const_mul 2
      have hd2 : Integrable (fun ω => d (T^[k] ω) ^ 2) μ := hdk.integrable_sq
      have e : ∀ ω, birkhoffSum T d (k + 1) ω ^ 2 = birkhoffSum T d k ω ^ 2 +
          2 * (birkhoffSum T d k ω * d (T^[k] ω)) + d (T^[k] ω) ^ 2 := fun ω => by
        rw [birkhoffSum_succ_apply]; ring
      have hc1 : Integrable (fun ω => birkhoffSum T d k ω ^ 2) μ := (hS k).integrable_sq
      have hc3 : Integrable (fun ω => birkhoffSum T d k ω ^ 2 +
        2 * (birkhoffSum T d k ω * d (T^[k] ω))) μ := hc1.add hc2
      simp_rw [e]
      rw [integral_add hc3 hd2, integral_add hc1 hc2, ih, hsq, integral_const_mul, hcross]
      push_cast; ring
  rw [eLpNorm_two_eq_integral (hS n), eLpNorm_two_eq_integral hd, key, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

end Negligible

section Approx

variable [IsProbabilityMeasure μ]

/-- Conditioning the summand on `F₀` does not change the conditional mean of the sum. -/
theorem condExp_birkhoffSum_condExp (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {g : Ω → ℝ} (hg : Integrable g μ) (k : ℕ) :
    μ[birkhoffSum T (μ[g | F₀]) k | F₀] =ᵐ[μ] μ[birkhoffSum T g k | F₀] := by
  have hd : Integrable (g - μ[g | F₀]) μ := hg.sub integrable_condExp
  have hd0 : μ[g - μ[g | F₀] | F₀] =ᵐ[μ] 0 := by
    refine (condExp_sub hg integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  have h1 : birkhoffSum T g k = birkhoffSum T (μ[g | F₀]) k + birkhoffSum T (g - μ[g | F₀]) k := by
    rw [← birkhoffSum_add_fun, add_sub_cancel]
  rw [h1]
  refine EventuallyEq.symm ((condExp_add (integrable_birkhoffSum hT integrable_condExp k)
    (integrable_birkhoffSum hT hd k) _).trans ?_)
  filter_upwards [condExp_birkhoffSum_eq_zero hT hm hF hd hd0 k] with ω hω
  rw [Pi.add_apply, hω, Pi.zero_apply, add_zero]

theorem eLpNorm_condExp_birkhoffSum_le (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {g : Ω → ℝ} (hg : Integrable g μ) (k : ℕ) :
    eLpNorm (μ[birkhoffSum T g k | F₀]) 2 μ ≤ k * eLpNorm (μ[g | F₀]) 2 μ := by
  rw [birkhoffSum_eq_sum]
  have hi : ∀ j, Integrable (g ∘ T^[j]) μ := fun j => (hT.iterate j).integrable_comp_of_integrable hg
  rw [eLpNorm_congr_ae (condExp_finsetSum (fun j _ => hi j) _)]
  refine (eLpNorm_sum_le one_le_two).trans ?_
  refine (Finset.sum_le_sum fun j _ => eLpNorm_condExp_comp_iterate_le hT hm hF hg j).trans_eq ?_
  simp

omit [IsProbabilityMeasure μ] mΩ in
theorem birkhoffSum_comp_comm (T : Ω → Ω) (f : Ω → ℝ) (k m : ℕ) :
    birkhoffSum T (birkhoffSum T f m ∘ T) k = birkhoffSum T (birkhoffSum T f k ∘ T) m := by
  ext ω
  simp only [birkhoffSum, Function.comp_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Function.iterate_succ_apply' T, ← Function.iterate_succ_apply' T,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply]
  congr 2
  omega

/-- The remainder `E[S m ∘ T | F₀] / m` of the martingale approximation of order `m`. -/
noncomputable def approxRemainder (F₀ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (T : Ω → Ω) (f : Ω → ℝ) (m : ℕ) : Ω → ℝ :=
  (m : ℝ)⁻¹ • μ[birkhoffSum T f m ∘ T | F₀]

/-- The potential `m⁻¹ ∑_{i = 1}^m E[S i | F₀]` of the martingale approximation of order `m`. -/
noncomputable def approxPotential (F₀ : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    (T : Ω → Ω) (f : Ω → ℝ) (m : ℕ) : Ω → ℝ :=
  (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ[birkhoffSum T f (i + 1) | F₀]

omit [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_approxRemainder (f : Ω → ℝ) (m : ℕ) :
    StronglyMeasurable[F₀] (approxRemainder F₀ μ T f m) := stronglyMeasurable_condExp.const_smul _

omit [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_approxPotential (f : Ω → ℝ) (m : ℕ) :
    StronglyMeasurable[F₀] (approxPotential F₀ μ T f m) :=
  (Finset.stronglyMeasurable_sum _ fun _ _ => stronglyMeasurable_condExp).const_smul _

omit [IsProbabilityMeasure μ] in
theorem memLp_approxRemainder (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : MemLp f 2 μ) (m : ℕ) :
    MemLp (approxRemainder F₀ μ T f m) 2 μ :=
  (((memLp_birkhoffSum hT hf m).comp_measurePreserving hT).condExp one_le_two).const_smul _

omit [IsProbabilityMeasure μ] in
theorem memLp_approxPotential (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} (hf : MemLp f 2 μ) (m : ℕ) :
    MemLp (approxPotential F₀ μ T f m) 2 μ :=
  (memLp_finsetSum' _ fun i _ => (memLp_birkhoffSum hT hf (i + 1)).condExp one_le_two).const_smul _

/-- The conditional means of the partial sums of the remainder are bounded in two ways. -/
theorem eLpNorm_condExp_birkhoffSum_approxRemainder_le (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : MemLp f 2 μ) {m : ℕ} (hm0 : m ≠ 0) (k : ℕ) :
    eLpNorm (μ[birkhoffSum T (approxRemainder F₀ μ T f m) k | F₀]) 2 μ ≤
      min ((m : ℝ≥0∞)⁻¹ * (k * eLpNorm (μ[birkhoffSum T f m | F₀]) 2 μ))
        (eLpNorm (μ[birkhoffSum T f k | F₀]) 2 μ) := by
  have hfi := hf.integrable one_le_two
  have hS : ∀ n, Integrable (birkhoffSum T f n ∘ T) μ := fun n =>
    hT.integrable_comp_of_integrable (integrable_birkhoffSum hT hfi n)
  have h1 : ∀ n, eLpNorm (μ[birkhoffSum T f n ∘ T | F₀]) 2 μ ≤ eLpNorm (μ[birkhoffSum T f n | F₀]) 2 μ :=
    fun n => eLpNorm_condExp_comp_iterate_le hT hm hF (integrable_birkhoffSum hT hfi n) 1
  have h2 : eLpNorm (μ[birkhoffSum T (approxRemainder F₀ μ T f m) k | F₀]) 2 μ =
      (m : ℝ≥0∞)⁻¹ * eLpNorm (μ[birkhoffSum T (birkhoffSum T f m ∘ T) k | F₀]) 2 μ := by
    have e : birkhoffSum T (approxRemainder F₀ μ T f m) k =
        (m : ℝ)⁻¹ • birkhoffSum T (μ[birkhoffSum T f m ∘ T | F₀]) k := by
      ext ω
      simp [birkhoffSum, approxRemainder, Finset.mul_sum]
    rw [e, eLpNorm_congr_ae ((condExp_smul _ _ _).trans
      ((condExp_birkhoffSum_condExp hT hm hF (hS m) k).const_smul _)), eLpNorm_const_smul]
    congr 1
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  rw [h2]
  refine le_min ?_ ?_
  · gcongr
    exact (eLpNorm_condExp_birkhoffSum_le hT hm hF (hS m) k).trans (by gcongr; exact h1 m)
  · rw [birkhoffSum_comp_comm]
    calc _ ≤ (m : ℝ≥0∞)⁻¹ * (m * eLpNorm (μ[birkhoffSum T f k | F₀]) 2 μ) := by
          gcongr
          exact (eLpNorm_condExp_birkhoffSum_le hT hm hF (hS k) m).trans (by gcongr; exact h1 k)
      _ = _ := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hm0) (ENNReal.natCast_ne_top m),
            one_mul]

/-- **The remainder of the martingale approximation is negligible** in the Maxwell–Woodroofe
seminorm. -/
theorem tendsto_maxwellWoodroofeNorm_approxRemainder (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : MemLp f 2 μ) (hΛ : maxwellWoodroofeNorm F₀ μ T f ≠ ∞) :
    Tendsto (fun s : ℕ => maxwellWoodroofeNorm F₀ μ T (approxRemainder F₀ μ T f (2 ^ s))) atTop (𝓝 0) := by
  set a : ℕ → ℝ≥0∞ := fun j =>
    (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * eLpNorm (μ[birkhoffSum T f (2 ^ j) | F₀]) 2 μ with ha
  have ha0 : Tendsto a atTop (𝓝 0) := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hΛ
  have hbd := fun s k => eLpNorm_condExp_birkhoffSum_approxRemainder_le hT hm hF hf
    (pow_ne_zero s two_ne_zero) k
  have h : Tendsto (fun s : ℕ => ∫⁻ j : ℕ, (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * eLpNorm
      (μ[birkhoffSum T (approxRemainder F₀ μ T f (2 ^ s)) (2 ^ j) | F₀]) 2 μ ∂Measure.count) atTop
      (𝓝 (∫⁻ _ : ℕ, 0 ∂Measure.count)) := by
    refine tendsto_lintegral_of_dominated_convergence a (fun _ => measurable_of_countable _)
      (fun s => ae_of_all _ fun j => ?_) (by rwa [lintegral_count]) (ae_of_all _ fun j => ?_)
    · exact mul_le_mul_right ((hbd s _).trans (min_le_right _ _)) _
    · have h1 : Tendsto (fun s => (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * 2 ^ j * a s) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul ha0 (Or.inr (ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_ne_zero two_ne_zero ENNReal.ofNat_ne_top)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
        fun s => ?_
      refine (mul_le_mul_right ((hbd s _).trans (min_le_left _ _)) _).trans ?_
      rw [ha, mul_assoc]
      refine mul_le_mul_right ?_ _
      have h2 : (((2 ^ s : ℕ) : ℝ≥0∞))⁻¹ ≤ (2 : ℝ≥0∞) ^ (-(s : ℝ) / 2) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg]
        refine ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_
        have : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        linarith
      push_cast at h2 ⊢
      rw [mul_left_comm]
      gcongr
  simpa [lintegral_count, maxwellWoodroofeNorm] using h

/-- The decomposition `f = h - E[h ∘ T | F₀] + r` with the potential `h` and the remainder `r`. -/
theorem ae_eq_approxPotential_sub_add (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    {f : Ω → ℝ} (hfm : StronglyMeasurable[F₀] f) (hf : MemLp f 2 μ) (hF : F₀ ≤ F₀.comap T)
    {m : ℕ} (hm0 : m ≠ 0) :
    f =ᵐ[μ] approxPotential F₀ μ T f m - μ[approxPotential F₀ μ T f m ∘ T | F₀] +
      approxRemainder F₀ μ T f m := by
  have hfi := hf.integrable one_le_two
  have hSi : ∀ n, Integrable (birkhoffSum T f n) μ := fun n => integrable_birkhoffSum hT hfi n
  have hSTi : ∀ n, Integrable (birkhoffSum T f n ∘ T) μ := fun n =>
    hT.integrable_comp_of_integrable (hSi n)
  have hci : ∀ n, Integrable (μ[birkhoffSum T f n | F₀] ∘ T) μ := fun n =>
    hT.integrable_comp_of_integrable integrable_condExp
  -- `E[S n ∘ T | F₀] = E[S (n + 1) | F₀] - f`
  have h1 : ∀ n, μ[birkhoffSum T f n ∘ T | F₀] =ᵐ[μ] μ[birkhoffSum T f (n + 1) | F₀] - f := fun n => by
    have e : birkhoffSum T f n ∘ T = birkhoffSum T f (n + 1) - f := by
      ext ω
      rw [Pi.sub_apply, birkhoffSum_succ_apply', add_sub_cancel_left]; rfl
    rw [e]
    refine (condExp_sub (hSi _) hfi _).trans ?_
    rw [condExp_of_stronglyMeasurable hm hfm hfi]
  have h2 : ∀ n, μ[μ[birkhoffSum T f n | F₀] ∘ T | F₀] =ᵐ[μ] μ[birkhoffSum T f n ∘ T | F₀] := fun n =>
    (condExp_comp_iterate hT hm hF (hSi n) 1).symm
  have h3 : μ[approxPotential F₀ μ T f m ∘ T | F₀] =ᵐ[μ]
      (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ[μ[birkhoffSum T f (i + 1) | F₀] ∘ T | F₀] := by
    have e : approxPotential F₀ μ T f m ∘ T =
        (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, μ[birkhoffSum T f (i + 1) | F₀] ∘ T := by
      ext ω
      simp [approxPotential, Finset.sum_apply]
    rw [e]
    exact (condExp_smul _ _ _).trans ((condExp_finsetSum (fun i _ => hci (i + 1)) _).const_smul _)
  have h4 : μ[birkhoffSum T f 1 | F₀] = f := by
    rw [birkhoffSum_one, condExp_of_stronglyMeasurable hm hfm hfi]
  filter_upwards [h3, ae_all_iff.2 h1, ae_all_iff.2 h2] with ω h3 h1 h2
  have h5 : ∑ i ∈ Finset.range m, (μ[birkhoffSum T f (i + 1) | F₀] ω - f ω -
      (μ[birkhoffSum T f (i + 1 + 1) | F₀] ω - f ω)) = f ω - μ[birkhoffSum T f (m + 1) | F₀] ω := by
    have := Finset.sum_range_sub' (fun i => μ[birkhoffSum T f (i + 1) | F₀] ω - f ω) m
    rw [this, zero_add, h4]; ring
  have h6 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  rw [Pi.add_apply, Pi.sub_apply, h3]
  simp only [approxPotential, approxRemainder, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, h2, h1,
    smul_eq_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h7 : ∑ i ∈ Finset.range m, (μ[birkhoffSum T f (i + 1) | F₀] ω -
      (μ[birkhoffSum T f (i + 1 + 1) | F₀] ω - f ω)) =
      m * f ω + (f ω - μ[birkhoffSum T f (m + 1) | F₀] ω) := by
    rw [← h5, ← nsmul_eq_mul, ← Finset.card_range m, ← Finset.sum_const, Finset.card_range,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h7]
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- `μ`-almost everywhere equal functions have almost everywhere equal maxima of partial sums. -/
theorem maxNormBirkhoffSum_congr_ae (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ} (h : f =ᵐ[μ] g) (n : ℕ) :
    maxNormBirkhoffSum T f n =ᵐ[μ] maxNormBirkhoffSum T g n := by
  filter_upwards [ae_all_iff.2 fun j => (hT.iterate j).quasiMeasurePreserving.ae_eq_comp h] with ω hω
  have h1 : ∀ k, birkhoffSum T f k ω = birkhoffSum T g k ω := fun k =>
    Finset.sum_congr rfl fun j _ => hω j
  simp only [maxNormBirkhoffSum, h1]

omit [IsProbabilityMeasure μ] in
theorem eLpNorm_maxNormBirkhoffSum_add_le (hT : MeasurePreserving T μ μ) {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (n : ℕ) :
    eLpNorm (maxNormBirkhoffSum T (f + g) n) 2 μ ≤
      eLpNorm (maxNormBirkhoffSum T f n) 2 μ + eLpNorm (maxNormBirkhoffSum T g n) 2 μ :=
  (eLpNorm_mono_eNorm (g := maxNormBirkhoffSum T f n + maxNormBirkhoffSum T g n)
    (aemeasurable_maxNormBirkhoffSum hT (hf.add hg) n).aestronglyMeasurable
    fun ω => maxNormBirkhoffSum_add_le T f g n ω).trans (eLpNorm_add_le one_le_two)

theorem maxNormBirkhoffSum_neg (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) : maxNormBirkhoffSum T (-f) n = maxNormBirkhoffSum T f n := by
  ext ω
  simp [maxNormBirkhoffSum, birkhoffSum]

omit [IsProbabilityMeasure μ] in
theorem eLpNorm_birkhoffSum_le_maxNormBirkhoffSum (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    eLpNorm (birkhoffSum T f n) 2 μ ≤ eLpNorm (maxNormBirkhoffSum T f n) 2 μ := by
  refine eLpNorm_mono_eNorm ?_ fun ω => le_maxNormBirkhoffSum le_rfl ω
  rw [birkhoffSum_eq_sum]
  exact Finset.aestronglyMeasurable_sum _ fun j _ => hf.comp_measurePreserving (hT.iterate j)

/-- Limits of martingale approximations, for a general size `N n g` of the first `n` partial sums of
`g ∘ T^j`, such as the maximum or the last one. -/
private theorem exists_approx_of_tendsto {N : ℕ → (Ω → ℝ) → ℝ≥0∞}
    (hNadd : ∀ n {u v : Ω → ℝ}, AEStronglyMeasurable u μ → AEStronglyMeasurable v μ →
      N n (u + v) ≤ N n u + N n v) (hNneg : ∀ n u, N n (-u) = N n u)
    (hNS : ∀ n {u : Ω → ℝ}, AEStronglyMeasurable u μ → eLpNorm (birkhoffSum T u n) 2 μ ≤ N n u)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hND : ∀ n {d : Ω → ℝ}, StronglyMeasurable[F₀.comap T] d → MemLp d 2 μ →
      μ[d | F₀] =ᵐ[μ] 0 → N n d ≤ C * ((n : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm d 2 μ))
    (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {D : ℕ → Ω → ℝ}
    (hDm : ∀ s, StronglyMeasurable[F₀.comap T] (D s)) (hD : ∀ s, MemLp (D s) 2 μ)
    (hD0 : ∀ s, μ[D s | F₀] =ᵐ[μ] 0) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ s, ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
      N n (f - D s) ≤ δ s) :
    ∃ D', StronglyMeasurable[F₀.comap T] D' ∧ MemLp D' 2 μ ∧ μ[D' | F₀] =ᵐ[μ] 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * N n (f - D')) atTop (𝓝 0) := by
  have hF1 : F₀.comap T ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hT.measurable.comap_le
  have hdd0 : ∀ {u v : Ω → ℝ}, MemLp u 2 μ → MemLp v 2 μ → μ[u | F₀] =ᵐ[μ] 0 → μ[v | F₀] =ᵐ[μ] 0 →
      μ[u - v | F₀] =ᵐ[μ] 0 := fun hu hv hu0 hv0 => by
    refine (condExp_sub (hu.integrable one_le_two) (hv.integrable one_le_two) _).trans ?_
    filter_upwards [hu0, hv0] with ω h1 h2
    simp [h1, h2]
  have hcau : ∀ s t, eLpNorm (D s - D t) 2 μ ≤ δ s + δ t := fun s t => by
    obtain ⟨n, hs, ht, hn⟩ := ((h s).and ((h t).and (eventually_ge_atTop 1))).exists
    have h1 := eLpNorm_birkhoffSum_of_condExp_eq_zero hT hm hF ((hDm s).sub (hDm t))
      ((hD s).sub (hD t)) (hdd0 (hD s) (hD t) (hD0 s) (hD0 t)) n
    have h2 : eLpNorm (birkhoffSum T (D s - D t) n) 2 μ ≤
        N n (f - D s) + N n (f - D t) := by
      refine (hNS n ((hD s).sub (hD t)).aestronglyMeasurable).trans ?_
      rw [show D s - D t = -(f - D s) + (f - D t) by abel]
      refine (hNadd n (hf.sub (hD s).aestronglyMeasurable).neg
        (hf.sub (hD t).aestronglyMeasurable)).trans_eq ?_
      rw [hNneg]
    calc eLpNorm (D s - D t) 2 μ
        = (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T (D s - D t) n) 2 μ := by
          rw [h1, ← mul_assoc, rpow_neg_half_mul_rpow_half (by omega), one_mul]
      _ ≤ _ := by
          refine (mul_le_mul_right h2 _).trans ?_
          rw [mul_add]
          exact add_le_add hs ht
  let F : ℕ → Lp ℝ 2 μ := fun s => (hD s).toLp
  have hFc : CauchySeq F := by
    rw [Lp.cauchySeq_Lp_iff_cauchySeq_eLpNorm]
    have h1 : Tendsto (fun p : ℕ × ℕ => δ p.1 + δ p.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (hδ.comp tendsto_fst).add (hδ.comp tendsto_snd)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun p => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) (hcau p.1 p.2)
    exact (hD p.1).coeFn_toLp.sub (hD p.2).coeFn_toLp
  obtain ⟨G₀, hG⟩ := cauchySeq_tendsto_of_complete hFc
  let G : Ω → ℝ := G₀
  have hG2 : MemLp G 2 μ := Lp.memLp G₀
  have hG1 : Tendsto (fun s => eLpNorm (D s - G) 2 μ) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hG).congr fun s => ?_
    exact eLpNorm_congr_ae ((hD s).coeFn_toLp.sub EventuallyEq.rfl)
  set D' := μ[G | F₀.comap T] with hD'
  have hD'2 : MemLp D' 2 μ := hG2.condExp one_le_two
  have hlim : Tendsto (fun s => eLpNorm (D s - D') 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG1 (fun _ => zero_le)
      fun s => ?_
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_condExp_le_eLpNorm (m := F₀.comap T) (D s - G) one_le_two)
    refine EventuallyEq.symm ((condExp_sub ((hD s).integrable one_le_two)
      (hG2.integrable one_le_two) _).trans ?_)
    rw [condExp_of_stronglyMeasurable hF1 (hDm s) ((hD s).integrable one_le_two)]
  have hD'0 : μ[D' | F₀] =ᵐ[μ] 0 := by
    have h1 : eLpNorm (μ[D' | F₀]) 2 μ ≤ 0 := by
      refine ge_of_tendsto' hlim fun s => ?_
      refine le_trans (le_of_eq ?_) (eLpNorm_condExp_le_eLpNorm (m := F₀) (D s - D') one_le_two)
      rw [eLpNorm_congr_ae (condExp_sub ((hD s).integrable one_le_two)
        (hD'2.integrable one_le_two) _), ← eLpNorm_neg]
      refine eLpNorm_congr_ae ?_
      filter_upwards [hD0 s] with ω hω
      simp [hω]
    exact (eLpNorm_eq_zero_iff two_ne_zero).1
      (le_antisymm h1 zero_le)
  refine ⟨D', stronglyMeasurable_condExp, hD'2, hD'0, ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  have h2 : Tendsto (fun s => δ s + C * eLpNorm (D s - D') 2 μ) atTop (𝓝 0) := by
    simpa using hδ.add (ENNReal.Tendsto.const_mul hlim (Or.inr hC))
  obtain ⟨s, hs⟩ := (ENNReal.tendsto_nhds_zero.1 h2 ε hε).exists
  filter_upwards [h s, eventually_ge_atTop 1] with n hn hn1
  refine le_trans ?_ hs
  have h3 := hNadd n (hf.sub (hD s).aestronglyMeasurable)
    ((hD s).sub hD'2).aestronglyMeasurable
  rw [sub_add_sub_cancel] at h3
  refine (mul_le_mul_right h3 _).trans ?_
  rw [mul_add]
  refine add_le_add hn ((mul_le_mul_right (hND n ((hDm s).sub stronglyMeasurable_condExp)
    ((hD s).sub hD'2) (hdd0 (hD s) hD'2 (hD0 s) hD'0)) _).trans_eq ?_)
  rw [mul_left_comm, ← mul_assoc ((n : ℝ≥0∞) ^ (-(1 / 2) : ℝ)),
    rpow_neg_half_mul_rpow_half (by omega), one_mul]

/-- **Limits of martingale approximations.** If stationary martingale differences `D s` approximate
`f` up to errors `δ s`, and `δ s → 0`, then `f` has a martingale approximation. -/
theorem exists_isMartingaleApprox_of_tendsto (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {D : ℕ → Ω → ℝ}
    (hDm : ∀ s, StronglyMeasurable[F₀.comap T] (D s)) (hD : ∀ s, MemLp (D s) 2 μ)
    (hD0 : ∀ s, μ[D s | F₀] =ᵐ[μ] 0) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ s, ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
      eLpNorm (maxNormBirkhoffSum T (f - D s) n) 2 μ ≤ δ s) :
    ∃ D', IsMartingaleApprox F₀ μ T f D' := by
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_approx_of_tendsto (N := fun n g => eLpNorm (maxNormBirkhoffSum T g n) 2 μ)
    (fun n _ _ hu hv => eLpNorm_maxNormBirkhoffSum_add_le hT hu hv n) (fun n u => by rw [maxNormBirkhoffSum_neg])
    (fun n _ hu => eLpNorm_birkhoffSum_le_maxNormBirkhoffSum hT hu n) maximalL2Const_ne_top
    (fun n _ hdm hd hd0 => eLpNorm_maxNormBirkhoffSum_le_of_condExp_eq_zero hT hm hF hdm hd hd0 n) hT hm hF hf
    hDm hD hD0 hδ h
  exact ⟨D', h1, h2, h3, h4⟩

omit [IsProbabilityMeasure μ] in
theorem aestronglyMeasurable_birkhoffSum (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) : AEStronglyMeasurable (birkhoffSum T f n) μ := by
  rw [birkhoffSum_eq_sum]
  exact Finset.aestronglyMeasurable_sum _ fun j _ => hf.comp_measurePreserving (hT.iterate j)

/-- **Gordin's approximation.** If the partial sums of stationary martingale differences `D s`
approximate those of `f` in `L²` up to `δ s √n` for large `n`, and `δ s → 0`, then there are stationary
martingale differences `D'` with `‖S n (f - D')‖₂ = o(√n)`. The maximum of the partial sums is not
involved. Compare Hall and Heyde (1980), Theorem 5.1. -/
theorem exists_tendsto_eLpNorm_birkhoffSum_sub (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ) {D : ℕ → Ω → ℝ}
    (hDm : ∀ s, StronglyMeasurable[F₀.comap T] (D s)) (hD : ∀ s, MemLp (D s) 2 μ)
    (hD0 : ∀ s, μ[D s | F₀] =ᵐ[μ] 0) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ s, ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
      eLpNorm (birkhoffSum T (f - D s) n) 2 μ ≤ δ s) :
    ∃ D', StronglyMeasurable[F₀.comap T] D' ∧ MemLp D' 2 μ ∧ μ[D' | F₀] =ᵐ[μ] 0 ∧
      Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T (f - D') n) 2 μ)
        atTop (𝓝 0) :=
  exists_approx_of_tendsto (N := fun n g => eLpNorm (birkhoffSum T g n) 2 μ) (C := 1)
    (fun n u v hu hv => by
      rw [birkhoffSum_add_fun]; exact eLpNorm_add_le one_le_two)
    (fun n u => by rw [birkhoffSum_neg, Pi.neg_apply, eLpNorm_neg]) (fun n _ _ => le_rfl) ENNReal.one_ne_top
    (fun n _ hdm hd hd0 => by
      rw [one_mul]; exact (eLpNorm_birkhoffSum_of_condExp_eq_zero hT hm hF hdm hd hd0 n).le)
    hT hm hF hf hDm hD hD0 hδ h

/-- The partial sums of a coboundary `h - h ∘ T` telescope. -/
theorem maxNormBirkhoffSum_sub_comp_le (T : Ω → Ω) (h : Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxNormBirkhoffSum T (h - h ∘ T) n ω ≤ 2 * ⨆ j ∈ Finset.range (n + 1), ‖h (T^[j] ω)‖ₑ := by
  have h1 : ∀ k, birkhoffSum T (h - h ∘ T) k ω = h ω - h (T^[k] ω) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [birkhoffSum_succ_apply, ih, Function.iterate_succ_apply']
      simp
  have h2 : ∀ k ≤ n, ‖h (T^[k] ω)‖ₑ ≤ ⨆ j ∈ Finset.range (n + 1), ‖h (T^[j] ω)‖ₑ := fun k hk =>
    le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range (n + 1)) => ‖h (T^[j] ω)‖ₑ) k
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) le_rfl
  refine maxNormBirkhoffSum_le fun k hk => ?_
  rw [h1, two_mul]
  exact eNorm_sub_le.trans (add_le_add (h2 0 (Nat.zero_le n)) (h2 k hk))

/-- **Martingale approximation under the Maxwell–Woodroofe condition.** If `f` is square-integrable
and `F₀`-measurable and the dyadic Maxwell–Woodroofe seminorm is finite, then there are stationary
martingale differences `D ∘ T^j` with `‖max_{k ≤ n} |∑_{j < k} (f - D) ∘ T^j|‖₂ = o(√n)`. -/
theorem exists_isMartingaleApprox (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hfm : StronglyMeasurable[F₀] f) (hf : MemLp f 2 μ)
    (hΛ : maxwellWoodroofeNorm F₀ μ T f ≠ ∞) : ∃ D, IsMartingaleApprox F₀ μ T f D := by
  set h : ℕ → Ω → ℝ := fun s => approxPotential F₀ μ T f (2 ^ s) with hh
  set r : ℕ → Ω → ℝ := fun s => approxRemainder F₀ μ T f (2 ^ s) with hr
  have hh2 : ∀ s, MemLp (h s) 2 μ := fun s => memLp_approxPotential hT hf _
  have hhT : ∀ s, MemLp (h s ∘ T) 2 μ := fun s => (hh2 s).comp_measurePreserving hT
  have hr2 : ∀ s, MemLp (r s) 2 μ := fun s => memLp_approxRemainder hT hf _
  have hδ : Tendsto (fun s => (2 : ℝ≥0∞)⁻¹ ^ s + maxwellWoodroofeConst * maxwellWoodroofeNorm F₀ μ T (r s))
      atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).add
      (ENNReal.Tendsto.const_mul (tendsto_maxwellWoodroofeNorm_approxRemainder hT hm hF hf hΛ)
        (Or.inr maxwellWoodroofeConst_ne_top))
  refine exists_isMartingaleApprox_of_tendsto hT hm hF hf.aestronglyMeasurable
    (D := fun s => h s ∘ T - μ[h s ∘ T | F₀]) (fun s => ?_) (fun s => ?_) (fun s => ?_) hδ fun s => ?_
  · exact ((stronglyMeasurable_approxPotential f _).comp_measurable (comap_measurable T)).sub
      (stronglyMeasurable_condExp.mono hF)
  · exact (hhT s).sub ((hhT s).condExp one_le_two)
  · refine (condExp_sub ((hhT s).integrable one_le_two) integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  · have h1 : f - (h s ∘ T - μ[h s ∘ T | F₀]) =ᵐ[μ] (h s - h s ∘ T) + r s := by
      filter_upwards [ae_eq_approxPotential_sub_add hT hm hfm hf hF (pow_ne_zero s two_ne_zero)]
        with ω hω
      simp only [Pi.add_apply, Pi.sub_apply] at hω ⊢
      rw [hω]; ring
    have h2 := ENNReal.Tendsto.const_mul (a := 2) (tendsto_eLpNorm_iSup_comp_iterate hT (hh2 s))
      (Or.inr ENNReal.ofNat_ne_top)
    rw [mul_zero] at h2
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 ((2 : ℝ≥0∞)⁻¹ ^ s) (by
      exact pos_iff_ne_zero.2 (pow_ne_zero _ (by simp))), eventually_ge_atTop 1] with n hn hn1
    rw [eLpNorm_congr_ae (maxNormBirkhoffSum_congr_ae hT h1 n)]
    refine (mul_le_mul_right (eLpNorm_maxNormBirkhoffSum_add_le hT ((hh2 s).sub (hhT s)).aestronglyMeasurable
      (hr2 s).aestronglyMeasurable n) _).trans ?_
    rw [mul_add]
    refine add_le_add (le_trans ?_ hn) ?_
    · rw [mul_left_comm]
      refine mul_le_mul_right ?_ _
      refine (eLpNorm_mono_eNorm (g := (fun ω => ⨆ j ∈ Finset.range (n + 1), ‖h s (T^[j] ω)‖ₑ) +
        fun ω => ⨆ j ∈ Finset.range (n + 1), ‖h s (T^[j] ω)‖ₑ) (aemeasurable_maxNormBirkhoffSum hT
        ((hh2 s).sub (hhT s)).aestronglyMeasurable n).aestronglyMeasurable fun ω =>
          (maxNormBirkhoffSum_sub_comp_le T (h s) n ω).trans_eq (two_mul _)).trans ?_
      exact (eLpNorm_add_le one_le_two).trans_eq (two_mul _).symm
    · refine (mul_le_mul_right (eLpNorm_maxNormBirkhoffSum_le hT hm hF
        (stronglyMeasurable_approxRemainder f _) (hr2 s) n) _).trans_eq ?_
      rw [mul_left_comm, ← mul_assoc ((n : ℝ≥0∞) ^ (-(1 / 2) : ℝ)),
        rpow_neg_half_mul_rpow_half (by omega), one_mul]

/-- **Variance of the partial sums**: `‖S n‖₂ / √n → ‖D‖₂` for a martingale approximation `D`. -/
theorem IsMartingaleApprox.tendsto_eLpNorm_birkhoffSum (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f D : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : IsMartingaleApprox F₀ μ T f D) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T f n) 2 μ) atTop
      (𝓝 (eLpNorm D 2 μ)) := by
  have hfD := hf.sub h.memLp.aestronglyMeasurable
  have h1 : ∀ n : ℕ, 1 ≤ n → (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T D n) 2 μ =
      eLpNorm D 2 μ := fun n hn => by
    rw [eLpNorm_birkhoffSum_of_condExp_eq_zero hT hm hF h.stronglyMeasurable h.memLp h.condExp_eq_zero,
      ← mul_assoc, rpow_neg_half_mul_rpow_half (by omega), one_mul]
  have h2 : ∀ n, birkhoffSum T f n = birkhoffSum T (f - D) n + birkhoffSum T D n := fun n => by
    rw [← birkhoffSum_add_fun, sub_add_cancel]
  have h3 := fun n => eLpNorm_birkhoffSum_le_maxNormBirkhoffSum hT hfD n
  have hu : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
      eLpNorm (maxNormBirkhoffSum T (f - D) n) 2 μ + eLpNorm D 2 μ) atTop (𝓝 (eLpNorm D 2 μ)) := by
    simpa using h.tendsto.add_const (eLpNorm D 2 μ)
  have hl : Tendsto (fun n : ℕ => eLpNorm D 2 μ - (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) *
      eLpNorm (maxNormBirkhoffSum T (f - D) n) 2 μ) atTop (𝓝 (eLpNorm D 2 μ)) := by
    have hne : eLpNorm D 2 μ ≠ ∞ := h.memLp.eLpNorm_ne_top
    simpa using ENNReal.Tendsto.sub (tendsto_const_nhds (x := eLpNorm D 2 μ)) h.tendsto (Or.inl hne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [tsub_le_iff_right, ← h1 n hn, ← mul_add]
    refine mul_le_mul_right ?_ _
    rw [show birkhoffSum T D n = birkhoffSum T f n - birkhoffSum T (f - D) n by rw [h2]; abel]
    exact (eLpNorm_sub_le one_le_two).trans (add_le_add le_rfl (h3 n))
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← h1 n hn, ← mul_add, h2]
    exact mul_le_mul_right ((eLpNorm_add_le one_le_two).trans (add_le_add (h3 n) le_rfl)) _

/-- **Variance of the partial sums**: `E[S n ^ 2] / n → E[D ^ 2]` for a martingale approximation
`D`. -/
theorem IsMartingaleApprox.tendsto_integral_sq (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f D : Ω → ℝ} (hf : MemLp f 2 μ) (h : IsMartingaleApprox F₀ μ T f D) :
    Tendsto (fun n : ℕ => (∫ ω, birkhoffSum T f n ω ^ 2 ∂μ) / n) atTop (𝓝 (∫ ω, D ω ^ 2 ∂μ)) := by
  have h1 := (h.tendsto_eLpNorm_birkhoffSum hT hm hF hf.aestronglyMeasurable)
  have h2 := (ENNReal.tendsto_toReal h.memLp.eLpNorm_ne_top).comp h1 |>.pow 2
  have e : ∀ {u : Ω → ℝ}, MemLp u 2 μ → (eLpNorm u 2 μ).toReal ^ 2 = ∫ ω, u ω ^ 2 ∂μ := fun {u} hu => by
    have h0 : 0 ≤ ∫ ω, u ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [eLpNorm_two_eq_integral hu, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal h0,
      ← Real.sqrt_eq_rpow, Real.sq_sqrt h0]
  rw [e h.memLp] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Function.comp_apply, ENNReal.toReal_mul, mul_pow, e (memLp_birkhoffSum hT hf n),
    ← ENNReal.toReal_rpow, ENNReal.toReal_natCast, Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, inv_pow,
    Real.sq_sqrt hn0.le, div_eq_inv_mul]

end Approx

section Condition

variable [IsProbabilityMeasure μ]

theorem eLpNorm_condExp_birkhoffSum_le_add (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : Integrable f μ) (n k : ℕ) :
    eLpNorm (μ[birkhoffSum T f n | F₀]) 2 μ ≤
      eLpNorm (μ[birkhoffSum T f (n + k) | F₀]) 2 μ + eLpNorm (μ[birkhoffSum T f k | F₀]) 2 μ := by
  have hS := fun n => integrable_birkhoffSum hT hf n
  have e : birkhoffSum T f n = birkhoffSum T f (n + k) - birkhoffSum T f k ∘ T^[n] := by
    ext ω
    rw [Pi.sub_apply, birkhoffSum_add_right_apply, Function.comp_apply, add_sub_cancel_right]
  rw [e, eLpNorm_congr_ae (condExp_sub (hS _) ((hT.iterate n).integrable_comp_of_integrable (hS k)) _)]
  exact (eLpNorm_sub_le one_le_two).trans
    (add_le_add le_rfl (eLpNorm_condExp_comp_iterate_le hT hm hF (hS k) n))

/-- **The Maxwell–Woodroofe condition** `∑_n n ^ (-3 / 2) ‖E[S n | F₀]‖₂ < ∞` implies that the dyadic
seminorm is finite. -/
theorem maxwellWoodroofeNorm_ne_top (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∑' n : ℕ, (n : ℝ≥0∞) ^ (-(3 / 2) : ℝ) * eLpNorm (μ[birkhoffSum T f n | F₀]) 2 μ ≠ ∞) :
    maxwellWoodroofeNorm F₀ μ T f ≠ ∞ := by
  set a : ℕ → ℝ≥0∞ := fun n => eLpNorm (μ[birkhoffSum T f n | F₀]) 2 μ with ha
  set c : ℕ → ℝ≥0∞ := fun n => (n : ℝ≥0∞) ^ (-(3 / 2) : ℝ) * a n with hc
  set b : ℕ → ℝ≥0∞ := fun j => ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), c k with hb
  have hbs : ∑' j, b j ≤ ∑' n, c n := by
    refine ENNReal.tsum_le_of_sum_range_le fun J => ?_
    have h1 : ∑ j ∈ Finset.range J, b j = ∑ k ∈ Finset.Ico 1 (2 ^ J), c k := by
      induction J with
      | zero => simp
      | succ J ih =>
        rw [Finset.sum_range_succ, ih, hb]
        exact Finset.sum_Ico_consecutive _ Nat.one_le_two_pow (Nat.pow_le_pow_right two_pos J.le_succ)
    rw [h1]
    exact sum_le_tsum _
  have h32 : ∀ j : ℕ, ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a k ≤
      (2 : ℝ≥0∞) ^ (3 / 2 * ((j : ℝ) + 1)) * b j := fun j => by
    rw [hb, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have hk0 : k ≠ 0 := (Nat.two_pow_pos j |>.trans_le hk1).ne'
    rw [hc, ← mul_assoc]
    refine le_mul_of_one_le_left zero_le ?_
    have h1 : ((k : ℝ≥0∞)) ^ (3 / 2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (3 / 2 * ((j : ℝ) + 1)) := by
      refine (ENNReal.rpow_le_rpow (z := 3 / 2) (by exact_mod_cast hk2.le :
        (k : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (j + 1)) (by norm_num)).trans_eq ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      push_cast
      congr 1; ring
    calc (1 : ℝ≥0∞) = (k : ℝ≥0∞) ^ (3 / 2 : ℝ) * (k : ℝ≥0∞) ^ (-(3 / 2) : ℝ) := by
          rw [← ENNReal.rpow_add _ _ (by exact_mod_cast hk0) (ENNReal.natCast_ne_top k)]; simp
      _ ≤ _ := by gcongr
  have hkey : ∀ j : ℕ, (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * a (2 ^ j) ≤ 8 * (b j + b (j + 1)) := fun j => by
    have h1 : (2 ^ j : ℝ≥0∞) * a (2 ^ j) ≤ ∑ k ∈ Finset.Ico (2 ^ (j + 1)) (2 ^ (j + 1 + 1)), a k +
        ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a k := calc
      _ = ∑ _k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), a (2 ^ j) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          congr 1
          rw [show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by rw [pow_succ]; omega]
          simp
      _ ≤ ∑ k ∈ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (a (2 ^ j + k) + a k) :=
          Finset.sum_le_sum fun k _ => eLpNorm_condExp_birkhoffSum_le_add hT hm hF hf _ k
      _ ≤ _ := by
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ le_rfl
          rw [Finset.sum_Ico_add a]
          refine Finset.sum_le_sum_of_subset fun k hk => ?_
          simp only [Finset.mem_Ico, pow_succ] at hk ⊢
          omega
    have h2 := h1.trans (add_le_add (h32 (j + 1)) (h32 j))
    calc (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * a (2 ^ j)
        = (2 : ℝ≥0∞) ^ (-(3 / 2) * (j : ℝ)) * ((2 ^ j : ℝ≥0∞) * a (2 ^ j)) := by
          rw [← mul_assoc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ two_ne_zero
            ENNReal.ofNat_ne_top]
          congr 2; ring
      _ ≤ (2 : ℝ≥0∞) ^ (-(3 / 2) * (j : ℝ)) * ((2 : ℝ≥0∞) ^ (3 / 2 * (((j + 1 : ℕ) : ℝ) + 1)) * b (j + 1) +
            (2 : ℝ≥0∞) ^ (3 / 2 * ((j : ℝ) + 1)) * b j) := by gcongr
      _ = (2 : ℝ≥0∞) ^ (3 : ℝ) * b (j + 1) + (2 : ℝ≥0∞) ^ (3 / 2 : ℝ) * b j := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero
            ENNReal.ofNat_ne_top, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
          congr 3
          · push_cast; ring
          · ring
      _ ≤ (2 : ℝ≥0∞) ^ (3 : ℝ) * b (j + 1) + (2 : ℝ≥0∞) ^ (3 : ℝ) * b j := by
          gcongr
          · norm_num
          · norm_num
      _ = _ := by
          rw [← mul_add, add_comm (b (j + 1)), show (2 : ℝ≥0∞) ^ (3 : ℝ) = 8 by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (a := 8) (b := ∑' n, c n + ∑' n, c n) (by norm_num)
    (ENNReal.add_ne_top.2 ⟨h, h⟩)) ?_
  calc maxwellWoodroofeNorm F₀ μ T f ≤ ∑' j, 8 * (b j + b (j + 1)) := tsum_le_tsum hkey
    _ = 8 * (∑' j, b j + ∑' j, b (j + 1)) := by rw [ENNReal.tsum_mul_left, tsum_add]
    _ ≤ _ := by
        exact mul_le_mul_right (add_le_add hbs
          ((tsum_comp_le_tsum_of_injective (add_left_injective 1) b).trans hbs)) _

omit [IsProbabilityMeasure μ] in
/-- **Summable projections on the past**: if `∑_n (n + 1) ^ (-1 / 2) ‖E[f ∘ T^n | F₀]‖₂ < ∞`, then the
dyadic Maxwell–Woodroofe seminorm is finite. -/
theorem maxwellWoodroofeNorm_ne_top_of_condExp (hT : MeasurePreserving T μ μ)
    {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (μ[f ∘ T^[n] | F₀]) 2 μ ≠ ∞) :
    maxwellWoodroofeNorm F₀ μ T f ≠ ∞ := by
  set p : ℕ → ℝ≥0∞ := fun n => eLpNorm (μ[f ∘ T^[n] | F₀]) 2 μ with hp
  set G : ℝ≥0∞ := ∑' i : ℕ, ((2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ)) ^ i with hG
  have hq : ∀ i : ℕ, (2 : ℝ≥0∞) ^ (-(i : ℝ) / 2) = ((2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ)) ^ i := fun i => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; ring
  have hq1 : (2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ) < 1 :=
    ENNReal.rpow_lt_one_of_one_lt_of_neg ENNReal.one_lt_two (by norm_num)
  have hGt : G ≠ ∞ := by
    rw [hG, ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.2 fun h0 => absurd (tsub_eq_zero_iff_le.1 h0) (not_le.2 hq1)
  have h1 : ∀ j : ℕ, eLpNorm (μ[birkhoffSum T f (2 ^ j) | F₀]) 2 μ ≤
      ∑' k, if k < 2 ^ j then p k else 0 := fun j => by
    have hi : ∀ j, Integrable (f ∘ T^[j]) μ := fun j =>
      (hT.iterate j).integrable_comp_of_integrable hf
    rw [birkhoffSum_eq_sum, eLpNorm_congr_ae (condExp_finsetSum (fun j _ => hi j) _)]
    refine (eLpNorm_sum_le one_le_two).trans ?_
    rw [tsum_eq_sum (s := Finset.range (2 ^ j)) fun k hk => ite_eq_right (by simpa using hk)]
    exact Finset.sum_le_sum fun k hk => by rw [ite_eq_left (Finset.mem_range.1 hk)]
  have h2 : ∀ k : ℕ, ∑' j : ℕ, (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * (if k < 2 ^ j then p k else 0) ≤
      G * (((k + 1 : ℕ) : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * p k) := fun k => by
    set r := Nat.clog 2 (k + 1) with hr
    have hr1 : k + 1 ≤ 2 ^ r := Nat.le_pow_clog one_lt_two _
    have h3 : ∀ j < r, ¬ k < 2 ^ j := fun j hj hk =>
      absurd ((Nat.clog_le_iff_le_pow one_lt_two).2 (Nat.succ_le_of_lt hk)) (not_le.2 hj)
    rw [← Summable.sum_add_tsum_nat_add' (k := r) CompleteLattice.summable, Finset.sum_eq_zero fun j hj => by
      rw [ite_eq_right (h3 j (Finset.mem_range.1 hj)), mul_zero], zero_add]
    have h4 : (2 : ℝ≥0∞) ^ (-(r : ℝ) / 2) ≤ ((k + 1 : ℕ) : ℝ≥0∞) ^ (-(1 / 2) : ℝ) := by
      rw [show -(r : ℝ) / 2 = (r : ℝ) * (-(1 / 2)) by ring, ENNReal.rpow_mul, ENNReal.rpow_natCast]
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
      exact ENNReal.rpow_le_rpow (by exact_mod_cast hr1) (by norm_num)
    calc _ ≤ ∑' i : ℕ, ((2 : ℝ≥0∞) ^ (-(1 / 2) : ℝ)) ^ i * ((2 : ℝ≥0∞) ^ (-(r : ℝ) / 2) * p k) := by
          refine tsum_le_tsum fun i => ?_
          rw [hq, hq, pow_add, mul_assoc]
          gcongr
          split_ifs
          · exact le_rfl
          · exact zero_le
      _ = G * ((2 : ℝ≥0∞) ^ (-(r : ℝ) / 2) * p k) := by rw [ENNReal.tsum_mul_right]
      _ ≤ _ := by gcongr
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hGt h) ?_
  calc maxwellWoodroofeNorm F₀ μ T f
      ≤ ∑' j : ℕ, ∑' k, (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * (if k < 2 ^ j then p k else 0) := by
        refine tsum_le_tsum fun j => ?_
        rw [ENNReal.tsum_mul_left]
        gcongr
        exact h1 j
    _ = ∑' k, ∑' j : ℕ, (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * (if k < 2 ^ j then p k else 0) :=
        tsum_comm
    _ ≤ ∑' k : ℕ, G * (((k + 1 : ℕ) : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * p k) := tsum_le_tsum h2
    _ = _ := ENNReal.tsum_mul_left

end Condition

end MartingaleLimit
