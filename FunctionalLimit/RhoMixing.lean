/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.MaxwellWoodroofe

/-!
# Block sums under ρ-mixing

`RhoMixingLE μ m₁ m₂ r` says that the maximal correlation coefficient of the two σ-algebras is at most
`r`. If the coefficients `r j` between the past and the future at the distances `2 ^ j` are summable, the
sums over blocks of `v` times have `L²` norms of the order `√v`, and their conditional means satisfy the
condition of Maxwell and Woodroofe. No rate is needed beyond the summability along the dyadic distances,
and no moment beyond the second.

## Main definitions

* `RhoMixingLE`: the bound on the maximal correlation coefficient.
* `IsRhoMixingRow`: a sequence of centered random vectors with ρ-mixing σ-fields.

## Main results

* `RhoMixingLE.l2Norm_condExp_le`: `‖E[g | m₁]‖₂ ≤ r ‖g‖₂` for centered `g`, also for vectors.
* `RhoMixingLE.alphaMixingLE`: the strong mixing coefficient is at most the maximal correlation.
* `IsRhoMixingRow.l2Norm_condExp_windowSum_two_pow_le`, `IsRhoMixingRow.l2Norm_windowSum_le`: conditional means
  and `L²` norms of block sums.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance
open scoped InnerProductSpace ENNReal

namespace FunctionalLimit

section Coefficient

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The maximal correlation coefficient of `m₁` and `m₂` is at most `r`: covariances of square-integrable
variables are at most `r` times the product of their `L²` norms. Centering the variables shows that this
is the same as a bound on the correlations. -/
def RhoMixingLE (μ : Measure Ω) (m₁ m₂ : MeasurableSpace Ω) (r : ℝ) : Prop :=
  ∀ f g : Ω → ℝ, StronglyMeasurable[m₁] f → StronglyMeasurable[m₂] g → MemLp f 2 μ → MemLp g 2 μ →
    |∫ ω, f ω * g ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ| ≤ r * (l2Norm μ f * l2Norm μ g)

namespace RhoMixingLE

variable {m₁ m₂ : MeasurableSpace Ω} {r : ℝ}

theorem mono (h : RhoMixingLE μ m₁ m₂ r) {m₁' m₂' : MeasurableSpace Ω} (h1 : m₁' ≤ m₁) (h2 : m₂' ≤ m₂) :
    RhoMixingLE μ m₁' m₂' r := fun f g hf hg => h f g (hf.mono h1) (hg.mono h2)

theorem nonneg [IsProbabilityMeasure μ] (h : RhoMixingLE μ m₁ m₂ r) : 0 ≤ r := by
  have h1 := h (fun _ => 1) (fun _ => 1) stronglyMeasurable_const stronglyMeasurable_const
    (memLp_const _) (memLp_const _)
  have h2 : l2Norm μ (fun _ : Ω => (1 : ℝ)) ^ 2 = 1 := by rw [l2Norm_sq (memLp_const _)]; simp
  rw [← sq (l2Norm μ _), h2] at h1
  simpa using h1

theorem symm (h : RhoMixingLE μ m₁ m₂ r) : RhoMixingLE μ m₂ m₁ r := fun f g hf hg h1 h2 => by
  simpa only [mul_comm] using h g f hg hf h2 h1

/-- The coefficient is at most `1`. -/
theorem one [IsProbabilityMeasure μ] (m₁ m₂ : MeasurableSpace Ω) : RhoMixingLE μ m₁ m₂ 1 := by
  intro f g _ _ hf hg
  have hc : MemLp (fun ω => f ω - ∫ ω, f ω ∂μ) 2 μ := hf.sub (memLp_const _)
  have e : ∫ ω, (f ω - ∫ ω, f ω ∂μ) * g ω ∂μ = ∫ ω, f ω * g ω ∂μ - (∫ ω, f ω ∂μ) * ∫ ω, g ω ∂μ := by
    simp only [sub_mul]
    have hi : Integrable (fun ω => f ω * g ω) μ := hf.integrable_mul hg
    rw [integral_sub hi ((hg.integrable one_le_two).const_mul _), integral_const_mul]
  have h1 := integral_norm_bilin_le_l2Norm (ContinuousLinearMap.mul ℝ ℝ) hc hg
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have h2 : l2Norm μ (fun ω => f ω - ∫ ω, f ω ∂μ) ≤ l2Norm μ f := by
    have h3 := l2Norm_sub_condExp_le (bot_le : ⊥ ≤ mΩ) hf
    simpa only [condExp_bot] using h3
  rw [← e, one_mul]
  refine (abs_integral_le_integral_abs).trans (h1.trans ?_)
  have h3 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have h4 := l2Norm_nonneg (μ := μ) fun ω => f ω - ∫ ω, f ω ∂μ
  have h5 := l2Norm_nonneg (μ := μ) g
  exact (mul_le_of_le_one_left (mul_nonneg h4 h5) h3).trans (mul_le_mul_of_nonneg_right h2 h5)

/-- Independent σ-algebras have the coefficient `0`. -/
theorem of_indep [IsProbabilityMeasure μ] (h1 : m₁ ≤ mΩ) (h2 : m₂ ≤ mΩ) (h : Indep m₁ m₂ μ) :
    RhoMixingLE μ m₁ m₂ 0 := by
  intro f g hf hg _ _
  have hi : IndepFun f g μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right h hg.measurable.comap_le)
      hf.measurable.comap_le
  rw [hi.integral_fun_mul_eq_mul_integral (hf.mono h1).aestronglyMeasurable
    (hg.mono h2).aestronglyMeasurable]
  simp

theorem alphaMixingLE [IsProbabilityMeasure μ] (h : RhoMixingLE μ m₁ m₂ r) (h1 : m₁ ≤ mΩ)
    (h2 : m₂ ≤ mΩ) : StrongMixing.AlphaMixingLE μ m₁ m₂ r := by
  intro A B hA hB
  have hi : ∀ {C : Set Ω}, MeasurableSet[mΩ] C → MemLp (C.indicator fun _ => (1 : ℝ)) 2 μ := fun hC =>
    (memLp_const 1).indicator hC.nullMeasurableSet
  have h3 := h (A.indicator fun _ => 1) (B.indicator fun _ => 1)
    (stronglyMeasurable_const.indicator hA) (stronglyMeasurable_const.indicator hB)
    (hi (h1 _ hA)) (hi (h2 _ hB))
  have e : ∀ ω, A.indicator (fun _ => (1 : ℝ)) ω * B.indicator (fun _ => 1) ω =
      (A ∩ B).indicator (fun _ => 1) ω := fun ω => by
    by_cases hω : ω ∈ A <;> by_cases hω' : ω ∈ B <;> simp [hω, hω']
  have hint : ∀ {C : Set Ω}, MeasurableSet[mΩ] C → ∫ ω, C.indicator (fun _ => (1 : ℝ)) ω ∂μ = μ.real C :=
    fun hC => by rw [integral_indicator hC]; simp
  simp only [e] at h3
  rw [hint ((h1 _ hA).inter (h2 _ hB)), hint (h1 _ hA), hint (h2 _ hB)] at h3
  have hle : ∀ {C : Set Ω}, MeasurableSet[mΩ] C → l2Norm μ (C.indicator fun _ => (1 : ℝ)) ≤ 1 := fun {C} hC =>
    l2Norm_le_of_integral_le (hi hC) zero_le_one <| by
      have : ∀ ω, ‖C.indicator (fun _ => (1 : ℝ)) ω‖ ^ 2 = C.indicator (fun _ => 1) ω := fun ω => by
        by_cases hω : ω ∈ C <;> simp [hω]
      simp only [this, hint hC, one_pow]
      exact measureReal_le_one
  refine h3.trans ((mul_le_mul_of_nonneg_left ((mul_le_mul (hle (h1 _ hA)) (hle (h2 _ hB))
    (l2Norm_nonneg _) zero_le_one).trans_eq (mul_one 1)) h.nonneg).trans (mul_one r).le)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Conditional means of centered variables under ρ-mixing.** The constant does not depend on the
dimension. -/
theorem l2Norm_condExp_le [IsProbabilityMeasure μ] (h : RhoMixingLE μ m₁ m₂ r) (h1 : m₁ ≤ mΩ)
    {g : Ω → E} (hg : MemLp g 2 μ) (hgm : StronglyMeasurable[m₂] g) (hg0 : ∫ ω, g ω ∂μ = 0) :
    l2Norm μ (μ[g | m₁]) ≤ r * l2Norm μ g := by
  set f : Ω → E := μ[g | m₁] with hf
  have hfm : StronglyMeasurable[m₁] f := stronglyMeasurable_condExp
  have hf2 : MemLp f 2 μ := hg.condExp one_le_two
  have hr := h.nonneg
  let b := stdOrthonormalBasis ℝ E
  have hc : ∀ {u : Ω → E}, MemLp u 2 μ → ∀ i, MemLp (fun ω => ⟪b i, u ω⟫_ℝ) 2 μ := fun hu i =>
    hu.const_inner (b i)
  have hsum : ∀ {u : Ω → E}, MemLp u 2 μ →
      ∑ i, l2Norm μ (fun ω => ⟪b i, u ω⟫_ℝ) ^ 2 = l2Norm μ u ^ 2 := fun {u} hu => by
    rw [l2Norm_sq hu]
    simp_rw [l2Norm_sq (hc hu _)]
    rw [← integral_finsetSum _ fun i _ => (hc hu i).norm.integrable_sq]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simpa using b.sum_sq_norm_inner_right (u ω)
  have e1 : l2Norm μ f ^ 2 = ∑ i, ∫ ω, ⟪b i, f ω⟫_ℝ * ⟪b i, g ω⟫_ℝ ∂μ := by
    have hi : ∀ i ∈ Finset.univ, Integrable (fun ω => ⟪b i, f ω⟫_ℝ * ⟪b i, g ω⟫_ℝ) μ := fun i _ =>
      (hc hf2 i).integrable_mul (hc hg i)
    rw [← integral_finsetSum _ hi, l2Norm_sq hf2]
    have h2 := integral_inner_condExp h1 hg hf2 hfm
    simp only [← hf, real_inner_self_eq_norm_sq] at h2
    rw [← h2]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [← b.sum_inner_mul_inner (g ω) (f ω)]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, mul_comm]
  have h3 : l2Norm μ f ^ 2 ≤ r * (l2Norm μ f * l2Norm μ g) := by
    rw [e1]
    calc _ ≤ ∑ i, r * (l2Norm μ (fun ω => ⟪b i, f ω⟫_ℝ) * l2Norm μ (fun ω => ⟪b i, g ω⟫_ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h4 := h _ _ (stronglyMeasurable_const.inner hfm) (stronglyMeasurable_const.inner hgm)
            (hc hf2 i) (hc hg i)
          rw [integral_inner (hg.integrable one_le_two), hg0, inner_zero_right, mul_zero, sub_zero] at h4
          exact (le_abs_self _).trans h4
      _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_) hr
          rw [hsum hf2, hsum hg, Real.sqrt_sq (l2Norm_nonneg _), Real.sqrt_sq (l2Norm_nonneg _)]
  rcases (l2Norm_nonneg (μ := μ) f).eq_or_lt with h5 | h5
  · rw [← h5]; exact mul_nonneg hr (l2Norm_nonneg _)
  · refine le_of_mul_le_mul_left ?_ h5
    linarith [h3, sq (l2Norm μ f)]

end RhoMixingLE

end Coefficient

/-! ### The weights -/

section Weight

/-- The weights `1 + ∑ j < i, √2 ^ j * r j` that bound the conditional means of block sums. -/
noncomputable def rhoMixingWeight (r : ℕ → ℝ) (i : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range i, √2 ^ j * r j

variable {r : ℕ → ℝ}

theorem one_le_rhoMixingWeight (hr : ∀ j, 0 ≤ r j) (i : ℕ) : 1 ≤ rhoMixingWeight r i :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hr j))

theorem rhoMixingWeight_succ (r : ℕ → ℝ) (i : ℕ) :
    rhoMixingWeight r (i + 1) = rhoMixingWeight r i + √2 ^ i * r i := by
  rw [rhoMixingWeight, Finset.sum_range_succ, ← add_assoc]; rfl

theorem summable_rhoMixingWeight (hr : ∀ j, 0 ≤ r j) (hs : Summable r) :
    Summable fun i => rhoMixingWeight r i / √2 ^ i := by
  have h2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h0 : ∀ i, 0 ≤ rhoMixingWeight r i / √2 ^ i := fun i =>
    div_nonneg (zero_le_one.trans (one_le_rhoMixingWeight hr i)) (by positivity)
  refine summable_of_sum_range_le (c := (√2 + ∑' j, r j) / (√2 - 1)) h0 fun n => ?_
  have e : ∀ i, rhoMixingWeight r (i + 1) / √2 ^ (i + 1) = (rhoMixingWeight r i / √2 ^ i + r i) / √2 := fun i => by
    rw [rhoMixingWeight_succ, add_div, pow_succ, ← div_div, ← div_div, mul_div_cancel_left₀ _ (by positivity),
      ← add_div]
  have h1 : ∑ i ∈ Finset.range (n + 1), rhoMixingWeight r i / √2 ^ i =
      (∑ i ∈ Finset.range n, rhoMixingWeight r i / √2 ^ i + ∑ i ∈ Finset.range n, r i) / √2 + 1 := by
    rw [Finset.sum_range_succ', ← Finset.sum_add_distrib, Finset.sum_div]
    simp only [e]; simp [rhoMixingWeight]
  have h3 : ∑ i ∈ Finset.range n, r i ≤ ∑' j, r j := hs.sum_le_tsum _ fun j _ => hr j
  have h4 : ∑ i ∈ Finset.range n, rhoMixingWeight r i / √2 ^ i ≤
      ∑ i ∈ Finset.range (n + 1), rhoMixingWeight r i / √2 ^ i := by
    rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (h0 n)
  rw [h1] at h4
  rw [le_div_iff₀ (by linarith)]
  have h5 := mul_le_mul_of_nonneg_right h4 (zero_le_one.trans h2.le)
  rw [add_mul, div_mul_cancel₀ _ (by positivity)] at h5
  linarith

/-- The constant in the bounds for block sums. -/
noncomputable def rhoMixingConst (r : ℕ → ℝ) : ℝ := Real.exp (∑' i, rhoMixingWeight r i / √2 ^ i)

theorem prod_le_rhoMixingConst (hr : ∀ j, 0 ≤ r j) (hs : Summable r) (i : ℕ) :
    ∏ j ∈ Finset.range i, (1 + rhoMixingWeight r j / √2 ^ j) ≤ rhoMixingConst r := by
  have h0 : ∀ i, 0 ≤ rhoMixingWeight r i / √2 ^ i := fun i =>
    div_nonneg (zero_le_one.trans (one_le_rhoMixingWeight hr i)) (by positivity)
  calc _ ≤ ∏ j ∈ Finset.range i, Real.exp (rhoMixingWeight r j / √2 ^ j) :=
        Finset.prod_le_prod₀ (fun j _ => by have := h0 j; linarith) fun j _ => by
          rw [add_comm]; exact Real.add_one_le_exp _
    _ ≤ _ := by
        rw [← Real.exp_sum]
        exact Real.exp_le_exp.2 ((summable_rhoMixingWeight hr hs).sum_le_tsum _ fun j _ => h0 j)

theorem one_le_rhoMixingConst (hr : ∀ j, 0 ≤ r j) (hs : Summable r) : 1 ≤ rhoMixingConst r := by
  simpa using prod_le_rhoMixingConst hr hs 0

/-- The constant in the bound on the `L²` norms of block sums. -/
noncomputable def rhoMixingBlockConst (r : ℕ → ℝ) : ℝ :=
  6 * (1 + 2 * (rhoMixingConst r * ∑' i, rhoMixingWeight r i / √2 ^ i))

theorem rhoMixingBlockConst_nonneg (hr : ∀ j, 0 ≤ r j) : 0 ≤ rhoMixingBlockConst r := by
  have h1 : 0 ≤ ∑' i, rhoMixingWeight r i / √2 ^ i := tsum_nonneg fun i =>
    div_nonneg (zero_le_one.trans (one_le_rhoMixingWeight hr i)) (by positivity)
  have h2 : 0 ≤ rhoMixingConst r := (Real.exp_pos _).le
  rw [rhoMixingBlockConst]; positivity

end Weight

/-! ### Block sums -/

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ℱ : Filtration ℤ mΩ} {𝒢 : ℤ → MeasurableSpace Ω} {r : ℕ → ℝ} {c : ℝ} {X : ℤ → Ω → E}

/-- **Centered random vectors with ρ-mixing σ-fields.** `X t` is measurable for the past `ℱ t` and for the
future `𝒢 t`, and the maximal correlation of `ℱ t` and `𝒢 (t + 2 ^ j)` is at most `r j`, where
`∑ⱼ r j < ∞`. The `L²` norms are at most `c`. -/
structure IsRhoMixingRow (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (𝒢 : ℤ → MeasurableSpace Ω) (r : ℕ → ℝ)
    (c : ℝ) (X : ℤ → Ω → E) : Prop where
  antitone : Antitone 𝒢
  mixing : ∀ (j : ℕ) (t : ℤ), RhoMixingLE μ (ℱ t) (𝒢 (t + 2 ^ j)) (r j)
  summable : Summable r
  memLp : ∀ t, MemLp (X t) 2 μ
  past : ∀ t, StronglyMeasurable[ℱ t] (X t)
  future : ∀ t, StronglyMeasurable[𝒢 t] (X t)
  mean : ∀ t, ∫ ω, X t ω ∂μ = 0
  l2Norm_le : ∀ t, l2Norm μ (X t) ≤ c

namespace IsRhoMixingRow

theorem r_nonneg (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (j : ℕ) : 0 ≤ r j := (h.mixing j 0).nonneg

theorem c_nonneg (h : IsRhoMixingRow μ ℱ 𝒢 r c X) : 0 ≤ c := (l2Norm_nonneg _).trans (h.l2Norm_le 0)

theorem integral_windowSum (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (t : ℤ) (v : ℕ) :
    ∫ ω, windowSum X t v ω ∂μ = 0 := by
  simp only [windowSum]
  rw [integral_finsetSum _ fun s _ => (h.memLp s).integrable one_le_two]
  exact Finset.sum_eq_zero fun s _ => h.mean s

theorem windowSum_future (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (t : ℤ) (v : ℕ) :
    StronglyMeasurable[𝒢 t] (windowSum X t v) :=
  Finset.stronglyMeasurable_fun_sum _ fun s hs =>
    (h.future s).mono (h.antitone (Finset.mem_Ico.1 hs).1)

theorem windowSum_past (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (t : ℤ) (v : ℕ) :
    StronglyMeasurable[ℱ (t + v - 1)] (windowSum X t v) :=
  Finset.stronglyMeasurable_fun_sum _ fun s hs =>
    (h.past s).mono (ℱ.mono (by have := (Finset.mem_Ico.1 hs).2; omega))

private theorem condExp_windowSum_le (h : IsRhoMixingRow μ ℱ 𝒢 r c X) {P : ℝ} (hP : 1 ≤ P) (i : ℕ)
    (hσ : ∀ j < i, ∀ t, l2Norm μ (windowSum X t (2 ^ j)) ≤ c * (√2 ^ j * P)) (t : ℤ) :
    l2Norm μ (μ[windowSum X t (2 ^ i) | ℱ (t - 1)]) ≤ c * (P * rhoMixingWeight r i) := by
  have hc := h.c_nonneg
  induction i with
  | zero =>
    rw [pow_zero, windowSum_one]
    refine (l2Norm_condExp_le (h.memLp t) _).trans ((h.l2Norm_le t).trans ?_)
    simp only [rhoMixingWeight, Finset.range_zero, Finset.sum_empty, add_zero, mul_one]
    exact le_mul_of_one_le_right hc hP
  | succ i ih =>
    have hw := memLp_windowSum h.memLp
    rw [pow_succ, mul_two, windowSum_add]
    have e := condExp_add ((hw t (2 ^ i)).integrable one_le_two)
      ((hw (t + (2 ^ i : ℕ)) (2 ^ i)).integrable one_le_two) (ℱ (t - 1))
    rw [l2Norm_congr_ae e]
    refine (l2Norm_add_le ((hw _ _).condExp one_le_two) ((hw _ _).condExp one_le_two)).trans ?_
    rw [rhoMixingWeight_succ]
    have h1 := ih fun j hj => hσ j (by omega)
    have h2 := ((h.mixing i (t - 1)).mono le_rfl (h.antitone (show t - 1 + 2 ^ i ≤ t + (2 ^ i : ℕ) by
      push_cast; omega))).l2Norm_condExp_le (ℱ.le _) (hw _ (2 ^ i)) (h.windowSum_future _ _)
      (h.integral_windowSum _ _)
    have h3 := mul_le_mul_of_nonneg_left (hσ i (by omega) (t + (2 ^ i : ℕ))) (h.r_nonneg i)
    calc _ ≤ c * (P * rhoMixingWeight r i) + r i * (c * (√2 ^ i * P)) := add_le_add h1 (h2.trans h3)
      _ = _ := by ring

private theorem windowSum_le (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (i : ℕ) : ∀ t, l2Norm μ (windowSum X t (2 ^ i)) ≤
    c * (√2 ^ i * ∏ j ∈ Finset.range i, (1 + rhoMixingWeight r j / √2 ^ j)) := by
  have hc := h.c_nonneg
  have ha : ∀ i, 0 ≤ rhoMixingWeight r i / √2 ^ i := fun i =>
    div_nonneg (zero_le_one.trans (one_le_rhoMixingWeight h.r_nonneg i)) (by positivity)
  set P : ℕ → ℝ := fun i => ∏ j ∈ Finset.range i, (1 + rhoMixingWeight r j / √2 ^ j) with hP
  have hP1 : ∀ i, 1 ≤ P i := fun i => Finset.one_le_prod₀ fun j _ => by have := ha j; linarith
  have hPs : ∀ i, P (i + 1) = P i * (1 + rhoMixingWeight r i / √2 ^ i) := fun i => Finset.prod_range_succ _ _
  have hPm : Monotone P := monotone_nat_of_le_succ fun i => by
    rw [hPs]; exact le_mul_of_one_le_right (zero_le_one.trans (hP1 i)) (by have := ha i; linarith)
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro t
  rcases i with _ | i
  · simpa [windowSum_one] using h.l2Norm_le t
  have hw := memLp_windowSum h.memLp
  have h1 := ih i (by omega) t
  have h2 := ih i (by omega) (t + (2 ^ i : ℕ))
  have h3 := h.condExp_windowSum_le (hP1 i) i (fun j hj s => (ih j (by omega) s).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPm hj.le) (by positivity)) hc))
    (t + (2 ^ i : ℕ))
  set A := windowSum X t (2 ^ i)
  set B := windowSum X (t + (2 ^ i : ℕ)) (2 ^ i)
  have hA : MemLp A 2 μ := hw _ _
  have hB : MemLp B 2 μ := hw _ _
  have hE : MemLp (μ[B | ℱ (t + (2 ^ i : ℕ) - 1)]) 2 μ := hB.condExp one_le_two
  have h4 : ∫ ω, ⟪B ω, A ω⟫_ℝ ∂μ ≤ l2Norm μ (μ[B | ℱ (t + (2 ^ i : ℕ) - 1)]) * l2Norm μ A := by
    rw [integral_inner_condExp (ℱ.le _) hB hA (h.windowSum_past t (2 ^ i))]
    have h5 := integral_norm_bilin_le_l2Norm (innerSL ℝ) hE hA
    refine (le_abs_self _).trans ((abs_integral_le_integral_abs).trans (h5.trans ?_))
    exact mul_le_of_le_one_left (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _)) (norm_innerSL_le ℝ)
  rw [pow_succ, mul_two, windowSum_add]
  have hP0 := hP1 i
  have hw0 := one_le_rhoMixingWeight h.r_nonneg i
  refine l2Norm_le_of_integral_le (hA.add hB) (by have := hP1 (i + 1); positivity) ?_
  have e : ∫ ω, ‖(A + B) ω‖ ^ 2 ∂μ = l2Norm μ A ^ 2 + 2 * ∫ ω, ⟪B ω, A ω⟫_ℝ ∂μ + l2Norm μ B ^ 2 := by
    have i1 : Integrable (fun ω => 2 * ⟪B ω, A ω⟫_ℝ) μ := (integrable_inner_of_memLp hB hA).const_mul 2
    have i2 : Integrable (fun ω => ‖A ω‖ ^ 2 + 2 * ⟪B ω, A ω⟫_ℝ) μ := hA.norm.integrable_sq.add i1
    rw [l2Norm_sq hA, l2Norm_sq hB, ← integral_const_mul, ← integral_add hA.norm.integrable_sq i1,
      ← integral_add i2 hB.norm.integrable_sq]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [Pi.add_apply, norm_add_sq_real, real_inner_comm]
  rw [e]
  have hs : √2 ^ i * √2 ^ i = 2 ^ i := by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have hs0 : 0 < √2 ^ i := by positivity
  have b1 := pow_le_pow_left₀ (l2Norm_nonneg _) h1 2
  have b2 := pow_le_pow_left₀ (l2Norm_nonneg _) h2 2
  have b3 := h4.trans (mul_le_mul h3 h1 (l2Norm_nonneg _) (by positivity))
  have ha0 := ha i
  set a := rhoMixingWeight r i / √2 ^ i with hadef
  have hw1 : rhoMixingWeight r i = a * √2 ^ i := by rw [hadef, div_mul_cancel₀ _ hs0.ne']
  rw [hw1] at b3
  change _ ≤ (c * (√2 ^ (i + 1) * P (i + 1))) ^ 2
  rw [hPs]
  have e2 : (c * (√2 ^ (i + 1) * (P i * (1 + a)))) ^ 2 = 2 * (c * (√2 ^ i * P i)) ^ 2 * (1 + a) ^ 2 := by
    rw [pow_succ]
    linear_combination (c * (√2 ^ i * (P i * (1 + a)))) ^ 2 * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [e2]
  change ∫ ω, ⟪B ω, A ω⟫_ℝ ∂μ ≤ c * (P i * (a * √2 ^ i)) * (c * (√2 ^ i * P i)) at b3
  have e3 : c * (P i * (a * √2 ^ i)) * (c * (√2 ^ i * P i)) = (c * (√2 ^ i * P i)) ^ 2 * a := by ring
  rw [e3] at b3
  nlinarith [mul_nonneg (sq_nonneg (c * (√2 ^ i * P i))) ha0,
    mul_nonneg (sq_nonneg (c * (√2 ^ i * P i))) (sq_nonneg a)]

/-- The `L²` norms of the sums over dyadic blocks. -/
theorem l2Norm_windowSum_two_pow_le (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (i : ℕ) (t : ℤ) :
    l2Norm μ (windowSum X t (2 ^ i)) ≤ c * (√2 ^ i * rhoMixingConst r) :=
  (h.windowSum_le i t).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (prod_le_rhoMixingConst h.r_nonneg h.summable i) (by positivity)) h.c_nonneg)

/-- **The conditional means of block sums under ρ-mixing** satisfy the condition of Maxwell and
Woodroofe. -/
theorem l2Norm_condExp_windowSum_two_pow_le (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (i : ℕ) (t : ℤ) :
    l2Norm μ (μ[windowSum X t (2 ^ i) | ℱ (t - 1)]) ≤ c * (rhoMixingConst r * rhoMixingWeight r i) :=
  h.condExp_windowSum_le (one_le_rhoMixingConst h.r_nonneg h.summable) i
    (fun j _ => h.l2Norm_windowSum_two_pow_le j) t

/-- **The `L²` norms of block sums under ρ-mixing** are at most a multiple of the square root of the
length. -/
theorem l2Norm_windowSum_le (h : IsRhoMixingRow μ ℱ 𝒢 r c X) (t : ℤ) (v : ℕ) :
    l2Norm μ (windowSum X t v) ≤ rhoMixingBlockConst r * (c * √v) := by
  have e : ∀ i, c * (rhoMixingConst r * rhoMixingWeight r i) / √2 ^ i =
      c * (rhoMixingConst r * (rhoMixingWeight r i / √2 ^ i)) := fun i => by ring
  have hs := ((summable_rhoMixingWeight h.r_nonneg h.summable).mul_left (rhoMixingConst r)).mul_left c
  obtain ⟨g, hg, hg0, hgw, hgn⟩ := exists_windowSum_le h.memLp h.past h.l2Norm_le
    (fun i t => h.l2Norm_condExp_windowSum_two_pow_le i t) (by simpa only [e] using hs) t v
  refine (l2Norm_mono (memLp_windowSum h.memLp t v) hg fun ω => (hgw ω v le_rfl).trans
    (le_abs_self _)).trans (hgn.trans_eq ?_)
  simp only [e, tsum_mul_left, rhoMixingBlockConst]
  ring

end IsRhoMixingRow

end Row

end FunctionalLimit
