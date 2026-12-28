/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.MartingaleApprox

/-!
# Functional central limit theorem under a nonstationary Maxwell–Woodroofe condition

Let `X n t`, `0 ≤ t < K n`, be random vectors adapted to filtrations `ℱ n`, not necessarily stationary,
with `‖X n t‖₂ ≤ c n` and `K n * c n ^ 2 ≤ S`. The condition is that the conditional means of the sums over
dyadic blocks satisfy `‖E[X n t + ⋯ + X n (t + 2 ^ i - 1) | ℱ n (t - 1)]‖₂ ≤ c n * δ i` with
`∑ᵢ 2 ^ (-i / 2) δ i < ∞`. It allows conditional means of block sums that grow, at a rate slower than the
square root of the length, so it is weaker than a summability condition on the conditional means of the
variables. With the Lindeberg condition and the convergence of the Bartlett estimators of the long-run
variance, it gives the functional central limit theorem.

For stationary sequences the condition is due to Maxwell and Woodroofe (2000). For arrays, see Merlevède,
Peligrad, and Utev (2019), "Functional CLT for martingale-like nonstationary dependent structures",
*Bernoulli* 25. The hypothesis on the variance here is the one of `FunctionalLimit.StableFCLT`.

The martingale differences come from averages over the length of a block: with `m = 2 ^ q`, let
`R t = E[X t + ⋯ + X (t + m - 1) | ℱ (t - 1)] / m`, and let `G t` be the average over `i = 1, …, m` of
`E[X t + ⋯ + X (t + i - 1) | ℱ (t - 1)]`. Then `D t = X t + G (t + 1) - G t - R (t + 1)` is a martingale
difference. The terms `G` telescope, and `R` satisfies the maximal inequality with small constants.

## Main definitions

* `IsMaxwellWoodroofe`: the condition.

## Main results

* `IsMaxwellWoodroofe.isMartingaleApproxArray`: the approximation by martingale differences.
* `IsMaxwellWoodroofe.stableTendsto`: the functional central limit theorem, stable form.
* `IsMaxwellWoodroofe.tendstoInDistribution`: the weak form.
* `IsMaxwellWoodroofe.tendstoInDistribution_interpolatedProcess_timeChange`: interpolated partial sums of
  real arrays.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit
open scoped InnerProductSpace ENNReal NNReal

namespace FunctionalLimit

/-! ### One row -/

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℤ mΩ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {Y : ℤ → Ω → E} {a : ℝ} {δ : ℕ → ℝ}

/-- The bounds for one row, extended to all times and to blocks of all lengths. -/
structure IsBlockBounded (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (Y : ℤ → Ω → E) (a : ℝ) (δ : ℕ → ℝ) :
    Prop where
  memLp : ∀ t, MemLp (Y t) 2 μ
  stronglyMeasurable : ∀ t, StronglyMeasurable[ℱ t] (Y t)
  l2Norm_le : ∀ t, l2Norm μ (Y t) ≤ a
  condExp_le : ∀ (i : ℕ) (t : ℤ) (v : ℕ), v < 2 ^ (i + 1) →
    l2Norm μ (μ[windowSum Y t v | ℱ (t - 1)]) ≤ δ i

/-- The conditional mean of the sum over the block of `v` times from `t`, given the past. -/
noncomputable def condWindowSum (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (Y : ℤ → Ω → E) (t : ℤ) (v : ℕ) :
    Ω → E := μ[windowSum Y t v | ℱ (t - 1)]

/-- The average over `i = 1, …, m` of the conditional means of the sums over blocks of length `i`. -/
noncomputable def coboundary (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (Y : ℤ → Ω → E) (m : ℕ) (t : ℤ)
    (ω : Ω) : E := (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, condWindowSum μ ℱ Y t (i + 1) ω

/-- The conditional mean, given the information at time `t`, of the average over the `m` times after
`t`. -/
noncomputable def blockRemainder (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (Y : ℤ → Ω → E) (m : ℕ) (t : ℤ)
    (ω : Ω) : E := (m : ℝ)⁻¹ • condWindowSum μ ℱ Y (t + 1) m ω

/-- The martingale difference that approximates `Y t`. -/
noncomputable def blockMartingale (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (Y : ℤ → Ω → E) (m : ℕ) (t : ℤ)
    (ω : Ω) : E :=
  Y t ω + coboundary μ ℱ Y m (t + 1) ω + (-1 : ℝ) • coboundary μ ℱ Y m t ω +
    (-1 : ℝ) • blockRemainder μ ℱ Y m t ω

theorem memLp_condWindowSum (hY : ∀ t, MemLp (Y t) 2 μ) (t : ℤ) (v : ℕ) :
    MemLp (condWindowSum μ ℱ Y t v) 2 μ := (memLp_windowSum hY t v).condExp one_le_two

theorem memLp_coboundary (hY : ∀ t, MemLp (Y t) 2 μ) (m : ℕ) (t : ℤ) :
    MemLp (coboundary μ ℱ Y m t) 2 μ :=
  (memLp_finsetSum _ fun i _ => memLp_condWindowSum hY t (i + 1)).const_smul _

theorem memLp_blockRemainder (hY : ∀ t, MemLp (Y t) 2 μ) (m : ℕ) (t : ℤ) :
    MemLp (blockRemainder μ ℱ Y m t) 2 μ := (memLp_condWindowSum hY _ _).const_smul _

theorem memLp_blockMartingale (hY : ∀ t, MemLp (Y t) 2 μ) (m : ℕ) (t : ℤ) :
    MemLp (blockMartingale μ ℱ Y m t) 2 μ :=
  (((hY t).add (memLp_coboundary hY m _)).add ((memLp_coboundary hY m _).const_smul _)).add
    ((memLp_blockRemainder hY m _).const_smul _)

theorem stronglyMeasurable_coboundary (m : ℕ) (t : ℤ) :
    StronglyMeasurable[ℱ (t - 1)] (coboundary μ ℱ Y m t) :=
  (Finset.stronglyMeasurable_fun_sum _ fun _ _ => stronglyMeasurable_condExp).const_smul _

theorem stronglyMeasurable_blockRemainder (m : ℕ) (t : ℤ) :
    StronglyMeasurable[ℱ t] (blockRemainder μ ℱ Y m t) := by
  have h : StronglyMeasurable[ℱ (t + 1 - 1)] (condWindowSum μ ℱ Y (t + 1) m) := stronglyMeasurable_condExp
  rw [add_sub_cancel_right] at h
  exact h.const_smul _

theorem stronglyMeasurable_blockMartingale (hYm : ∀ t, StronglyMeasurable[ℱ t] (Y t)) (m : ℕ) (t : ℤ) :
    StronglyMeasurable[ℱ t] (blockMartingale μ ℱ Y m t) := by
  have h : StronglyMeasurable[ℱ (t + 1 - 1)] (coboundary μ ℱ Y m (t + 1)) :=
    stronglyMeasurable_coboundary m _
  rw [add_sub_cancel_right] at h
  exact (((hYm t).add h).add (((stronglyMeasurable_coboundary m t).mono (ℱ.mono (by omega))).const_smul
    _)).add ((stronglyMeasurable_blockRemainder m t).const_smul _)

/-- The conditional means of the approximating differences vanish. -/
theorem condExp_blockMartingale (hY : ∀ t, MemLp (Y t) 2 μ) {m : ℕ} (hm : 0 < m) (t : ℤ) :
    μ[blockMartingale μ ℱ Y m t | ℱ (t - 1)] =ᵐ[μ] 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have iY := (hY t).integrable one_le_two
  have iW : ∀ s v, Integrable (windowSum Y s v) μ := fun s v => (memLp_windowSum hY s v).integrable one_le_two
  have iG : ∀ s, Integrable (coboundary μ ℱ Y m s) μ := fun s =>
    (memLp_coboundary hY m s).integrable one_le_two
  have iR := (memLp_blockRemainder (ℱ := ℱ) hY m t).integrable one_le_two
  have iB : ∀ s v, Integrable (condWindowSum μ ℱ Y s v) μ := fun s v =>
    (memLp_condWindowSum hY s v).integrable one_le_two
  -- the conditional mean of the block sums from `t + 1`
  have h1 : ∀ v, μ[condWindowSum μ ℱ Y (t + 1) v | ℱ (t - 1)] =ᵐ[μ]
      fun ω => condWindowSum μ ℱ Y t (v + 1) ω - condWindowSum μ ℱ Y t 1 ω := fun v => by
    refine (condExp_condExp_of_le (ℱ.mono (by omega)) (ℱ.le _)).trans ?_
    have e : windowSum Y (t + 1) v = windowSum Y t (v + 1) - windowSum Y t 1 := by
      rw [add_comm v 1, windowSum_add]; simp
    rw [e]
    exact condExp_sub (iW _ _) (iW _ _) _
  have h2 : μ[coboundary μ ℱ Y m (t + 1) | ℱ (t - 1)] =ᵐ[μ] fun ω => (m : ℝ)⁻¹ •
      ∑ i ∈ Finset.range m, (condWindowSum μ ℱ Y t (i + 2) ω - condWindowSum μ ℱ Y t 1 ω) := by
    have e : coboundary μ ℱ Y m (t + 1) =
        (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, condWindowSum μ ℱ Y (t + 1) (i + 1) := by
      ext ω; simp [coboundary]
    rw [e]
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [condExp_finsetSum (fun i _ => iB (t + 1) (i + 1)) (ℱ (t - 1)) (s := Finset.range m),
      ae_all_iff.2 fun i : ℕ => h1 (i + 1)] with ω w1 w2
    rw [Pi.smul_apply, w1, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => w2 i
  have h3 : μ[coboundary μ ℱ Y m t | ℱ (t - 1)] = coboundary μ ℱ Y m t :=
    condExp_of_stronglyMeasurable (ℱ.le _) (stronglyMeasurable_coboundary m t) (iG t)
  have h4 : μ[blockRemainder μ ℱ Y m t | ℱ (t - 1)] =ᵐ[μ] fun ω => (m : ℝ)⁻¹ •
      (condWindowSum μ ℱ Y t (m + 1) ω - condWindowSum μ ℱ Y t 1 ω) := by
    refine (condExp_smul (m : ℝ)⁻¹ (condWindowSum μ ℱ Y (t + 1) m) _).trans ?_
    filter_upwards [h1 m] with ω hω
    rw [Pi.smul_apply, hω]
  have h5 : μ[Y t | ℱ (t - 1)] = condWindowSum μ ℱ Y t 1 := by rw [condWindowSum, windowSum_one]
  have e : blockMartingale μ ℱ Y m t = Y t + coboundary μ ℱ Y m (t + 1) +
      (-1 : ℝ) • coboundary μ ℱ Y m t + (-1 : ℝ) • blockRemainder μ ℱ Y m t := rfl
  rw [e]
  filter_upwards [condExp_add ((iY.add (iG (t + 1))).add ((iG t).smul (-1 : ℝ))) (iR.smul (-1 : ℝ))
      (ℱ (t - 1)),
    condExp_add (iY.add (iG (t + 1))) ((iG t).smul (-1 : ℝ)) (ℱ (t - 1)),
    condExp_add iY (iG (t + 1)) (ℱ (t - 1)), condExp_smul (-1 : ℝ) (coboundary μ ℱ Y m t) (ℱ (t - 1)),
    condExp_smul (-1 : ℝ) (blockRemainder μ ℱ Y m t) (ℱ (t - 1)), h2, h4]
    with ω w1 w2 w3 w4 w5 w6 w7
  rw [w1, Pi.add_apply, w2, Pi.add_apply, w3, Pi.add_apply, w4, w5, Pi.smul_apply, Pi.smul_apply, w6, w7,
    h3, h5, coboundary]
  set e' : ℕ → E := fun i => condWindowSum μ ℱ Y t i ω
  have hs : ∑ i ∈ Finset.range m, e' (i + 2) = ∑ i ∈ Finset.range m, e' (i + 1) + e' (m + 1) - e' 1 := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_range_succ (fun i => e' (i + 1)),
      Finset.sum_range_succ' (fun i => e' (i + 1))]
  change e' 1 + (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, (e' (i + 2) - e' 1) + (-1 : ℝ) • (m : ℝ)⁻¹ •
    ∑ i ∈ Finset.range m, e' (i + 1) + (-1 : ℝ) • (m : ℝ)⁻¹ • (e' (m + 1) - e' 1) = 0
  rw [Finset.sum_sub_distrib, hs, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [smul_sub, smul_add, neg_smul, one_smul, inv_smul_smul₀ hm0]
  abel

/-- The sums of the differences between `Y` and the approximating martingale differences. -/
theorem windowSum_sub_blockMartingale (m : ℕ) (t : ℤ) (v : ℕ) (ω : Ω) :
    windowSum (fun s ω => Y s ω - blockMartingale μ ℱ Y m s ω) t v ω =
      coboundary μ ℱ Y m t ω - coboundary μ ℱ Y m (t + v) ω + windowSum (blockRemainder μ ℱ Y m) t v ω := by
  simp only [windowSum_eq_sum_range]
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, blockMartingale]
    push_cast
    rw [← add_assoc]
    simp only [neg_smul, one_smul]
    abel_nf

/-- The tail of the series in the Maxwell–Woodroofe condition. -/
noncomputable def dyadicTail (δ : ℕ → ℝ) (q : ℕ) : ℝ := ∑' i, δ (i + q) / √2 ^ (i + q)

theorem tendsto_dyadicTail (δ : ℕ → ℝ) : Tendsto (dyadicTail δ) atTop (𝓝 0) :=
  tendsto_sum_nat_add fun i => δ i / √2 ^ i

theorem dyadicTail_nonneg (hδ : ∀ i, 0 ≤ δ i) (q : ℕ) : 0 ≤ dyadicTail δ q :=
  tsum_nonneg fun _ => div_nonneg (hδ _) (by positivity)

theorem sum_sqrt_two_pow_le (q : ℕ) : ∑ i ∈ Finset.range q, √2 ^ i ≤ 3 * √2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h : (4 / 3 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h0 : (0 : ℝ) < √2 ^ q := by positivity
    nlinarith

namespace IsBlockBounded

theorem δ_nonneg (h : IsBlockBounded μ ℱ Y a δ) (i : ℕ) : 0 ≤ δ i :=
  (l2Norm_nonneg _).trans (h.condExp_le i 0 0 (by positivity))

theorem l2Norm_coboundary_le (h : IsBlockBounded μ ℱ Y a δ) (q : ℕ) (t : ℤ) :
    l2Norm μ (coboundary μ ℱ Y (2 ^ q) t) ≤ δ q := by
  have hm : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
  refine (l2Norm_const_smul (memLp_finsetSum _ fun i _ => memLp_condWindowSum h.memLp t (i + 1)) _).trans_le ?_
  rw [abs_of_nonneg (inv_nonneg.2 hm.le), inv_mul_le_iff₀ hm]
  refine (l2Norm_sum_le _ fun i _ => memLp_condWindowSum h.memLp t (i + 1)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (δ q) fun i hi => h.condExp_le q t (i + 1) ?_).trans
    (by rw [Finset.card_range, nsmul_eq_mul])
  have := Finset.mem_range.1 hi
  rw [pow_succ]; omega

theorem l2Norm_blockRemainder_le (h : IsBlockBounded μ ℱ Y a δ) (q : ℕ) (t : ℤ) :
    l2Norm μ (blockRemainder μ ℱ Y (2 ^ q) t) ≤ δ q / 2 ^ q := by
  refine (l2Norm_const_smul (memLp_condWindowSum h.memLp _ _) _).trans_le ?_
  have hm : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
  rw [abs_of_nonneg (inv_nonneg.2 hm.le), inv_mul_eq_div]
  push_cast
  exact div_le_div_of_nonneg_right (h.condExp_le q _ _ (by rw [pow_succ]; have := Nat.two_pow_pos q; omega))
    (by positivity)

private theorem windowSum_windowSum_comm (Y : ℤ → Ω → E) (t : ℤ) (u m : ℕ) (ω : Ω) :
    ∑ s ∈ Finset.Ico t (t + u), windowSum Y (s + 1) m ω =
      ∑ h ∈ Finset.range m, windowSum Y (t + 1 + h) u ω := by
  have e := windowSum_eq_sum_range (fun s => windowSum Y (s + 1) m) t u ω
  rw [windowSum] at e
  rw [e]
  simp only [windowSum_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1; ring_nf

/-- The conditional means of the dyadic block sums of the remainder. -/
theorem l2Norm_condExp_windowSum_blockRemainder_le (h : IsBlockBounded μ ℱ Y a δ) (q i : ℕ) (t : ℤ) :
    l2Norm μ (μ[windowSum (blockRemainder μ ℱ Y (2 ^ q)) t (2 ^ i) | ℱ (t - 1)]) ≤
      if i < q then 2 ^ i * (δ q / 2 ^ q) else δ i := by
  have hR := memLp_blockRemainder (ℱ := ℱ) h.memLp (2 ^ q)
  split_ifs with hi
  · refine (l2Norm_condExp_le (memLp_windowSum hR _ _) _).trans ?_
    refine (l2Norm_sum_le _ fun s _ => hR s).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun s _ => h.l2Norm_blockRemainder_le q s).trans (le_of_eq ?_)
    rw [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul]
    push_cast; rfl
  · set m := 2 ^ q
    have hm : (0 : ℝ) < (m : ℝ) := by positivity
    have iW : ∀ s v, Integrable (windowSum Y s v) μ := fun s v =>
      (memLp_windowSum h.memLp s v).integrable one_le_two
    -- both sides have the same conditional mean
    have h1 : μ[windowSum (blockRemainder μ ℱ Y m) t (2 ^ i) | ℱ (t - 1)] =ᵐ[μ] fun ω => (m : ℝ)⁻¹ •
        ∑ j ∈ Finset.range m, (μ[windowSum Y (t + 1 + j) (2 ^ i) | ℱ (t - 1)]) ω := by
      have e1 : windowSum (blockRemainder μ ℱ Y m) t (2 ^ i) =
          ∑ s ∈ Finset.Ico t (t + (2 ^ i : ℕ)), blockRemainder μ ℱ Y m s := by
        ext ω; simp [windowSum]
      have e2 : ∀ s ∈ Finset.Ico t (t + (2 ^ i : ℕ)), μ[blockRemainder μ ℱ Y m s | ℱ (t - 1)] =ᵐ[μ]
          (m : ℝ)⁻¹ • μ[windowSum Y (s + 1) m | ℱ (t - 1)] := fun s hs => by
        refine (condExp_smul (m : ℝ)⁻¹ (condWindowSum μ ℱ Y (s + 1) m) _).trans ?_
        have := (Finset.mem_Ico.1 hs).1
        filter_upwards [condExp_condExp_of_le (f := windowSum Y (s + 1) m) (μ := μ)
          (ℱ.mono (show t - 1 ≤ s + 1 - 1 by omega)) (ℱ.le _)] with ω hω
        rw [Pi.smul_apply, Pi.smul_apply]
        congr 1
      have e3 := condExp_finsetSum (μ := μ) (s := Finset.Ico t (t + (2 ^ i : ℕ)))
        (fun s _ => iW (s + 1) m) (ℱ (t - 1))
      have e4 := condExp_finsetSum (μ := μ) (s := Finset.range m)
        (fun j _ => iW (t + 1 + j) (2 ^ i)) (ℱ (t - 1))
      have e5 : ∑ s ∈ Finset.Ico t (t + (2 ^ i : ℕ)), windowSum Y (s + 1) m =
          ∑ j ∈ Finset.range m, windowSum Y (t + 1 + j) (2 ^ i) := by
        ext ω
        rw [Finset.sum_apply, Finset.sum_apply]
        exact windowSum_windowSum_comm Y t (2 ^ i) m ω
      rw [e1]
      refine (condExp_finsetSum (fun s _ => (hR s).integrable one_le_two) _).trans ?_
      filter_upwards [(Finset.eventually_all _).2 e2, e3, e4] with ω w2 w3 w4
      rw [Finset.sum_apply, Finset.sum_congr rfl w2]
      simp only [Pi.smul_apply, ← Finset.smul_sum]
      congr 1
      rw [e5, w4, Finset.sum_apply] at w3
      rw [w3, Finset.sum_apply]
    rw [l2Norm_congr_ae h1]
    have mB : ∀ j ∈ Finset.range m, MemLp (μ[windowSum Y (t + 1 + j) (2 ^ i) | ℱ (t - 1)]) 2 μ := fun j _ =>
      (memLp_windowSum h.memLp _ _).condExp one_le_two
    refine (l2Norm_const_smul (memLp_finsetSum _ mB) _).trans_le ?_
    rw [abs_of_nonneg (inv_nonneg.2 hm.le), inv_mul_le_iff₀ hm]
    refine (l2Norm_sum_le _ mB).trans ((Finset.sum_le_card_nsmul _ _ (δ i) fun j _ => ?_).trans
      (by rw [Finset.card_range, nsmul_eq_mul]))
    refine (l2Norm_condExp_le_condExp (memLp_windowSum h.memLp _ _)
      (ℱ.mono (show t - 1 ≤ t + 1 + j - 1 by omega)) (ℱ.le _)).trans (h.condExp_le i _ _ ?_)
    rw [pow_succ]; have := Nat.two_pow_pos i; omega

/-- **The remainder is negligible**: the maximum of its partial sums over `n` terms is of order `√n` with a
factor that tends to zero. -/
theorem exists_windowSum_blockRemainder_le (h : IsBlockBounded μ ℱ Y a δ)
    (hs : Summable fun i => δ i / √2 ^ i) (q : ℕ) (t : ℤ) (n : ℕ) :
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧ (∀ ω, 0 ≤ g ω) ∧
      (∀ ω, ∀ k ≤ n, ‖windowSum (blockRemainder μ ℱ Y (2 ^ q)) t k ω‖ ≤ g ω) ∧
      l2Norm μ g ≤ 54 * dyadicTail δ q * √n := by
  set δ' : ℕ → ℝ := fun i => if i < q then 2 ^ i * (δ q / 2 ^ q) else δ i
  have h2 : ∀ i : ℕ, √2 ^ i * √2 ^ i = (2 : ℝ) ^ i := fun i => by
    rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
  have e1 : ∀ i, δ' (i + q) / √2 ^ (i + q) = δ (i + q) / √2 ^ (i + q) := fun i => by simp [δ']
  have hs2 : Summable fun i => δ (i + q) / √2 ^ (i + q) := (summable_nat_add_iff q).2 hs
  have hs' : Summable fun i => δ' i / √2 ^ i :=
    (summable_nat_add_iff q).1 (hs2.congr fun i => (e1 i).symm)
  have hq : δ q / √2 ^ q ≤ dyadicTail δ q := by
    have := hs2.le_tsum 0 fun i _ => div_nonneg (h.δ_nonneg _) (by positivity)
    simpa [dyadicTail] using this
  have hT := dyadicTail_nonneg h.δ_nonneg q
  have hq1 : δ q / 2 ^ q ≤ dyadicTail δ q := by
    refine le_trans ?_ hq
    refine div_le_div_of_nonneg_left (h.δ_nonneg q) (by positivity) ?_
    exact pow_le_pow_left₀ (by positivity) ((Real.sqrt_le_left (by norm_num)).2 (by norm_num)) q
  obtain ⟨g, hg, hg0, hgd, hgs⟩ := exists_windowSum_le (μ := μ) (ℱ := ℱ)
    (memLp_blockRemainder h.memLp (2 ^ q)) (stronglyMeasurable_blockRemainder (2 ^ q))
    (h.l2Norm_blockRemainder_le q) (h.l2Norm_condExp_windowSum_blockRemainder_le q) hs' t n
  refine ⟨g, hg, hg0, hgd, hgs.trans ?_⟩
  have h3 : ∑' i, δ' i / √2 ^ i ≤ 4 * dyadicTail δ q := by
    rw [← hs'.sum_add_tsum_nat_add q]
    simp only [e1]
    have h4 : ∑ i ∈ Finset.range q, δ' i / √2 ^ i ≤ 3 * (δ q / √2 ^ q) := by
      have h5 : ∀ i ∈ Finset.range q, δ' i / √2 ^ i = (δ q / 2 ^ q) * √2 ^ i := fun i hi => by
        simp only [δ', Finset.mem_range.1 hi, ite_true]
        rw [← h2 i]; field_simp
      rw [Finset.sum_congr rfl h5, ← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left (sum_sqrt_two_pow_le q)
        (div_nonneg (h.δ_nonneg q) (by positivity))).trans (le_of_eq ?_)
      rw [← h2 q]; field_simp
    change _ + dyadicTail δ q ≤ _
    linarith
  have h6 : δ q / 2 ^ q + 2 * ∑' i, δ' i / √2 ^ i ≤ 9 * dyadicTail δ q := by linarith
  calc _ ≤ 6 * √n * (9 * dyadicTail δ q) := by gcongr
    _ = _ := by ring

/-- The approximation over windows. -/
theorem l2Norm_windowSum_sub_le (h : IsBlockBounded μ ℱ Y a δ) (hs : Summable fun i => δ i / √2 ^ i) (q : ℕ)
    (t : ℤ) (v : ℕ) : l2Norm μ (windowSum (fun s ω => Y s ω - blockMartingale μ ℱ Y (2 ^ q) s ω) t v) ≤
      2 * δ q + 54 * dyadicTail δ q * √v := by
  obtain ⟨g, hg, hg0, hgd, hgs⟩ := h.exists_windowSum_blockRemainder_le hs q t v
  have mG := memLp_coboundary (ℱ := ℱ) h.memLp (2 ^ q)
  have mR := memLp_windowSum (memLp_blockRemainder (ℱ := ℱ) h.memLp (2 ^ q)) t v
  have e : windowSum (fun s ω => Y s ω - blockMartingale μ ℱ Y (2 ^ q) s ω) t v = fun ω =>
      (coboundary μ ℱ Y (2 ^ q) t ω + (-1 : ℝ) • coboundary μ ℱ Y (2 ^ q) (t + v) ω) +
        windowSum (blockRemainder μ ℱ Y (2 ^ q)) t v ω := by
    ext ω; rw [windowSum_sub_blockMartingale]; simp only [neg_smul, one_smul]; abel
  rw [e]
  have h1 := l2Norm_add_le (f := fun ω => coboundary μ ℱ Y (2 ^ q) t ω +
    (-1 : ℝ) • coboundary μ ℱ Y (2 ^ q) (t + v) ω) ((mG t).add ((mG (t + v)).const_smul (-1 : ℝ))) mR
  have h2 := l2Norm_add_le (mG t) (g := fun ω => (-1 : ℝ) • coboundary μ ℱ Y (2 ^ q) (t + v) ω)
    ((mG (t + v)).const_smul (-1 : ℝ))
  have h3 := l2Norm_const_smul (mG (t + v)) (-1 : ℝ)
  rw [abs_neg, abs_one, one_mul] at h3
  have h4 := l2Norm_mono mR hg fun ω => (hgd ω v le_rfl).trans (le_abs_self _)
  linarith [h.l2Norm_coboundary_le q t, h.l2Norm_coboundary_le q (t + v)]

end IsBlockBounded

end Row

/-! ### Arrays -/

section Array

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {K : ι → ℕ} {c : ι → ℝ} {S : ℝ} {δ : ℕ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {X : ∀ n, ℤ → Ω n → E}

/-- **The nonstationary Maxwell–Woodroofe condition.** The variables `X n t`, `0 ≤ t < K n`, are adapted to
`ℱ n` and have `L²` norms of at most `c n`, where `K n * c n ^ 2 ≤ S` and `c n → 0`. The conditional means of
the sums over the dyadic blocks inside `[0, K n)` have `L²` norms of at most `c n * δ i` for blocks of
length `2 ^ i`, where `∑ᵢ δ i / √2 ^ i < ∞`. The variables satisfy the Lindeberg condition. -/
structure IsMaxwellWoodroofe (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℤ (mΩ n))
    (K : ι → ℕ) (c : ι → ℝ) (S : ℝ) (δ : ℕ → ℝ) (X : ∀ n, ℤ → Ω n → E) : Prop where
  c_nonneg : ∀ n, 0 ≤ c n
  tendsto_c : Tendsto c l (𝓝 0)
  mul_sq_le : ∀ n, K n * c n ^ 2 ≤ S
  δ_nonneg : ∀ i, 0 ≤ δ i
  summable : Summable fun i => δ i / √2 ^ i
  memLp : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), MemLp (X n t) 2 (μ n)
  stronglyMeasurable : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), StronglyMeasurable[ℱ n t] (X n t)
  l2Norm_le : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), l2Norm (μ n) (X n t) ≤ c n
  condExp_le : ∀ n (i : ℕ) (t : ℤ), 0 ≤ t → t + 2 ^ i ≤ K n →
    l2Norm (μ n) ((μ n)[fun ω => ∑ s ∈ Finset.Ico t (t + 2 ^ i), X n s ω | ℱ n (t - 1)]) ≤ c n * δ i
  lindeberg : ∀ ε > 0, ∀ η > 0, ∀ᶠ n in l,
    ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (X n t) ≤ η

/-- The row extended by zero. -/
noncomputable def zeroPaddedIntRow {Ω : Type*} (K : ℕ) (X : ℤ → Ω → E) (t : ℤ) : Ω → E :=
  if t ∈ Finset.Ico 0 (K : ℤ) then X t else fun _ => 0

theorem zeroPaddedIntRow_of_mem {Ω : Type*} {K : ℕ} {X : ℤ → Ω → E} {t : ℤ} (h : t ∈ Finset.Ico 0 (K : ℤ)) :
    zeroPaddedIntRow K X t = X t := ite_eq_left h

theorem zeroPaddedIntRow_of_notMem {Ω : Type*} {K : ℕ} {X : ℤ → Ω → E} {t : ℤ}
    (h : t ∉ Finset.Ico 0 (K : ℤ)) : zeroPaddedIntRow K X t = fun _ => 0 := ite_eq_right h

/-- The sums of `δ` over the dyadic lengths up to `2 ^ i`. -/
noncomputable def dyadicSum (δ : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ Finset.range (i + 1), δ j

theorem summable_dyadicSum (hδ : ∀ i, 0 ≤ δ i) (hs : Summable fun i => δ i / √2 ^ i) :
    Summable fun i => dyadicSum δ i / √2 ^ i := by
  have h1 : Summable fun i : ℕ => ((√2)⁻¹) ^ i := by
    refine summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ ?_)
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 := summable_norm_sum_mul_range_of_summable_norm hs.norm h1.norm
  refine h2.congr fun i => ?_
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (div_nonneg (hδ j) (by positivity))
    (by positivity)), dyadicSum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h3 : √2 ^ i = √2 ^ j * √2 ^ (i - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  rw [h3, inv_pow, ← div_eq_mul_inv, div_div]

namespace IsMaxwellWoodroofe

theorem memLp_zeroPaddedIntRow (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X) (n : ι) (t : ℤ) :
    MemLp (zeroPaddedIntRow (K n) (X n) t) 2 (μ n) := by
  by_cases h : t ∈ Finset.Ico 0 (K n : ℤ)
  · rw [zeroPaddedIntRow_of_mem h]; exact hX.memLp n t h
  · rw [zeroPaddedIntRow_of_notMem h]; exact MemLp.zero'

theorem windowSum_zeroPaddedIntRow (n : ι) {t : ℤ} {v : ℕ} (h0 : 0 ≤ t) (hv : t + v ≤ K n) :
    windowSum (zeroPaddedIntRow (K n) (X n)) t v = windowSum (X n) t v := by
  ext ω
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [zeroPaddedIntRow_of_mem]
  simp only [Finset.mem_Ico] at hs ⊢; omega

theorem isBlockBounded (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X) (n : ι) :
    IsBlockBounded (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (c n) fun i => c n * dyadicSum δ i where
  memLp := hX.memLp_zeroPaddedIntRow n
  stronglyMeasurable t := by
    by_cases h : t ∈ Finset.Ico 0 (K n : ℤ)
    · rw [zeroPaddedIntRow_of_mem h]; exact hX.stronglyMeasurable n t h
    · rw [zeroPaddedIntRow_of_notMem h]; exact stronglyMeasurable_const
  l2Norm_le t := by
    by_cases h : t ∈ Finset.Ico 0 (K n : ℤ)
    · rw [zeroPaddedIntRow_of_mem h]; exact hX.l2Norm_le n t h
    · rw [zeroPaddedIntRow_of_notMem h, l2Norm_zero]; exact hX.c_nonneg n
  condExp_le i t v hv := by
    have hm := hX.memLp_zeroPaddedIntRow n
    have hc := hX.c_nonneg n
    -- the part of the window inside the row
    have h1 : ∀ (u : ℕ) (r : ℤ), u < 2 ^ (i + 1) → 0 ≤ r → r + u ≤ K n →
        l2Norm (μ n) ((μ n)[windowSum (zeroPaddedIntRow (K n) (X n)) r u | ℱ n (r - 1)]) ≤ c n * dyadicSum δ i := by
      intro u r hu hr hrK
      have := l2Norm_condExp_windowSum_le (ℱ := ℱ n) hm (δ := fun j => c n * δ j)
        (fun j => mul_nonneg hc (hX.δ_nonneg j)) (fun j r hr hrK => by
          rw [windowSum_zeroPaddedIntRow n hr (by push_cast; exact hrK)]
          have := hX.condExp_le n j r hr hrK
          unfold windowSum
          push_cast
          exact this) i u r hu hr hrK
      rwa [← Finset.mul_sum] at this
    obtain ⟨u, r, hur, hr0, hrK, htr, e⟩ : ∃ (u : ℕ) (r : ℤ), u ≤ v ∧ 0 ≤ r ∧ (u = 0 ∨ r + u ≤ K n) ∧
        t ≤ r ∧ windowSum (zeroPaddedIntRow (K n) (X n)) t v = windowSum (zeroPaddedIntRow (K n) (X n)) r u := by
      refine ⟨(min (K n : ℤ) (t + v) - max 0 t).toNat, max 0 t, by omega, le_max_left _ _, by omega,
        le_max_right _ _, ?_⟩
      ext ω
      refine (Finset.sum_subset (fun s hs => ?_) fun s hs hs' => ?_).symm
      · simp only [Finset.mem_Ico] at hs ⊢; omega
      · rw [zeroPaddedIntRow_of_notMem]
        simp only [Finset.mem_Ico] at hs hs' ⊢; omega
    rw [e]
    have h0 : 0 ≤ c n * dyadicSum δ i :=
      mul_nonneg hc (Finset.sum_nonneg fun j _ => hX.δ_nonneg j)
    rcases hrK with rfl | hrK
    · rw [windowSum_zero, condExp_zero]; exact l2Norm_zero.trans_le h0
    · exact (l2Norm_condExp_le_condExp (memLp_windowSum hm r u) ((ℱ n).mono (by omega)) ((ℱ n).le _)).trans
        (h1 u r (hur.trans_lt hv) hr0 hrK)

theorem summable_mul_dyadicSum (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X) (n : ι) :
    Summable fun i => c n * dyadicSum δ i / √2 ^ i :=
  ((summable_dyadicSum hX.δ_nonneg hX.summable).mul_left (c n)).congr fun i => by ring

theorem dyadicTail_mul (n : ι) (q : ℕ) :
    dyadicTail (fun i => c n * dyadicSum δ i) q = c n * dyadicTail (dyadicSum δ) q := by
  rw [dyadicTail, dyadicTail, ← tsum_mul_left]
  exact tsum_congr fun i => by ring

theorem isLindeberg (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X) :
    IsLindeberg l μ fun n => zeroPaddedIntRow (K n) (X n) where
  memLp := hX.memLp_zeroPaddedIntRow
  sum_le ε hε η hη := by
    filter_upwards [hX.lindeberg ε hε η hη] with n hn J
    refine le_trans ?_ hn
    rw [← Finset.sum_filter_add_sum_filter_not J (· ∈ Finset.Ico 0 (K n : ℤ))]
    have h1 : ∑ t ∈ J.filter (· ∉ Finset.Ico 0 (K n : ℤ)),
        tailSecondMoment (μ n) ε (zeroPaddedIntRow (K n) (X n) t) = 0 := Finset.sum_eq_zero fun t ht => by
      rw [zeroPaddedIntRow_of_notMem (Finset.mem_filter.1 ht).2]; simp [tailSecondMoment]
    rw [h1, add_zero, Finset.sum_congr rfl fun t ht => by
      rw [zeroPaddedIntRow_of_mem (Finset.mem_filter.1 ht).2]]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => (Finset.mem_filter.1 ht).2)
      fun _ _ _ => tailSecondMoment_nonneg _ _ _

/-- The Lindeberg property of the conditional means of block sums. -/
theorem _root_.FunctionalLimit.IsLindeberg.condWindowSum {Y : ∀ n, ℤ → Ω n → E} (hY : IsLindeberg l μ Y)
    (v : ℕ) : IsLindeberg l μ fun n t => condWindowSum (μ n) (ℱ n) (Y n) t v := by
  have h1 : IsLindeberg l μ fun n t ω => ∑ i ∈ Finset.range v, Y n (t + i) ω :=
    .finsetSum _ fun i _ => hY.shift i
  have h2 := h1.condExp fun n t => ℱ n (t - 1)
  simp only [← windowSum_eq_sum_range] at h2
  exact h2

theorem _root_.FunctionalLimit.IsLindeberg.coboundary {Y : ∀ n, ℤ → Ω n → E} (hY : IsLindeberg l μ Y)
    (m : ℕ) : IsLindeberg l μ fun n => coboundary (μ n) (ℱ n) (Y n) m :=
  (IsLindeberg.finsetSum _ fun i _ => hY.condWindowSum (i + 1)).const_smul _

theorem _root_.FunctionalLimit.IsLindeberg.blockMartingale {Y : ∀ n, ℤ → Ω n → E}
    (hY : IsLindeberg l μ Y) (m : ℕ) :
    IsLindeberg l μ fun n => blockMartingale (μ n) (ℱ n) (Y n) m :=
  ((hY.add ((hY.coboundary m).shift 1)).add ((hY.coboundary m).const_smul (-1))).add
    ((((hY.condWindowSum m).shift 1).const_smul (m : ℝ)⁻¹).const_smul (-1))

/-- **Martingale approximation under the Maxwell–Woodroofe condition.** -/
theorem isMartingaleApproxArray (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X) :
    IsMartingaleApproxArray l μ ℱ K c S (6 * (1 + 2 * ∑' i, dyadicSum δ i / √2 ^ i))
      (fun q => 2 * (2 * dyadicSum δ q) ^ 2) (fun q => 2 * (54 * dyadicTail (dyadicSum δ) q) ^ 2) X
      fun q n => blockMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q) := by
  have hd0 : ∀ i, 0 ≤ dyadicSum δ i := fun i => Finset.sum_nonneg fun j _ => hX.δ_nonneg j
  have hT0 := dyadicTail_nonneg hd0
  have hT : Tendsto (fun q => 2 * (54 * dyadicTail (dyadicSum δ) q) ^ 2) atTop (𝓝 0) := by
    simpa using (((tendsto_dyadicTail (dyadicSum δ)).const_mul 54).pow 2).const_mul 2
  have hB := hX.isBlockBounded
  have hwin : ∀ (q : ℕ) n (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ K n →
      windowSum (fun s ω => X n s ω - blockMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q) s ω) t v =
      windowSum (fun s ω => zeroPaddedIntRow (K n) (X n) s ω -
        blockMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q) s ω) t v := fun q n t v h0 hv => by
    ext ω
    refine Finset.sum_congr rfl fun s hs => ?_
    beta_reduce
    rw [zeroPaddedIntRow_of_mem (t := s)]
    simp only [Finset.mem_Ico] at hs ⊢; omega
  refine
  { c_nonneg := hX.c_nonneg
    tendsto_c := hX.tendsto_c
    mul_sq_le := hX.mul_sq_le
    τ_nonneg := by
      have : 0 ≤ ∑' i, dyadicSum δ i / √2 ^ i := tsum_nonneg fun i => div_nonneg (hd0 i) (by positivity)
      positivity
    C_nonneg := fun q => by positivity
    ρ_nonneg := fun q => by positivity
    tendsto_ρ := hT
    memLp := hX.memLp
    isMartingaleDifference := fun q n =>
      { memLp := fun t _ => memLp_blockMartingale (hB n).memLp _ t
        stronglyMeasurable := fun t _ => by
          rw [add_zero]; exact stronglyMeasurable_blockMartingale (hB n).stronglyMeasurable _ t
        condExp_eq_zero := fun t _ => by
          rw [add_zero]; exact condExp_blockMartingale (hB n).memLp (by positivity) t }
    lindeberg := fun q ε hε η hη =>
      ((hX.isLindeberg.blockMartingale (2 ^ q)).sum_le ε hε η hη).mono fun n hn => hn _
    windowSum_le := fun n t v h0 hv => ?_
    windowSum_sub_le := fun q n t v h0 hv => ?_
    tendsto_sup := fun ε hε δ' hδ' => ?_ }
  · -- windows of the variables
    obtain ⟨g, hg, hg0, hgd, hgs⟩ := exists_windowSum_le (hB n).memLp (hB n).stronglyMeasurable
      (hB n).l2Norm_le (fun i t => (hB n).condExp_le i t (2 ^ i)
        (by rw [pow_succ]; have := Nat.two_pow_pos i; omega)) (hX.summable_mul_dyadicSum n) t v
    rw [← windowSum_zeroPaddedIntRow n h0 hv]
    refine (l2Norm_mono (memLp_windowSum (hB n).memLp t v) hg fun ω =>
      (hgd ω v le_rfl).trans (le_abs_self _)).trans (hgs.trans (le_of_eq ?_))
    have : ∑' i, c n * dyadicSum δ i / √2 ^ i = c n * ∑' i, dyadicSum δ i / √2 ^ i := by
      rw [← tsum_mul_left]; exact tsum_congr fun i => by ring
    rw [this]; ring
  · -- windows of the differences
    rw [hwin q n t v h0 hv]
    refine ((hB n).l2Norm_windowSum_sub_le (hX.summable_mul_dyadicSum n) q t v).trans ?_
    rw [dyadicTail_mul]
    have h1 : 2 * dyadicSum δ q + 54 * dyadicTail (dyadicSum δ) q * √v ≤
        √(2 * (2 * dyadicSum δ q) ^ 2 + 2 * (54 * dyadicTail (dyadicSum δ) q) ^ 2 * v) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) v)
      nlinarith [sq_nonneg (2 * dyadicSum δ q - 54 * dyadicTail (dyadicSum δ) q * √v)]
    calc _ = c n * (2 * dyadicSum δ q + 54 * dyadicTail (dyadicSum δ) q * √v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (hX.c_nonneg n)
  · -- the partial sums
    obtain ⟨δ₁, hδ₁, hδδ⟩ : ∃ δ₁ : ℝ≥0∞, 0 < δ₁ ∧ δ₁ + δ₁ ≤ δ' :=
      ⟨δ' / 2, ENNReal.half_pos hδ'.ne', (ENNReal.add_halves δ').le⟩
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ₁ := by
      obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ₁
      exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
    have hε3 : 0 < ε / 3 := by positivity
    have h1 : Tendsto (fun q => (54 * dyadicTail (dyadicSum δ) q) ^ 2 * S) atTop (𝓝 0) := by
      simpa using (((tendsto_dyadicTail (dyadicSum δ)).const_mul 54).pow 2).mul_const S
    filter_upwards [h1.eventually (ge_mem_nhds (show 0 < r * (ε / 3) ^ 2 by positivity))] with q hq
    filter_upwards [ENNReal.tendsto_nhds_zero.1 ((hX.isLindeberg.coboundary (ℱ := ℱ)
      (2 ^ q)).tendsto_measure_exists_le (fun n => Finset.Icc 0 (K n : ℤ)) hε3) δ₁ hδ₁] with n hn
    obtain ⟨g, hg, hg0, hgd, hgs⟩ := (hB n).exists_windowSum_blockRemainder_le
      (hX.summable_mul_dyadicSum n) q 0 (K n)
    have b1 : ∫ ω, g ω ^ 2 ∂μ n ≤ r * (ε / 3) ^ 2 := by
      have h2 := integral_norm_sq_le_of_l2Norm_le hg hgs
      simp only [Real.norm_eq_abs, sq_abs] at h2
      refine h2.trans (le_trans ?_ hq)
      rw [dyadicTail_mul]
      calc _ = (54 * dyadicTail (dyadicSum δ) q) ^ 2 * (√(K n) ^ 2 * c n ^ 2) := by ring
        _ ≤ _ := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          exact mul_le_mul_of_nonneg_left (hX.mul_sq_le n) (sq_nonneg _)
    have b2 := (measure_ge_le_of_integral_sq_le hg hε3 b1).trans
      ((ENNReal.ofReal_le_ofReal (by rw [mul_div_cancel_right₀ _ (by positivity)])).trans hr)
    refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
      ((add_le_add hn b2).trans hδδ))
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
    obtain ⟨k, hk, hωk⟩ := hω
    rw [hwin q n 0 k le_rfl (by simpa using hk), windowSum_sub_blockMartingale, zero_add] at hωk
    have g1 := hcon.1 0 (Finset.mem_Icc.2 ⟨le_rfl, by positivity⟩)
    have g2 := hcon.1 k (Finset.mem_Icc.2 ⟨by positivity, by exact_mod_cast hk⟩)
    have g3 := (hgd ω k hk).trans_lt hcon.2
    have g4 := norm_add_le (coboundary (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q) 0 ω -
      coboundary (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q) k ω)
      (windowSum (blockRemainder (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q)) 0 k ω)
    have g5 := norm_sub_le (coboundary (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q) 0 ω)
      (coboundary (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (2 ^ q) k ω)
    linarith

end IsMaxwellWoodroofe

end Array

/-! ### The functional central limit theorem -/

section Limit

/-- **Functional central limit theorem under the nonstationary Maxwell–Woodroofe condition, stable form.**
Suppose that, for every `t` and `v`, the Bartlett estimators of the long-run variance of `⟪v, X n s⟫`,
`s < T n t`, converge in probability to `Q t v`, first in `n` and then in the number of lags. The variance
process `Q` can be random; it is measurable for the limit σ-field and has continuous paths. Then every
continuous process that is uniformly close in probability to `t ↦ ∑_{s < T n t} X n s` converges in
`C([0, 1], E)`, stably relative to the limit σ-field, to the Gaussian martingale with variance process
`Q`. -/
theorem IsMaxwellWoodroofe.stableTendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : ι → Filtration ℤ mΩ}
    {K : ι → ℕ} {c : ι → ℝ} {S : ℝ} {δ : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ι → ℤ → Ω → E} (hX : IsMaxwellWoodroofe l (fun _ => μ) ℱ K c S δ X)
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
    StableTendsto μ Z l κ :=
  hX.isMartingaleApproxArray.stableTendsto hT hQm hQc hQ hκ hZm hZ

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {K : ι → ℕ} {c : ι → ℝ} {S : ℝ} {δ : ℕ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ∀ n, ℤ → Ω n → E} {u : ι → C(unitInterval, ℝ)}

/-- **Functional central limit theorem under the nonstationary Maxwell–Woodroofe condition, weak form.**
The rows can be defined on different probability spaces, and the variance function `Q` is not random. -/
theorem IsMaxwellWoodroofe.tendstoInDistribution [l.IsCountablyGenerated]
    (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X)
    {T : ι → unitInterval → ℕ} (hT : ∀ n, Monotone (T n)) {Q : unitInterval → E → ℝ}
    (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, HasLongRunLimit l μ (fun n => (Finset.Ico 0 (K n : ℤ)).filter (· < (T n t : ℤ))) X
      (directionForm v) fun _ _ => Q t v)
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q)
    {Z : ∀ n, Ω n → C(unitInterval, E)} (hZm : ∀ n, AEMeasurable (Z n) (μ n))
    (hZ : ∀ ε > 0, Tendsto (fun n => μ n {ω | ∃ t, ε ≤
      dist (Z n ω t) (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) (T n t))}) l (𝓝 0)) :
    TendstoInDistribution Z l id μ ν :=
  hX.isMartingaleApproxArray.tendstoInDistribution hT hQc hQ hν hZm hZ

/-- The interpolated path is uniformly close in probability to the partial sums. -/
theorem IsMaxwellWoodroofe.tendsto_measure_interpolatedProcess (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ∃ t, ε ≤ dist (interpolatedProcess (fun j => X n j ω) (K n) (u n) t)
      (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) ⌊u n t⌋₊)}) l (𝓝 0) :=
  tendsto_measure_interpolatedProcess_of_max (fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hX.isLindeberg.tendsto_measure_exists_le (fun n => Finset.Ico 0 (K n : ℤ)) hε)
      (fun _ => zero_le) fun n => measure_mono fun ω ⟨t, ht, h⟩ => ⟨t, ht, by
        rwa [zeroPaddedIntRow_of_mem ht]⟩) hu hu0 huK hε

/-- **Functional central limit theorem for interpolated partial sums** of random vectors under the
nonstationary Maxwell–Woodroofe condition. -/
theorem IsMaxwellWoodroofe.tendstoInDistribution_interpolatedProcess [l.IsCountablyGenerated]
    (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {Q : unitInterval → E → ℝ} (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, HasLongRunLimit l μ (fun n => Finset.Ico 0 (⌊u n t⌋₊ : ℤ)) X (directionForm v)
      fun _ _ => Q t v)
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q) :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l id μ ν := by
  refine hX.tendstoInDistribution (T := fun n t => ⌊u n t⌋₊) (fun n s t hst => Nat.floor_mono (hu n hst))
    hQc (fun t v => ?_) hν (fun n => aemeasurable_interpolatedProcess (X := fun j => X n j) (fun j hj =>
      (hX.memLp n j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).aestronglyMeasurable) _)
    fun ε hε => hX.tendsto_measure_interpolatedProcess hu hu0 huK hε
  simpa only [filter_Ico_lt (floor_clock_le (hu _) (huK _) t)] using hQ t v

variable {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω'} [IsProbabilityMeasure P]

/-- **Functional central limit theorem for interpolated partial sums** of real arrays under the
nonstationary Maxwell–Woodroofe condition. The limit is `W ∘ η`, where `η t` is the limit of the long-run
variances up to `⌊u n t⌋₊`. -/
theorem IsMaxwellWoodroofe.tendstoInDistribution_interpolatedProcess_timeChange [l.IsCountablyGenerated]
    {X : ∀ n, ℤ → Ω n → ℝ} (hX : IsMaxwellWoodroofe l μ ℱ K c S δ X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {η : unitInterval → ℝ≥0} (hηc : Continuous η) (hηm : Monotone η)
    (hQ : ∀ t, HasLongRunLimit l μ (fun n => Finset.Ico 0 (⌊u n t⌋₊ : ℤ)) X (ContinuousLinearMap.mul ℝ ℝ)
      fun _ _ => (η t : ℝ))
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l
      (fun ω' => (⟨fun t => W (η t) ω', (hWc ω').comp hηc⟩ : C(unitInterval, ℝ))) μ P := by
  refine hX.isMartingaleApproxArray.tendstoInDistribution_timeChange (T := fun n t => ⌊u n t⌋₊)
    (fun n s t hst => Nat.floor_mono (hu n hst)) hηc hηm (fun t => ?_) hW hWm hWc
    (fun n => aemeasurable_interpolatedProcess (X := fun j => X n j) (fun j hj =>
      (hX.memLp n j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).aestronglyMeasurable) _)
    fun ε hε => hX.tendsto_measure_interpolatedProcess hu hu0 huK hε
  simpa only [filter_Ico_lt (floor_clock_le (hu _) (huK _) t)] using hQ t

end Limit

end FunctionalLimit
