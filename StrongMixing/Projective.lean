/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Maximal
import FunctionalLimit.RhoMixingFCLT

/-!
# Functional central limit theorem under a projective condition

Let `X n t`, `0 ≤ t < K n`, be square-integrable random vectors adapted to filtrations `ℱ n`, not
necessarily stationary, with the Lindeberg condition. Suppose that the sums of
`E[‖E[X n t | ℱ n (t - q)]‖ ‖E[X n s | ℱ n (t - q)]‖]` over `s ≥ t` are at most `c n ^ 2 * ρ q`, where
`K n * c n ^ 2` is bounded and `ρ q → 0`. This file approximates the partial sums by martingales and
derives the functional central limit theorem.

The condition concerns products, not norms. It is close to the one of Dedecker and Rio (2000), who ask, for
stationary sequences, that `X 0 * E[X s | ℱ 0]` be summable in `L¹`. It gives the best condition that is known for
strongly mixing sequences, which the Maxwell–Woodroofe condition of `FunctionalLimit.MaxwellWoodroofe`
does not.

## Main definitions

* `IsProjectiveArray`: the conditions on the array.

## Main results

* `IsProjectiveArray.isMartingaleApproxArray`: the martingale approximation. The theorems of
  `FunctionalLimit.MartingaleApprox` apply to it.
* `IsProjectiveArray.tendstoInDistribution_interpolatedProcess`: the functional central limit theorem for
  the interpolated partial sums.
-/

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Topology LongRunVariance MartingaleLimit FunctionalLimit
open scoped InnerProductSpace ENNReal NNReal

namespace StrongMixing

/-! ### One row -/

section Row

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → E} {a : ℝ} {ρ : ℕ → ℝ}

/-- The conditions on one row that is defined for all times. -/
structure IsProjectiveRow (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (a : ℝ) (ρ : ℕ → ℝ) (X : ℤ → Ω → E) :
    Prop where
  memLp : ∀ t, MemLp (X t) 2 μ
  stronglyMeasurable : ∀ t, StronglyMeasurable[ℱ t] (X t)
  sum_le : ∀ (q : ℕ) (t : ℤ) (v : ℕ), ∑ i ∈ Finset.range v,
    ∫ ω, ‖(μ[X t | ℱ (t - q)]) ω‖ * ‖(μ[X (t + i) | ℱ (t - q)]) ω‖ ∂μ ≤ a ^ 2 * ρ q

/-- The filtration `i ↦ ℱ (t + i)` on the natural numbers. -/
def shiftFiltration (ℱ : Filtration ℤ mΩ) (t : ℤ) : Filtration ℕ mΩ where
  seq i := ℱ (t + i)
  mono' _ _ h := ℱ.mono (by omega)
  le' _ := ℱ.le _

/-- The conditional means `E[X t | ℱ (t - q)]`. -/
noncomputable def laggedPrediction (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → E) (q : ℕ) (t : ℤ) : Ω → E :=
  μ[X t | ℱ (t - q)]

/-- The sum of the predictions of the next `q` variables. -/
noncomputable def sumPredictions (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → E) (q : ℕ) (t : ℤ) (ω : Ω) :
    E := ∑ j ∈ Finset.range q, (μ[X (t + 1 + j) | ℱ t]) ω

/-- The martingale differences that use the next `q` variables. -/
noncomputable def projectiveMartingale (μ : Measure Ω) (ℱ : Filtration ℤ mΩ) (X : ℤ → Ω → E) (q : ℕ)
    (t : ℤ) (ω : Ω) : E :=
  X t ω + sumPredictions μ ℱ X q t ω - sumPredictions μ ℱ X q (t - 1) ω - laggedPrediction μ ℱ X (q + 1) (t + q) ω

theorem windowSum_sub_projectiveMartingale (q : ℕ) (t : ℤ) (v : ℕ) (ω : Ω) :
    windowSum (fun s ω => X s ω - projectiveMartingale μ ℱ X q s ω) t v ω =
      sumPredictions μ ℱ X q (t - 1) ω - sumPredictions μ ℱ X q (t + v - 1) ω +
        ∑ i ∈ Finset.range v, laggedPrediction μ ℱ X (q + 1) (t + q + i) ω := by
  rw [windowSum_eq_sum_range]
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, projectiveMartingale]
    rw [show t + (v : ℤ) + q = t + q + v by ring, show t + ((v + 1 : ℕ) : ℤ) - 1 = t + v by push_cast; ring]
    abel

namespace IsProjectiveRow

theorem memLp_sumPredictions (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ) : MemLp (sumPredictions μ ℱ X q t) 2 μ :=
  memLp_finsetSum _ fun _ _ => (hX.memLp _).condExp one_le_two

theorem memLp_laggedPrediction (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ) : MemLp (laggedPrediction μ ℱ X q t) 2 μ :=
  (hX.memLp _).condExp one_le_two

theorem stronglyMeasurable_sumPredictions (q : ℕ) (t : ℤ) : StronglyMeasurable[ℱ t] (sumPredictions μ ℱ X q t) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ _ => stronglyMeasurable_condExp

/-- The second moments and the projective sum of the predictions at the lag `q`. -/
theorem sum_laggedPrediction_le (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∫ ω, ‖laggedPrediction μ ℱ X q (t + i) ω‖ ^ 2 ∂μ +
      projectiveSum μ (shiftFiltration ℱ (t - q)) (fun i => laggedPrediction μ ℱ X q (t + i)) n ≤
        n * (a ^ 2 * ρ q) := by
  set A : ℕ → ℕ → ℝ := fun j i => ∫ ω, ‖(μ[X (t + j) | ℱ (t + j - q)]) ω‖ *
    ‖(μ[X (t + j + i) | ℱ (t + j - q)]) ω‖ ∂μ with hA
  have h0 : ∀ j i, 0 ≤ A j i := fun j i => integral_nonneg fun _ => by positivity
  have h1 : ∀ j : ℕ, ∫ ω, ‖laggedPrediction μ ℱ X q (t + j) ω‖ ^ 2 ∂μ = A j 0 := fun j => by
    simp only [hA, laggedPrediction, sq, Nat.cast_zero, add_zero]
  have h2 : projectiveSum μ (shiftFiltration ℱ (t - q)) (fun i => laggedPrediction μ ℱ X q (t + i)) n =
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico (j + 1) n, A j (k - j) := by
    rw [projectiveSum, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ (fun _ _ => rfl)
      (fun _ _ => rfl) ?_
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico]; omega
    · rintro ⟨k, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have e1 : (shiftFiltration ℱ (t - q)) j = ℱ (t + j - q) := by
        change ℱ (t - q + j) = _; congr 1; ring
      have e2 : t + (j : ℤ) + ((k - j : ℕ) : ℤ) = t + k := by omega
      refine integral_congr_ae ?_
      filter_upwards [condExp_condExp_of_le (f := X (t + k)) (μ := μ)
        (ℱ.mono (show t + (j : ℤ) - q ≤ t + k - q by omega)) (ℱ.le _)] with ω hω
      simp only [laggedPrediction, e1, e2, hω]
  rw [h2, ← Finset.sum_add_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (a ^ 2 * ρ q) fun j hj => ?_).trans (by simp)
  have hj := Finset.mem_range.1 hj
  rw [h1]
  refine le_trans (le_of_eq ?_) (hX.sum_le q (t + j) (n - j))
  rw [Finset.sum_Ico_eq_sum_range, show n - j = (n - (j + 1)) + 1 by omega, Finset.sum_range_succ',
    add_comm]
  exact congrArg₂ _ (Finset.sum_congr rfl fun i _ => by rw [show j + 1 + i - j = i + 1 by omega]) rfl

theorem integral_norm_sum_laggedPrediction_sq_le (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ) (n : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range n, laggedPrediction μ ℱ X q (t + i) ω‖ ^ 2 ∂μ ≤ 2 * (n * (a ^ 2 * ρ q)) := by
  have h1 := integral_norm_sum_sq_le (𝒢 := shiftFiltration ℱ (t - q)) (fun i => hX.memLp_laggedPrediction q (t + i))
    (fun i => by
      have : (shiftFiltration ℱ (t - q)) i = ℱ (t + i - q) := by
        change ℱ (t - q + i) = _; congr 1; ring
      rw [this]; exact stronglyMeasurable_condExp) n
  have h2 := hX.sum_laggedPrediction_le q t n
  have h3 : 0 ≤ ∑ i ∈ Finset.range n, ∫ ω, ‖laggedPrediction μ ℱ X q (t + i) ω‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith

theorem exists_sum_laggedPrediction_sq_le [FiniteDimensional ℝ E] (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ)
    (n : ℕ) : ∃ g : Ω → ℝ, Integrable g μ ∧
      (∀ ω, ∀ k ≤ n, ‖∑ i ∈ Finset.range k, laggedPrediction μ ℱ X q (t + i) ω‖ ^ 2 ≤ g ω) ∧
        ∫ ω, g ω ∂μ ≤ Module.finrank ℝ E * (24 * (n * (a ^ 2 * ρ q))) := by
  obtain ⟨g, hg, h1, h2⟩ := exists_forall_norm_sum_sq_le (𝒢 := shiftFiltration ℱ (t - q))
    (fun i => hX.memLp_laggedPrediction q (t + i)) (fun i => by
      have : (shiftFiltration ℱ (t - q)) i = ℱ (t + i - q) := by
        change ℱ (t - q + i) = _; congr 1; ring
      rw [this]; exact stronglyMeasurable_condExp) n
  refine ⟨g, hg, h1, h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have h2 := hX.sum_laggedPrediction_le q t n
  have h3 : 0 ≤ ∑ i ∈ Finset.range n, ∫ ω, ‖laggedPrediction μ ℱ X q (t + i) ω‖ ^ 2 ∂μ :=
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  linarith

theorem laggedPrediction_zero (hX : IsProjectiveRow μ ℱ a ρ X) (t : ℤ) : laggedPrediction μ ℱ X 0 t = X t := by
  rw [laggedPrediction, Nat.cast_zero, sub_zero]
  exact condExp_of_stronglyMeasurable (ℱ.le _) (hX.stronglyMeasurable t)
    ((hX.memLp t).integrable one_le_two)

theorem l2Norm_le (hX : IsProjectiveRow μ ℱ a ρ X) (ha : 0 ≤ a) (hρ : ∀ q, 0 ≤ ρ q) (t : ℤ) :
    l2Norm μ (X t) ≤ a * √(ρ 0) := by
  refine l2Norm_le_of_integral_le (hX.memLp t) (by positivity) ?_
  have := hX.sum_le 0 t 1
  have e := hX.laggedPrediction_zero t
  rw [laggedPrediction, Nat.cast_zero] at e
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, e, ← sq] at this
  rwa [mul_pow, Real.sq_sqrt (hρ 0)]

theorem l2Norm_windowSum_le (hX : IsProjectiveRow μ ℱ a ρ X) (ha : 0 ≤ a) (hρ : ∀ q, 0 ≤ ρ q) (t : ℤ)
    (v : ℕ) : l2Norm μ (windowSum X t v) ≤ a * (√(2 * ρ 0) * √v) := by
  refine l2Norm_le_of_integral_le (memLp_windowSum hX.memLp t v) (by positivity) ?_
  have h1 := hX.integral_norm_sum_laggedPrediction_sq_le 0 t v
  simp only [hX.laggedPrediction_zero] at h1
  simp only [windowSum_eq_sum_range]
  refine h1.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by have := hρ 0; positivity)]
  ring

theorem l2Norm_sumPredictions_le (hX : IsProjectiveRow μ ℱ a ρ X) (ha : 0 ≤ a) (hρ : ∀ q, 0 ≤ ρ q) (q : ℕ)
    (t : ℤ) : l2Norm μ (sumPredictions μ ℱ X q t) ≤ a * (q * √(ρ 0)) := by
  refine (l2Norm_sum_le _ fun _ _ => (hX.memLp _).condExp one_le_two).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (a * √(ρ 0)) fun j _ =>
    (l2Norm_condExp_le (hX.memLp _) _).trans (hX.l2Norm_le ha hρ _)).trans (le_of_eq ?_)
  simp only [Finset.card_range, nsmul_eq_mul]; ring

theorem l2Norm_windowSum_sub_le (hX : IsProjectiveRow μ ℱ a ρ X) (ha : 0 ≤ a) (hρ : ∀ q, 0 ≤ ρ q) (q : ℕ)
    (t : ℤ) (v : ℕ) : l2Norm μ (windowSum (fun s ω => X s ω - projectiveMartingale μ ℱ X q s ω) t v) ≤
      a * √(8 * q ^ 2 * ρ 0 + 4 * ρ (q + 1) * v) := by
  have hR : MemLp (fun ω => ∑ i ∈ Finset.range v, laggedPrediction μ ℱ X (q + 1) (t + q + i) ω) 2 μ :=
    memLp_finsetSum _ fun i _ => hX.memLp_laggedPrediction _ _
  have h1 : l2Norm μ (fun ω => ∑ i ∈ Finset.range v, laggedPrediction μ ℱ X (q + 1) (t + q + i) ω) ≤
      a * √(2 * ρ (q + 1) * v) := by
    refine l2Norm_le_of_integral_le hR (by positivity) ?_
    refine (hX.integral_norm_sum_laggedPrediction_sq_le (q + 1) (t + q) v).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by have := hρ (q + 1); positivity)]; ring
  have hA := fun s => hX.memLp_sumPredictions q s
  have hneg : MemLp (fun ω => (-1 : ℝ) • sumPredictions μ ℱ X q (t + v - 1) ω) 2 μ := (hA _).const_smul (-1 : ℝ)
  have e : windowSum (fun s ω => X s ω - projectiveMartingale μ ℱ X q s ω) t v = fun ω =>
      (sumPredictions μ ℱ X q (t - 1) ω + (-1 : ℝ) • sumPredictions μ ℱ X q (t + v - 1) ω) +
        ∑ i ∈ Finset.range v, laggedPrediction μ ℱ X (q + 1) (t + q + i) ω := by
    ext ω; rw [windowSum_sub_projectiveMartingale]; simp [sub_eq_add_neg]
  rw [e]
  have h2 := l2Norm_add_le ((hA (t - 1)).add hneg) hR
  have h3 := l2Norm_add_le (hA (t - 1)) hneg
  have h4 := l2Norm_const_smul (hA (t + v - 1)) (-1 : ℝ)
  have h5 := hX.l2Norm_sumPredictions_le ha hρ q (t - 1)
  have h6 := hX.l2Norm_sumPredictions_le ha hρ q (t + v - 1)
  rw [abs_neg, abs_one, one_mul] at h4
  have h7 : 2 * (q * √(ρ 0)) + √(2 * ρ (q + 1) * v) ≤ √(8 * q ^ 2 * ρ 0 + 4 * ρ (q + 1) * v) := by
    refine Real.le_sqrt_of_sq_le ?_
    have h8 := Real.sq_sqrt (hρ 0)
    have h9 := Real.sq_sqrt (show 0 ≤ 2 * ρ (q + 1) * v by have := hρ (q + 1); positivity)
    have h10 : (q * √(ρ 0)) ^ 2 = q ^ 2 * ρ 0 := by rw [mul_pow, h8]
    nlinarith [sq_nonneg (2 * (q * √(ρ 0)) - √(2 * ρ (q + 1) * v))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h7 ha)
  refine h2.trans ?_
  have h11 : l2Norm μ ((sumPredictions μ ℱ X q (t - 1)) + fun ω => (-1 : ℝ) • sumPredictions μ ℱ X q (t + v - 1) ω) ≤
      a * (q * √(ρ 0)) + a * (q * √(ρ 0)) := h3.trans (add_le_add h5 (h4.trans_le h6))
  linarith

theorem memLp_projectiveMartingale (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ) :
    MemLp (projectiveMartingale μ ℱ X q t) 2 μ :=
  (((hX.memLp t).add (hX.memLp_sumPredictions q t)).sub (hX.memLp_sumPredictions q (t - 1))).sub (hX.memLp_laggedPrediction _ _)

theorem stronglyMeasurable_projectiveMartingale (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ) :
    StronglyMeasurable[ℱ t] (projectiveMartingale μ ℱ X q t) :=
  (((hX.stronglyMeasurable t).add (stronglyMeasurable_sumPredictions q t)).sub
    ((stronglyMeasurable_sumPredictions q (t - 1)).mono (ℱ.mono (by omega)))).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (by push_cast; omega)))

theorem condExp_projectiveMartingale (hX : IsProjectiveRow μ ℱ a ρ X) (q : ℕ) (t : ℤ) :
    μ[projectiveMartingale μ ℱ X q t | ℱ (t - 1)] =ᵐ[μ] 0 := by
  -- the first two terms are the conditional means given `ℱ t` of `q + 1` variables
  have hi : ∀ s, Integrable (X s) μ := fun s => (hX.memLp s).integrable one_le_two
  have h1 : μ[sumPredictions μ ℱ X q t | ℱ (t - 1)] =ᵐ[μ]
      fun ω => ∑ j ∈ Finset.range q, (μ[X (t + 1 + j) | ℱ (t - 1)]) ω := by
    have e : sumPredictions μ ℱ X q t = ∑ j ∈ Finset.range q, μ[X (t + 1 + j) | ℱ t] := by ext ω; simp [sumPredictions]
    rw [e]
    refine (condExp_finsetSum (fun _ _ => integrable_condExp) _).trans ?_
    have h : ∀ j ∈ Finset.range q, μ[μ[X (t + 1 + j) | ℱ t] | ℱ (t - 1)] =ᵐ[μ]
        μ[X (t + 1 + j) | ℱ (t - 1)] := fun j _ => condExp_condExp_of_le (ℱ.mono (by omega)) (ℱ.le _)
    filter_upwards [(Finset.eventually_all _).2 h] with ω hω
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl hω
  have h2 : μ[sumPredictions μ ℱ X q (t - 1) | ℱ (t - 1)] = sumPredictions μ ℱ X q (t - 1) :=
    condExp_of_stronglyMeasurable (ℱ.le _) (stronglyMeasurable_sumPredictions q (t - 1))
      ((hX.memLp_sumPredictions q _).integrable one_le_two)
  have h3 : μ[laggedPrediction μ ℱ X (q + 1) (t + q) | ℱ (t - 1)] = μ[X (t + q) | ℱ (t - 1)] := by
    have e : laggedPrediction μ ℱ X (q + 1) (t + q) = μ[X (t + q) | ℱ (t - 1)] := by
      rw [laggedPrediction]; congr 2; push_cast; ring
    rw [e]
    exact condExp_of_stronglyMeasurable (ℱ.le _) stronglyMeasurable_condExp integrable_condExp
  have i1 := (hX.memLp_sumPredictions q t).integrable one_le_two
  have i2 := (hX.memLp_sumPredictions q (t - 1)).integrable one_le_two
  have i3 := (hX.memLp_laggedPrediction (q + 1) (t + q)).integrable one_le_two
  have e : projectiveMartingale μ ℱ X q t =
      X t + sumPredictions μ ℱ X q t - sumPredictions μ ℱ X q (t - 1) - laggedPrediction μ ℱ X (q + 1) (t + q) := rfl
  rw [e]
  filter_upwards [condExp_sub (((hi t).add i1).sub i2) i3 (ℱ (t - 1)),
    condExp_sub ((hi t).add i1) i2 (ℱ (t - 1)), condExp_add (hi t) i1 (ℱ (t - 1)), h1] with ω g1 g2 g3 g4
  rw [g1, Pi.sub_apply, g2, Pi.sub_apply, g3, Pi.add_apply, g4, h2, h3, Pi.zero_apply]
  have e2 : sumPredictions μ ℱ X q (t - 1) ω + (μ[X (t + q) | ℱ (t - 1)]) ω =
      (μ[X t | ℱ (t - 1)]) ω + ∑ j ∈ Finset.range q, (μ[X (t + 1 + j) | ℱ (t - 1)]) ω := by
    have h5 := Finset.sum_range_succ (fun j : ℕ => (μ[X (t + j) | ℱ (t - 1)]) ω) q
    rw [Finset.sum_range_succ'] at h5
    simp only [sumPredictions, sub_add_cancel]
    rw [← h5, add_comm]
    simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, add_assoc, add_comm (1 : ℤ)]
  rw [sub_sub, e2, sub_self]

end IsProjectiveRow

end Row

/-! ### Arrays -/

section Array

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {K : ι → ℕ} {c : ι → ℝ} {S : ℝ} {ρ : ℕ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The projective condition for arrays.** The random vectors `X n t`, `0 ≤ t < K n`, are adapted to
`ℱ n` and satisfy the Lindeberg condition. The products of the conditional means of `X n t` and of the
later variables, both given the information `q` times before `t`, have absolute first moments whose sum
is at most `c n ^ 2 * ρ q`, where `K n * c n ^ 2 ≤ S` and `c n → 0`, and `ρ q → 0`. For `q = 0` this
includes the bound `ρ 0 * c n ^ 2` for the second moments. -/
structure IsProjectiveArray [CompleteSpace E] (l : Filter ι) (μ : ∀ n, Measure (Ω n))
    (ℱ : ∀ n, Filtration ℤ (mΩ n)) (K : ι → ℕ) (c : ι → ℝ) (S : ℝ) (ρ : ℕ → ℝ) (X : ∀ n, ℤ → Ω n → E) :
    Prop where
  c_nonneg : ∀ n, 0 ≤ c n
  tendsto_c : Tendsto c l (𝓝 0)
  mul_sq_le : ∀ n, K n * c n ^ 2 ≤ S
  ρ_nonneg : ∀ q, 0 ≤ ρ q
  tendsto_ρ : Tendsto ρ atTop (𝓝 0)
  memLp : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), MemLp (X n t) 2 (μ n)
  stronglyMeasurable : ∀ n, ∀ t ∈ Finset.Ico 0 (K n : ℤ), StronglyMeasurable[ℱ n t] (X n t)
  sum_le : ∀ n (q : ℕ), ∀ t ∈ Finset.Ico 0 (K n : ℤ), ∑ s ∈ Finset.Ico t (K n : ℤ),
    ∫ ω, ‖((μ n)[X n t | ℱ n (t - q)]) ω‖ * ‖((μ n)[X n s | ℱ n (t - q)]) ω‖ ∂μ n ≤ c n ^ 2 * ρ q
  lindeberg : ∀ ε > 0, ∀ η > 0, ∀ᶠ n in l,
    ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (X n t) ≤ η

namespace IsProjectiveArray

variable {X : ∀ n, ℤ → Ω n → E}

theorem isProjectiveRow [CompleteSpace E] (hX : IsProjectiveArray l μ ℱ K c S ρ X) (n : ι) :
    IsProjectiveRow (μ n) (ℱ n) (c n) ρ (zeroPaddedIntRow (K n) (X n)) where
  memLp t := by
    by_cases h : t ∈ Finset.Ico 0 (K n : ℤ)
    · rw [zeroPaddedIntRow_of_mem h]; exact hX.memLp n t h
    · rw [zeroPaddedIntRow_of_notMem h]; exact MemLp.zero'
  stronglyMeasurable t := by
    by_cases h : t ∈ Finset.Ico 0 (K n : ℤ)
    · rw [zeroPaddedIntRow_of_mem h]; exact hX.stronglyMeasurable n t h
    · rw [zeroPaddedIntRow_of_notMem h]; exact stronglyMeasurable_const
  sum_le q t v := by
    have h0 : 0 ≤ c n ^ 2 * ρ q := mul_nonneg (sq_nonneg _) (hX.ρ_nonneg q)
    have hz : ∀ s ∉ Finset.Ico 0 (K n : ℤ),
        (μ n)[zeroPaddedIntRow (K n) (X n) s | ℱ n (t - q)] = 0 := fun s hs => by
      rw [zeroPaddedIntRow_of_notMem hs]; exact condExp_zero
    by_cases h : t ∈ Finset.Ico 0 (K n : ℤ)
    · refine le_trans ?_ (hX.sum_le n q t h)
      set f : ℤ → ℝ := fun s => ∫ ω, ‖((μ n)[zeroPaddedIntRow (K n) (X n) t | ℱ n (t - q)]) ω‖ *
        ‖((μ n)[zeroPaddedIntRow (K n) (X n) s | ℱ n (t - q)]) ω‖ ∂μ n with hf
      have hf0 : ∀ s, 0 ≤ f s := fun s => integral_nonneg fun _ => by positivity
      have e1 : ∑ i ∈ Finset.range v, f (t + i) = ∑ s ∈ Finset.Ico t (t + v), f s := by
        rw [← Finset.sum_image (f := f) (g := fun i : ℕ => t + (i : ℤ)) fun _ _ _ _ h => by simpa using h]
        congr 1
        ext s
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
        constructor
        · rintro ⟨j, hj, rfl⟩; omega
        · rintro ⟨h1, h2⟩; exact ⟨(s - t).toNat, by omega, by omega⟩
      change ∑ i ∈ Finset.range v, f (t + i) ≤ _
      rw [e1]
      calc _ ≤ ∑ s ∈ Finset.Ico t (t + v) ∪ Finset.Ico t (K n : ℤ), f s :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun s _ _ => hf0 s
        _ = ∑ s ∈ Finset.Ico t (K n : ℤ), f s := by
            refine (Finset.sum_subset Finset.subset_union_right fun s hs hs' => ?_).symm
            have h1 : s ∉ Finset.Ico 0 (K n : ℤ) := by
              simp only [Finset.mem_Ico, Finset.mem_union] at hs hs' h ⊢; omega
            simp [hf, hz s h1]
        _ ≤ _ := le_of_eq (Finset.sum_congr rfl fun s hs => by
            have h1 : s ∈ Finset.Ico 0 (K n : ℤ) := by simp only [Finset.mem_Ico] at hs h ⊢; omega
            simp only [hf, zeroPaddedIntRow_of_mem h, zeroPaddedIntRow_of_mem h1])
    · simp only [hz t h, Pi.zero_apply, norm_zero, zero_mul, integral_zero, Finset.sum_const_zero]
      exact h0

theorem isLindeberg [CompleteSpace E] (hX : IsProjectiveArray l μ ℱ K c S ρ X) :
    IsLindeberg l μ fun n => zeroPaddedIntRow (K n) (X n) where
  memLp n := (hX.isProjectiveRow n).memLp
  sum_le ε hε η hη := by
    classical
    filter_upwards [hX.lindeberg ε hε η hη] with n hn J
    refine le_trans ?_ hn
    have h0 : ∀ t ∉ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (K n) (X n) t) = 0 :=
      fun t ht => by rw [zeroPaddedIntRow_of_notMem ht]; simp [tailSecondMoment]
    calc _ ≤ ∑ t ∈ J ∪ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (K n) (X n) t) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
            tailSecondMoment_nonneg _ _ _
      _ = ∑ t ∈ Finset.Ico 0 (K n : ℤ), tailSecondMoment (μ n) ε (zeroPaddedIntRow (K n) (X n) t) :=
          (Finset.sum_subset Finset.subset_union_right fun t _ ht => h0 t ht).symm
      _ ≤ _ := le_of_eq (Finset.sum_congr rfl fun t ht => by rw [zeroPaddedIntRow_of_mem ht])

theorem isLindeberg_sumPredictions [CompleteSpace E] (hX : IsProjectiveArray l μ ℱ K c S ρ X) (q : ℕ) :
    IsLindeberg l μ fun n => sumPredictions (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q :=
  IsLindeberg.finsetSum (Finset.range q)
    (Z := fun j n t => (μ n)[zeroPaddedIntRow (K n) (X n) (t + 1 + j) | ℱ n t]) fun j _ => by
      have := (hX.isLindeberg.shift (1 + j)).condExp fun n t => ℱ n t
      simpa only [add_assoc] using this

theorem isLindeberg_projectiveMartingale [CompleteSpace E] (hX : IsProjectiveArray l μ ℱ K c S ρ X)
    (q : ℕ) : IsLindeberg l μ fun n =>
      projectiveMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q := by
  have h1 : IsLindeberg l μ fun n t => laggedPrediction (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (q + 1) (t + q) :=
    (hX.isLindeberg.shift q).condExp fun n t => ℱ n (t + q - (q + 1 : ℕ))
  have h2 := ((hX.isLindeberg.add (hX.isLindeberg_sumPredictions q)).add
    (((hX.isLindeberg_sumPredictions q).shift (-1)).const_smul (-1))).add (h1.const_smul (-1))
  have e : (fun n => projectiveMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q) = fun n t ω =>
      zeroPaddedIntRow (K n) (X n) t ω + sumPredictions (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q t ω +
        (-1 : ℝ) • sumPredictions (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q (t + -1) ω +
          (-1 : ℝ) • laggedPrediction (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (q + 1) (t + q) ω := by
    funext n t ω
    simp [projectiveMartingale, sub_eq_add_neg]
  rw [e]
  exact h2

/-- **Martingale approximation under the projective condition.** -/
theorem isMartingaleApproxArray [FiniteDimensional ℝ E] (hX : IsProjectiveArray l μ ℱ K c S ρ X) :
    IsMartingaleApproxArray l μ ℱ K c S √(2 * ρ 0) (fun q => 8 * q ^ 2 * ρ 0) (fun q => 4 * ρ (q + 1)) X
      fun q n => projectiveMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q := by
  have hR := hX.isProjectiveRow
  have hρ := hX.ρ_nonneg
  have hT : Tendsto (fun q => ρ (q + 1)) atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).2 hX.tendsto_ρ
  have hw : ∀ n (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ K n →
      windowSum (X n) t v = windowSum (zeroPaddedIntRow (K n) (X n)) t v := fun n t v h0 hv => by
    ext ω
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [zeroPaddedIntRow_of_mem (t := s)]
    simp only [Finset.mem_Ico] at hs ⊢; omega
  have hwin : ∀ (q : ℕ) n (t : ℤ) (v : ℕ), 0 ≤ t → t + v ≤ K n →
      windowSum (fun s ω => X n s ω - projectiveMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q s ω) t v =
      windowSum (fun s ω => zeroPaddedIntRow (K n) (X n) s ω -
        projectiveMartingale (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q s ω) t v := fun q n t v h0 hv => by
    ext ω
    refine Finset.sum_congr rfl fun s hs => ?_
    beta_reduce
    rw [zeroPaddedIntRow_of_mem (t := s)]
    simp only [Finset.mem_Ico] at hs ⊢; omega
  refine
  { c_nonneg := hX.c_nonneg
    tendsto_c := hX.tendsto_c
    mul_sq_le := hX.mul_sq_le
    τ_nonneg := Real.sqrt_nonneg _
    C_nonneg := fun q => by have := hρ 0; positivity
    ρ_nonneg := fun q => by have := hρ (q + 1); positivity
    tendsto_ρ := by simpa using hT.const_mul 4
    memLp := hX.memLp
    isMartingaleDifference := fun q n =>
      { memLp := fun t _ => (hR n).memLp_projectiveMartingale q t
        stronglyMeasurable := fun t _ => by
          rw [add_zero]; exact (hR n).stronglyMeasurable_projectiveMartingale q t
        condExp_eq_zero := fun t _ => by
          rw [add_zero]; exact (hR n).condExp_projectiveMartingale q t }
    lindeberg := fun q ε hε η hη =>
      ((hX.isLindeberg_projectiveMartingale q).sum_le ε hε η hη).mono fun n hn => hn _
    windowSum_le := fun n t v h0 hv => by
      rw [hw n t v h0 hv]; exact (hR n).l2Norm_windowSum_le (hX.c_nonneg n) hρ t v
    windowSum_sub_le := fun q n t v h0 hv => by
      rw [hwin q n t v h0 hv]; exact (hR n).l2Norm_windowSum_sub_le (hX.c_nonneg n) hρ q t v
    tendsto_sup := fun ε hε δ' hδ' => ?_ }
  obtain ⟨δ₁, hδ₁, hδδ⟩ : ∃ δ₁ : ℝ≥0∞, 0 < δ₁ ∧ δ₁ + δ₁ ≤ δ' :=
    ⟨δ' / 2, ENNReal.half_pos hδ'.ne', (ENNReal.add_halves δ').le⟩
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ₁ := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ₁
    exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  have hε3 : 0 < ε / 3 := by positivity
  have h1 : Tendsto (fun q => Module.finrank ℝ E * (24 * (S * ρ (q + 1)))) atTop (𝓝 0) := by
    simpa using ((hT.const_mul S).const_mul 24).const_mul (Module.finrank ℝ E : ℝ)
  filter_upwards [h1.eventually (ge_mem_nhds (show 0 < r * (ε / 3) ^ 2 by positivity))] with q hq
  filter_upwards [ENNReal.tendsto_nhds_zero.1 ((hX.isLindeberg_sumPredictions q).tendsto_measure_exists_le
    (fun n => Finset.Icc (-1) (K n : ℤ)) hε3) δ₁ hδ₁] with n hn
  obtain ⟨g, hg, hgd, hgs⟩ := (hR n).exists_sum_laggedPrediction_sq_le (q + 1) q (K n)
  have b1 : ∫ ω, g ω ∂μ n ≤ r * (ε / 3) ^ 2 := by
    refine hgs.trans (le_trans ?_ hq)
    have h2 := mul_le_mul_of_nonneg_right (hX.mul_sq_le n) (hρ (q + 1))
    have h3 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
    refine mul_le_mul_of_nonneg_left (by linarith) h3
  have b2 : μ n {ω | (ε / 3) ^ 2 ≤ ‖g ω‖} ≤ δ₁ := by
    refine le_trans ?_ hr
    have h2 := meas_ge_le_ofReal_integral_div hg (show 0 < (ε / 3) ^ 2 by positivity)
    refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (integral_congr_ae (.of_forall fun ω => ?_))) b1
    exact Real.norm_of_nonneg ((sq_nonneg _).trans (hgd ω 0 (Nat.zero_le _)))
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add hn b2).trans hδδ))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hcon
  obtain ⟨k, hk, hωk⟩ := hω
  rw [hwin q n 0 k le_rfl (by simpa using hk), windowSum_sub_projectiveMartingale] at hωk
  have g1 := hcon.1 (0 - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have g2 := hcon.1 (0 + k - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have g3 := (hgd ω k hk).trans_lt ((le_abs_self _).trans_lt hcon.2)
  have g3 := lt_of_pow_lt_pow_left₀ 2 hε3.le g3
  simp only [zero_add] at g1 g2 g3 hωk
  have g4 := norm_add_le (sumPredictions (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q (0 - 1) ω -
    sumPredictions (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q (k - 1) ω)
    (∑ i ∈ Finset.range k, laggedPrediction (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) (q + 1) (q + i) ω)
  have g5 := norm_sub_le (sumPredictions (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q (0 - 1) ω)
    (sumPredictions (μ n) (ℱ n) (zeroPaddedIntRow (K n) (X n)) q (k - 1) ω)
  have g6 := hωk.trans (g4.trans (add_le_add g5 le_rfl))
  have g7 := g6.trans_lt (add_lt_add (add_lt_add g1 g2) g3)
  linarith

end IsProjectiveArray

end Array

/-! ### The functional central limit theorem -/

section Limit

/-- **Functional central limit theorem under the projective condition, stable form.** Suppose that, for
every `t` and `v`, the Bartlett estimators of the long-run variance of `⟪v, X n s⟫`, `s < T n t`, converge
in probability to `Q t v`, first in `n` and then in the number of lags. The variance process `Q` can be
random; it is measurable for the limit σ-field and has continuous paths. Then every continuous process
that is uniformly close in probability to `t ↦ ∑_{s < T n t} X n s` converges in `C([0, 1], E)`, stably
relative to the limit σ-field, to the Gaussian martingale with variance process `Q`. -/
theorem IsProjectiveArray.stableTendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : ι → Filtration ℤ mΩ}
    {K : ι → ℕ} {c : ι → ℝ} {S : ℝ} {ρ : ℕ → ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : ι → ℤ → Ω → E} (hX : IsProjectiveArray l (fun _ => μ) ℱ K c S ρ X)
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
  {K : ι → ℕ} {c : ι → ℝ} {S : ℝ} {ρ : ℕ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {X : ∀ n, ℤ → Ω n → E} {u : ι → C(unitInterval, ℝ)}

/-- The interpolated path is uniformly close in probability to the partial sums. -/
theorem IsProjectiveArray.tendsto_measure_interpolatedProcess (hX : IsProjectiveArray l μ ℱ K c S ρ X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => μ n {ω | ∃ t, ε ≤ dist (interpolatedProcess (fun j => X n j ω) (K n) (u n) t)
      (prefixSum (Finset.Ico 0 (K n : ℤ)) (fun s => X n s ω) ⌊u n t⌋₊)}) l (𝓝 0) :=
  tendsto_measure_interpolatedProcess_of_max (fun ε hε =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hX.isLindeberg.tendsto_measure_exists_le (fun n => Finset.Ico 0 (K n : ℤ)) hε)
      (fun _ => zero_le) fun n => measure_mono fun ω ⟨t, ht, h⟩ => ⟨t, ht, by
        rwa [zeroPaddedIntRow_of_mem ht]⟩) hu hu0 huK hε

/-- **Functional central limit theorem for interpolated partial sums** of random vectors under the
projective condition. The rows can be defined on different probability spaces. -/
theorem IsProjectiveArray.tendstoInDistribution_interpolatedProcess [l.IsCountablyGenerated]
    (hX : IsProjectiveArray l μ ℱ K c S ρ X)
    (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, 0 ≤ u n 0) (huK : ∀ n, u n 1 ≤ K n)
    {Q : unitInterval → E → ℝ} (hQc : ∀ v, Continuous fun t => Q t v)
    (hQ : ∀ t v, HasLongRunLimit l μ (fun n => Finset.Ico 0 (⌊u n t⌋₊ : ℤ)) X (directionForm v)
      fun _ _ => Q t v)
    {ν : Measure C(unitInterval, E)} [IsProbabilityMeasure ν] (hν : IsGaussianMartingaleLaw ν Q) :
    TendstoInDistribution (fun n ω => interpolatedProcess (fun j => X n j ω) (K n) (u n)) l id μ ν := by
  refine hX.isMartingaleApproxArray.tendstoInDistribution (T := fun n t => ⌊u n t⌋₊)
    (fun n s t hst => Nat.floor_mono (hu n hst))
    hQc (fun t v => ?_) hν (fun n => aemeasurable_interpolatedProcess (X := fun j => X n j) (fun j hj =>
      (hX.memLp n j (Finset.mem_Ico.2 ⟨by omega, by exact_mod_cast hj⟩)).aestronglyMeasurable) _)
    fun ε hε => hX.tendsto_measure_interpolatedProcess hu hu0 huK hε
  simpa only [filter_Ico_lt (floor_clock_le (hu _) (huK _) t)] using hQ t v

end Limit

end StrongMixing
