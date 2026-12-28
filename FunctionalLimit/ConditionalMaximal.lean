/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.Maximal
import LongRunVariance.Projections

/-!
# A maximal inequality in terms of conditional means of block sums

Let `X t`, `t ∈ ℤ`, be square-integrable random vectors adapted to a filtration `ℱ`, not necessarily
stationary. Suppose that `‖X t‖₂ ≤ a`, and that the conditional means of the sums over dyadic blocks
satisfy `‖E[X t + ⋯ + X (t + 2 ^ i - 1) | ℱ (t - 1)]‖₂ ≤ δ i` for all `t`. Then the maximum of the first
`n` partial sums has an `L²` norm of at most `6 √n (a + 2 ∑ᵢ 2 ^ (-i / 2) δ i)`. For stationary
sequences this is the inequality of Peligrad and Utev (2005), which `MartingaleLimit.Stationary` proves.
The proof is the same recursion on pairs of consecutive terms.

## Main definitions

* `l2Norm μ f`: the `L²` norm of a random vector, as a real number.

## Main results

* `l2Norm_condExp_windowSum_le`: bounds for dyadic blocks extend to blocks of any length.
* `exists_windowSum_le_two_pow`, `exists_windowSum_le`: the maximal inequality.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped InnerProductSpace ENNReal

namespace FunctionalLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

section Norm

variable {E : Type*} [NormedAddCommGroup E]

/-- The `L²` norm of a random vector, as a real number. -/
noncomputable def l2Norm (μ : Measure Ω) (f : Ω → E) : ℝ := (eLpNorm f 2 μ).toReal

theorem l2Norm_nonneg (f : Ω → E) : 0 ≤ l2Norm μ f := ENNReal.toReal_nonneg

theorem l2Norm_congr_ae {f g : Ω → E} (h : f =ᵐ[μ] g) : l2Norm μ f = l2Norm μ g := by
  rw [l2Norm, l2Norm, eLpNorm_congr_ae h]

theorem l2Norm_sq {f : Ω → E} (hf : MemLp f 2 μ) : l2Norm μ f ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  rw [l2Norm, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

theorem l2Norm_le_of_integral_le {f : Ω → E} (hf : MemLp f 2 μ) {a : ℝ} (ha : 0 ≤ a)
    (h : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ a ^ 2) : l2Norm μ f ≤ a :=
  (sq_le_sq₀ (l2Norm_nonneg f) ha).1 ((l2Norm_sq hf).trans_le h)

theorem integral_norm_sq_le_of_l2Norm_le {f : Ω → E} (hf : MemLp f 2 μ) {a : ℝ}
    (h : l2Norm μ f ≤ a) : ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ a ^ 2 := by
  rw [← l2Norm_sq hf]; exact pow_le_pow_left₀ (l2Norm_nonneg f) h 2

theorem l2Norm_add_le {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    l2Norm μ (fun ω => f ω + g ω) ≤ l2Norm μ f + l2Norm μ g := by
  rw [l2Norm, l2Norm, l2Norm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le one_le_two)

@[simp]
theorem l2Norm_zero : l2Norm μ (fun _ : Ω => (0 : E)) = 0 := by simp [l2Norm]

theorem l2Norm_sum_le {β : Type*} (J : Finset β) {f : β → Ω → E} (hf : ∀ j ∈ J, MemLp (f j) 2 μ) :
    l2Norm μ (fun ω => ∑ j ∈ J, f j ω) ≤ ∑ j ∈ J, l2Norm μ (f j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih =>
    simp only [Finset.sum_insert hj]
    exact (l2Norm_add_le (hf j (by simp)) (memLp_finsetSum _ fun i hi => hf i (by simp [hi]))).trans
      (add_le_add le_rfl (ih fun i hi => hf i (by simp [hi])))

theorem l2Norm_mono {F : Type*} [NormedAddCommGroup F] {f : Ω → E} {g : Ω → F} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) (h : ∀ ω, ‖f ω‖ ≤ ‖g ω‖) : l2Norm μ f ≤ l2Norm μ g := by
  refine l2Norm_le_of_integral_le hf (l2Norm_nonneg g) ?_
  rw [l2Norm_sq hg]
  exact integral_mono hf.norm.integrable_sq hg.norm.integrable_sq fun ω =>
    pow_le_pow_left₀ (norm_nonneg _) (h ω) 2

theorem l2Norm_norm {f : Ω → E} (hf : MemLp f 2 μ) : l2Norm μ (fun ω => ‖f ω‖) = l2Norm μ f :=
  le_antisymm (l2Norm_mono hf.norm hf fun _ => by simp) (l2Norm_mono hf hf.norm fun _ => by simp)

theorem l2Norm_const_smul [NormedSpace ℝ E] {f : Ω → E} (hf : MemLp f 2 μ) (a : ℝ) :
    l2Norm μ (fun ω => a • f ω) = |a| * l2Norm μ f := by
  refine (sq_eq_sq₀ (l2Norm_nonneg _) (mul_nonneg (abs_nonneg _) (l2Norm_nonneg _))).1 ?_
  have h : MemLp (fun ω => a • f ω) 2 μ := hf.const_smul a
  rw [l2Norm_sq h, mul_pow, l2Norm_sq hf, ← integral_const_mul]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs]

theorem l2Norm_condExp_le [IsProbabilityMeasure μ] [NormedSpace ℝ E] [CompleteSpace E] {f : Ω → E}
    (hf : MemLp f 2 μ) (m : MeasurableSpace Ω) : l2Norm μ (μ[f | m]) ≤ l2Norm μ f :=
  l2Norm_le_of_integral_le (hf.condExp one_le_two) (l2Norm_nonneg f)
    ((integral_norm_condExp_sq_le hf m).trans_eq (l2Norm_sq hf).symm)

/-- Conditioning on less information makes the conditional mean smaller. -/
theorem l2Norm_condExp_le_condExp [IsProbabilityMeasure μ] [NormedSpace ℝ E] [CompleteSpace E]
    {f : Ω → E} (hf : MemLp f 2 μ) {m₁ m₂ : MeasurableSpace Ω} (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ mΩ) :
    l2Norm μ (μ[f | m₁]) ≤ l2Norm μ (μ[f | m₂]) := by
  rw [← l2Norm_congr_ae (condExp_condExp_of_le h12 h2)]
  exact l2Norm_condExp_le (hf.condExp one_le_two) m₁

end Norm

variable [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

theorem l2Norm_sub_condExp_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → E} (hf : MemLp f 2 μ) :
    l2Norm μ (fun ω => f ω - (μ[f | m]) ω) ≤ l2Norm μ f := by
  refine l2Norm_le_of_integral_le (hf.sub (hf.condExp one_le_two)) (l2Norm_nonneg f) ?_
  refine (integral_norm_sub_condExp_sq hm hf).trans_le ?_
  rw [l2Norm_sq hf]
  linarith [integral_nonneg (μ := μ) fun ω => sq_nonneg ‖(μ[f | m]) ω‖]

/-- The sum of `X s` over the block of `v` times that starts at `t`. -/
noncomputable def windowSum (X : ℤ → Ω → E) (t : ℤ) (v : ℕ) (ω : Ω) : E :=
  ∑ s ∈ Finset.Ico t (t + v), X s ω

theorem windowSum_eq_sum_range (X : ℤ → Ω → E) (t : ℤ) (v : ℕ) (ω : Ω) :
    windowSum X t v ω = ∑ i ∈ Finset.range v, X (t + i) ω := by
  rw [windowSum, ← Finset.sum_image (f := fun s => X s ω) (g := fun i : ℕ => t + (i : ℤ))
    fun _ _ _ _ h => by simpa using h]
  congr 1
  ext s
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(s - t).toNat, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩; omega

@[simp]
theorem windowSum_zero (X : ℤ → Ω → E) (t : ℤ) : windowSum X t 0 = 0 := by ext; simp [windowSum]

theorem windowSum_one (X : ℤ → Ω → E) (t : ℤ) : windowSum X t 1 = X t := by
  ext; simp [windowSum_eq_sum_range]

theorem windowSum_add (X : ℤ → Ω → E) (t : ℤ) (u v : ℕ) :
    windowSum X t (u + v) = windowSum X t u + windowSum X (t + u) v := by
  ext ω
  simp only [windowSum_eq_sum_range, Pi.add_apply, Finset.sum_range_add, Nat.cast_add, add_assoc]

theorem memLp_windowSum {X : ℤ → Ω → E} (hX : ∀ t, MemLp (X t) 2 μ) (t : ℤ) (v : ℕ) :
    MemLp (windowSum X t v) 2 μ := memLp_finsetSum _ fun s _ => hX s

/-- **From dyadic blocks to all blocks.** If the conditional means of the sums over the dyadic blocks
inside `[0, K)` are at most `δ i`, those over blocks of fewer than `2 ^ (i + 1)` times inside `[0, K)`
are at most `δ 0 + ⋯ + δ i`. -/
theorem l2Norm_condExp_windowSum_le {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → E} {K : ℕ}
    (hX : ∀ t, MemLp (X t) 2 μ) {δ : ℕ → ℝ} (hδ0 : ∀ i, 0 ≤ δ i)
    (hδ : ∀ (i : ℕ) (t : ℤ), 0 ≤ t → t + 2 ^ i ≤ K →
      l2Norm μ (μ[windowSum X t (2 ^ i) | ℱ (t - 1)]) ≤ δ i) (i : ℕ) :
    ∀ (v : ℕ) (t : ℤ), v < 2 ^ (i + 1) → 0 ≤ t → t + v ≤ K →
      l2Norm μ (μ[windowSum X t v | ℱ (t - 1)]) ≤ ∑ j ∈ Finset.range (i + 1), δ j := by
  have h0 : ∀ t, l2Norm μ (μ[windowSum X t 0 | ℱ (t - 1)]) = 0 := fun t => by
    rw [windowSum_zero, condExp_zero]; exact l2Norm_zero
  induction i with
  | zero =>
    intro v t hv ht htK
    obtain rfl | rfl : v = 0 ∨ v = 1 := by simp at hv; omega
    · rw [h0]; exact Finset.sum_nonneg fun j _ => hδ0 j
    · simpa using hδ 0 t ht (by simpa using htK)
  | succ i ih =>
    intro v t hv ht htK
    rw [Finset.sum_range_succ]
    rcases lt_or_ge v (2 ^ (i + 1)) with h | h
    · exact (ih v t h ht htK).trans (le_add_of_nonneg_right (hδ0 _))
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h
    have hu : u < 2 ^ (i + 1) := by rw [pow_succ 2 (i + 1)] at hv; omega
    push_cast at htK
    have h1 := hδ (i + 1) t ht (by omega)
    have h2 := ih u (t + (2 ^ (i + 1) : ℕ)) hu (by positivity) (by push_cast; linarith)
    have h3 := l2Norm_condExp_le_condExp (memLp_windowSum hX (t + (2 ^ (i + 1) : ℕ)) u)
      (ℱ.mono (show t - 1 ≤ t + (2 ^ (i + 1) : ℕ) - 1 by
        have : (0 : ℤ) ≤ (2 ^ (i + 1) : ℕ) := by positivity
        omega)) (ℱ.le _)
    rw [windowSum_add, l2Norm_congr_ae (condExp_add ((memLp_windowSum hX _ _).integrable one_le_two)
      ((memLp_windowSum hX _ _).integrable one_le_two) _)]
    refine (l2Norm_add_le ((memLp_windowSum hX _ _).condExp one_le_two)
      ((memLp_windowSum hX _ _).condExp one_le_two)).trans ?_
    rw [add_comm]
    exact add_le_add (h3.trans h2) h1

/-- The largest of `n` square-integrable vectors. -/
theorem exists_forall_norm_le {β : Type*} (J : Finset β) {f : β → Ω → E}
    (hf : ∀ j ∈ J, MemLp (f j) 2 μ) {a : ℝ} (ha : 0 ≤ a) (h : ∀ j ∈ J, l2Norm μ (f j) ≤ a) :
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧ (∀ ω, 0 ≤ g ω) ∧ (∀ ω, ∀ j ∈ J, ‖f j ω‖ ≤ g ω) ∧
      l2Norm μ g ≤ √J.card * a := by
  have h0 : ∀ ω, 0 ≤ ∑ j ∈ J, ‖f j ω‖ ^ 2 := fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : Integrable (fun ω => ∑ j ∈ J, ‖f j ω‖ ^ 2) μ :=
    integrable_finsetSum _ fun j hj => (hf j hj).norm.integrable_sq
  have hg : MemLp (fun ω => √(∑ j ∈ J, ‖f j ω‖ ^ 2)) 2 μ := by
    rw [memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hi.aestronglyMeasurable)]
    exact hi.congr (.of_forall fun ω => (Real.sq_sqrt (h0 ω)).symm)
  refine ⟨_, hg, fun ω => Real.sqrt_nonneg _, fun ω j hj => Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun j => ‖f j ω‖ ^ 2) (fun _ _ => sq_nonneg _) hj),
    l2Norm_le_of_integral_le hg (by positivity) ?_⟩
  simp only [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (h0 _)]
  rw [integral_finsetSum _ fun j hj => (hf j hj).norm.integrable_sq, mul_pow,
    Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ (a ^ 2) fun j hj =>
    integral_norm_sq_le_of_l2Norm_le (hf j hj) (h j hj)).trans (by simp)

private theorem windowSum_two_mul (X : ℤ → Ω → E) (k : ℕ) (t : ℤ) (ω : Ω) :
    windowSum X (2 * t) (2 * k) ω = windowSum (fun i ω => X (2 * i) ω + X (2 * i + 1) ω) t k ω := by
  simp only [windowSum_eq_sum_range]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, add_assoc]
    push_cast
    congr 3 <;> ring_nf

/-- The filtration `i ↦ ℱ (2 * i + 1)` of pairs of consecutive times. -/
def pairFiltration (ℱ : Filtration ℤ mΩ) : Filtration ℤ mΩ where
  seq i := ℱ (2 * i + 1)
  mono' _ _ h := ℱ.mono (by omega)
  le' _ := ℱ.le _

theorem pairFiltration_apply (ℱ : Filtration ℤ mΩ) (i : ℤ) : pairFiltration ℱ i = ℱ (2 * i + 1) := rfl

/-- Sums of the predictable parts `E[X s | ℱ (s - 1)]` have the conditional means of the sums of
`X s`. -/
theorem condExp_windowSum_condExp {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → E} (hX : ∀ t, Integrable (X t) μ)
    (t : ℤ) (v : ℕ) : μ[windowSum (fun s => μ[X s | ℱ (s - 1)]) t v | ℱ (t - 1)] =ᵐ[μ]
      μ[windowSum X t v | ℱ (t - 1)] := by
  have e : ∀ Y : ℤ → Ω → E, windowSum Y t v = ∑ s ∈ Finset.Ico t (t + v), Y s := fun Y => by
    ext ω; simp [windowSum]
  rw [e, e]
  refine (condExp_finsetSum (fun s _ => integrable_condExp) _).trans
    (EventuallyEq.trans ?_ (condExp_finsetSum (fun s _ => hX s) _).symm)
  have h : ∀ s ∈ Finset.Ico t (t + v), μ[μ[X s | ℱ (s - 1)] | ℱ (t - 1)] =ᵐ[μ] μ[X s | ℱ (t - 1)] :=
    fun s hs => condExp_condExp_of_le (ℱ.mono (by have := (Finset.mem_Ico.1 hs).1; omega)) (ℱ.le _)
  filter_upwards [(Finset.eventually_all _).2 h] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl hω

/-- **Maximal inequality for `2 ^ r` terms.** -/
theorem exists_windowSum_le_two_pow (r : ℕ) : ∀ {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → E} {a : ℝ}
    {δ : ℕ → ℝ}, (∀ t, MemLp (X t) 2 μ) → (∀ t, StronglyMeasurable[ℱ t] (X t)) →
    (∀ t, l2Norm μ (X t) ≤ a) →
    (∀ i t, l2Norm μ (μ[windowSum X t (2 ^ i) | ℱ (t - 1)]) ≤ δ i) →
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧ (∀ ω, 0 ≤ g ω) ∧ (∀ ω, ∀ k ≤ 2 ^ r, ‖windowSum X 0 k ω‖ ≤ g ω) ∧
      l2Norm μ g ≤ 4 * (√2 ^ r * a + 2 * ∑ i ∈ Finset.range r, √2 ^ (r - i) * δ i) := by
  induction r with
  | zero =>
    intro ℱ X a δ hX _ ha _
    refine ⟨fun ω => ‖X 0 ω‖, (hX 0).norm, fun ω => norm_nonneg _, fun ω k hk => ?_, ?_⟩
    · obtain rfl | rfl : k = 0 ∨ k = 1 := by simp at hk; omega
      · simp
      · rw [windowSum_one]
    · rw [l2Norm_norm (hX 0)]
      have := (l2Norm_nonneg _).trans (ha 0)
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
      linarith [ha 0]
  | succ r ih =>
    intro ℱ X a δ hX hXm ha hδ
    have ha0 : 0 ≤ a := (l2Norm_nonneg _).trans (ha 0)
    have hδ0 : ∀ i, 0 ≤ δ i := fun i => (l2Norm_nonneg _).trans (hδ i 0)
    set Y : ℤ → Ω → E := fun s => μ[X s | ℱ (s - 1)] with hY
    have hYm : ∀ s, MemLp (Y s) 2 μ := fun s => (hX s).condExp one_le_two
    have hYs : ∀ s, StronglyMeasurable[ℱ (s - 1)] (Y s) := fun s => stronglyMeasurable_condExp
    -- the martingale part
    have hd : IsMartingaleDifference μ ℱ (Finset.Ico 0 (2 * 2 ^ r)) 0 fun s ω => X s ω - Y s ω :=
      { memLp := fun s _ => (hX s).sub (hYm s)
        stronglyMeasurable := fun s _ => by
          rw [add_zero]; exact (hXm s).sub ((hYs s).mono (ℱ.mono (by omega)))
        condExp_eq_zero := fun s _ => by
          rw [add_zero]
          refine (condExp_sub ((hX s).integrable one_le_two) integrable_condExp _).trans ?_
          rw [condExp_of_stronglyMeasurable (ℱ.le _) (hYs s) integrable_condExp, sub_self] }
    obtain ⟨g₁, hg₁, hg₁0, hg₁d, hg₁s⟩ := exists_prefixSum_le hd
    have hs2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    have hpow : ∀ n : ℕ, (√2 ^ n) ^ 2 = (2 : ℝ) ^ n := fun n => by rw [← pow_mul, mul_comm, pow_mul, hs2]
    have b₁ : l2Norm μ g₁ ≤ 2 * (√2 ^ (r + 1) * a) := by
      refine l2Norm_le_of_integral_le hg₁ (by positivity) ?_
      simp only [Real.norm_eq_abs, sq_abs]
      refine hg₁s.trans ?_
      have h1 : ∀ s ∈ Finset.Ico (0 : ℤ) (2 * 2 ^ r), ∫ ω, ‖X s ω - Y s ω‖ ^ 2 ∂μ ≤ a ^ 2 := fun s _ =>
        integral_norm_sq_le_of_l2Norm_le ((hX s).sub (hYm s))
          ((l2Norm_sub_condExp_le (ℱ.le _) (hX s)).trans (ha s))
      have h2 := Finset.sum_le_card_nsmul _ _ _ h1
      have h3 : (Finset.Ico (0 : ℤ) (2 * 2 ^ r)).card = 2 ^ (r + 1) := by
        rw [Int.card_Ico, sub_zero, ← pow_succ']
        exact_mod_cast Int.toNat_natCast (2 ^ (r + 1))
      rw [h3, nsmul_eq_mul] at h2
      rw [mul_pow, mul_pow, hpow]
      push_cast at h2
      linarith
    -- the last term of a sum with an odd number of terms
    obtain ⟨g₂, hg₂, hg₂0, hg₂d, b₂⟩ := exists_forall_norm_le (μ := μ) (Finset.range (2 ^ r))
      (f := fun i : ℕ => Y (2 * i)) (fun i _ => hYm _) ha0
      fun i _ => (l2Norm_condExp_le (hX _) _).trans (ha _)
    rw [Finset.card_range] at b₂
    have h4 : √((2 ^ r : ℕ) : ℝ) = √2 ^ r := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← hpow, Real.sqrt_sq (by positivity)]
    rw [h4] at b₂
    -- the recursion
    have hc : ∀ t v, l2Norm μ (μ[windowSum (fun i ω => Y (2 * i) ω + Y (2 * i + 1) ω) t v |
        pairFiltration ℱ (t - 1)]) = l2Norm μ (μ[windowSum X (2 * t) (2 * v) | ℱ (2 * t - 1)]) := fun t v => by
      rw [pairFiltration_apply, show 2 * (t - 1) + 1 = 2 * t - 1 by ring,
        ← l2Norm_congr_ae (condExp_windowSum_condExp (fun s => (hX s).integrable one_le_two) (2 * t) (2 * v)),
        show windowSum (fun i ω => Y (2 * i) ω + Y (2 * i + 1) ω) t v = windowSum Y (2 * t) (2 * v) from
          funext fun ω => (windowSum_two_mul Y v t ω).symm]
    have hYδ : ∀ s, l2Norm μ (Y s) ≤ δ 0 := fun s => by
      simpa [windowSum_one] using hδ 0 s
    obtain ⟨g₃, hg₃, hg₃0, hg₃d, b₃⟩ := ih (ℱ := pairFiltration ℱ)
      (X := fun i ω => Y (2 * i) ω + Y (2 * i + 1) ω) (a := 2 * δ 0) (δ := fun i => δ (i + 1))
      (fun i => (hYm _).add (hYm _))
      (fun i => ((hYs _).mono (ℱ.mono (by omega))).add ((hYs _).mono (ℱ.mono (by omega))))
      (fun i => (l2Norm_add_le (hYm _) (hYm _)).trans (by linarith [hYδ (2 * i), hYδ (2 * i + 1)]))
      fun i t => by rw [hc, ← pow_succ']; exact hδ _ _
    refine ⟨fun ω => g₁ ω + (g₂ ω + g₃ ω), hg₁.add (hg₂.add hg₃),
      fun ω => add_nonneg (hg₁0 ω) (add_nonneg (hg₂0 ω) (hg₃0 ω)), fun ω k hk => ?_, ?_⟩
    · have h1 := hg₁d ω k
      have h2 : prefixSum (Finset.Ico 0 (2 * 2 ^ r)) (fun t => X t ω - Y t ω) (k : ℤ) =
          windowSum X 0 k ω - windowSum Y 0 k ω := by
        rw [prefixSum, windowSum, windowSum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        have hk' : (k : ℤ) ≤ 2 * 2 ^ r := by rw [← pow_succ']; exact_mod_cast hk
        ext s; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [h2] at h1
      have h3 : ‖windowSum Y 0 k ω‖ ≤ g₂ ω + g₃ ω := by
        rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
        · have h5 := windowSum_two_mul Y m 0 ω
          rw [mul_zero] at h5
          rw [h5]
          exact (hg₃d ω m (by rw [pow_succ] at hk; omega)).trans (le_add_of_nonneg_left (hg₂0 ω))
        · have h5 := windowSum_two_mul Y m 0 ω
          rw [mul_zero] at h5
          have h6 : m < 2 ^ r := by rw [pow_succ] at hk; omega
          rw [windowSum_add, windowSum_one, Pi.add_apply, h5, add_comm]
          refine (norm_add_le _ _).trans (add_le_add ?_ (hg₃d ω m h6.le))
          simpa using hg₂d ω m (Finset.mem_range.2 h6)
      have h7 := norm_add_le (windowSum X 0 k ω - windowSum Y 0 k ω) (windowSum Y 0 k ω)
      rw [sub_add_cancel] at h7
      linarith
    · have h0 := l2Norm_add_le hg₁ (g := fun ω => g₂ ω + g₃ ω) (hg₂.add hg₃)
      have h1 := l2Norm_add_le hg₂ hg₃
      rw [Finset.sum_range_succ' _ r]
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      have h2 : √2 ≤ (3 / 2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      have h3 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
      have h5 : (0 : ℝ) ≤ √2 ^ r := by positivity
      have h6 : √2 ^ (r + 1) = √2 ^ r * √2 := pow_succ _ _
      have h7 : 0 ≤ √2 ^ r * a := mul_nonneg h5 ha0
      have h8 : 0 ≤ √2 ^ r * δ 0 := mul_nonneg h5 (hδ0 0)
      have h9 : √2 ^ r * a ≤ √2 ^ (r + 1) * a := by rw [h6]; nlinarith
      have h10 : √2 ^ r * δ 0 ≤ √2 ^ (r + 1) * δ 0 := by rw [h6]; nlinarith
      have h11 : 2 * (√2 ^ (r + 1) * a) + √2 ^ r * a ≤ 4 * (√2 ^ (r + 1) * a) := by linarith
      linarith

/-- **Maximal inequality for adapted arrays.** The maximum of the first `n` partial sums, from any
starting time `t₀`, has an `L²` norm of order `√n`. -/
theorem exists_windowSum_le {ℱ : Filtration ℤ mΩ} {X : ℤ → Ω → E} {a : ℝ} {δ : ℕ → ℝ}
    (hX : ∀ t, MemLp (X t) 2 μ) (hXm : ∀ t, StronglyMeasurable[ℱ t] (X t))
    (ha : ∀ t, l2Norm μ (X t) ≤ a)
    (hδ : ∀ i t, l2Norm μ (μ[windowSum X t (2 ^ i) | ℱ (t - 1)]) ≤ δ i)
    (hs : Summable fun i => δ i / √2 ^ i) (t₀ : ℤ) (n : ℕ) :
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧ (∀ ω, 0 ≤ g ω) ∧ (∀ ω, ∀ k ≤ n, ‖windowSum X t₀ k ω‖ ≤ g ω) ∧
      l2Norm μ g ≤ 6 * √n * (a + 2 * ∑' i, δ i / √2 ^ i) := by
  have ha0 : 0 ≤ a := (l2Norm_nonneg _).trans (ha 0)
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => (l2Norm_nonneg _).trans (hδ i 0)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, MemLp.zero', fun _ => le_rfl, fun ω k hk => ?_, by simp⟩
    rw [Nat.le_zero.1 hk]; simp
  have hshift : ∀ t v, windowSum (fun s => X (t₀ + s)) t v = windowSum X (t₀ + t) v := fun t v => by
    ext ω; simp only [windowSum_eq_sum_range, add_assoc]
  let 𝒢 : Filtration ℤ mΩ := ⟨fun s => ℱ (t₀ + s), fun _ _ h => ℱ.mono (by omega), fun _ => ℱ.le _⟩
  set r := Nat.clog 2 n
  have h1 : n ≤ 2 ^ r := Nat.le_pow_clog one_lt_two n
  have h2 : 2 ^ r ≤ 2 * n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · have h3 := Nat.pow_pred_clog_lt_self 2 h
      have h4 : r ≠ 0 := (Nat.clog_pos one_lt_two h).ne'
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h4
      change 2 ^ (r - 1) < n at h3
      rw [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel] at h3
      rw [hm, Nat.succ_eq_add_one, pow_succ]; omega
    · have : n = 1 := by omega
      subst this; simp [r]
  obtain ⟨g, hg, hg0, hgd, hgs⟩ := exists_windowSum_le_two_pow (μ := μ) r (ℱ := 𝒢)
    (X := fun s => X (t₀ + s)) (a := a) (δ := δ) (fun t => hX _) (fun t => hXm _) (fun t => ha _)
    fun i t => by
      rw [hshift]
      have : 𝒢 (t - 1) = ℱ (t₀ + t - 1) := congrArg ℱ (by ring)
      rw [this]; exact hδ i _
  refine ⟨g, hg, hg0, fun ω k hk => ?_, hgs.trans ?_⟩
  · have := hgd ω k (hk.trans h1)
    rwa [hshift, add_zero] at this
  · have e : ∑ i ∈ Finset.range r, √2 ^ (r - i) * δ i =
        √2 ^ r * ∑ i ∈ Finset.range r, δ i / √2 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h3 : √2 ^ r = √2 ^ (r - i) * √2 ^ i := by
        rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.1 hi).le]
      rw [h3]; field_simp
    have h4 := hs.sum_le_tsum (Finset.range r) fun i _ => div_nonneg (hδ0 i) (by positivity)
    have h5 : √2 ^ r ≤ 3 / 2 * √n := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
      rw [← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt (by norm_num), mul_pow,
        Real.sq_sqrt (by positivity)]
      have : (2 : ℝ) ^ r ≤ 2 * n := by exact_mod_cast h2
      have hn0 : (0 : ℝ) ≤ n := by positivity
      linarith
    have h6 : 0 ≤ ∑' i, δ i / √2 ^ i := tsum_nonneg fun i => div_nonneg (hδ0 i) (by positivity)
    have h7 : 0 ≤ ∑ i ∈ Finset.range r, δ i / √2 ^ i :=
      Finset.sum_nonneg fun i _ => div_nonneg (hδ0 i) (by positivity)
    rw [e]
    calc _ = 4 * √2 ^ r * (a + 2 * ∑ i ∈ Finset.range r, δ i / √2 ^ i) := by ring
      _ ≤ 4 * (3 / 2 * √n) * (a + 2 * ∑' i, δ i / √2 ^ i) := by gcongr
      _ = _ := by ring

end FunctionalLimit
