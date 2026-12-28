/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Ergodic.Invariant

/-!
# The maximal ergodic lemma

Source: J. Davidson, *Stochastic Limit Theory*, 2nd ed. (Oxford University Press, 2021),
Lemma 14.5, p. 275 (proof pp. 275–277), the technical lemma behind the pointwise ergodic theorem
(Theorem 14.4, p. 275).

For a measure-preserving `f : α → α` and an integrable `g : α → ℝ`, write
`Sₙ = birkhoffSum f g n = ∑_{k<n} g ∘ f^[k]` and
`Mₙ = birkhoffMax f g n = max (0, S₁, …, Sₙ)`. Then

* (maximal ergodic lemma) `∫_{Mₙ > 0} g dμ ≥ 0` for every `n`
  (`setIntegral_birkhoffMax_pos_nonneg`);
* `∫_{∃ n, Sₙ > 0} g dμ ≥ 0` (`setIntegral_exists_birkhoffSum_pos_nonneg`);
* Davidson's form: for an `f`-invariant set `s` and `β : ℝ`, with
  `Λ(β) = {x | ∃ n, n β < Sₙ x}`, `β μ(s ∩ Λ(β)) ≤ ∫_{s ∩ Λ(β)} g dμ`
  (`mul_measureReal_le_setIntegral_of_measurableSet_invariants`, D 14.5).

The proof is Garsia's (1965): on `{Mₙ > 0}`, `Mₙ ≤ g + Mₙ ∘ f`, so
`∫_{Mₙ>0} g ≥ ∫ (Mₙ - Mₙ ∘ f) = 0`. Davidson's proof is the combinatorial inequality (14.12);
the statements are the same. The first two statements hold for an arbitrary measure (no
finiteness); D 14.5 is stated for a finite measure, so that constants are integrable.
No measurability of `g` beyond integrability is assumed.
-/

open MeasureTheory MeasurableSpace Filter Set Function
open scoped ENNReal Topology

namespace MartingaleLimit

variable {α : Type*}

section Pointwise

variable (f : α → α) (g : α → ℝ)

/-- The running maximum of the Birkhoff sums, including the empty sum:
`birkhoffMax f g n x = max (0, S₁ x, …, Sₙ x)` with `Sₖ = birkhoffSum f g k`
(see `birkhoffMax_eq_sup'`). Defined by the recursion `M₀ = 0`,
`Mₙ₊₁ x = max 0 (g x + Mₙ (f x))`. Davidson (2021), proof of Lemma 14.5, p. 275 (the sets
`Λⱼ = {max_{1≤k≤j} Sₖ > 0}` are `{Mⱼ > 0}`). -/
def birkhoffMax : ℕ → α → ℝ
  | 0 => fun _ ↦ 0
  | n + 1 => fun x ↦ max 0 (g x + birkhoffMax n (f x))

/-- `M₀ = 0`. -/
@[simp]
theorem birkhoffMax_zero (x : α) : birkhoffMax f g 0 x = 0 := rfl

/-- The recursion `Mₙ₊₁ x = max 0 (g x + Mₙ (f x))`. -/
theorem birkhoffMax_succ (n : ℕ) (x : α) :
    birkhoffMax f g (n + 1) x = max 0 (g x + birkhoffMax f g n (f x)) := rfl

variable {f g}

/-- `Mₙ ≥ 0` (the maximum includes the empty sum `S₀ = 0`). -/
theorem birkhoffMax_nonneg (n : ℕ) (x : α) : 0 ≤ birkhoffMax f g n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

/-- Each Birkhoff sum `Sₖ`, `k ≤ n`, is at most `Mₙ`. -/
theorem birkhoffSum_le_birkhoffMax {k n : ℕ} (hk : k ≤ n) (x : α) :
    birkhoffSum f g k x ≤ birkhoffMax f g n x := by
  induction n generalizing k x with
  | zero =>
    obtain rfl := Nat.le_zero.1 hk
    simp
  | succ n ih =>
    cases k with
    | zero => simpa using birkhoffMax_nonneg (n + 1) x
    | succ k =>
      rw [birkhoffSum_succ', birkhoffMax_succ]
      exact (add_le_add_right (ih (Nat.succ_le_succ_iff.1 hk) (f x)) _).trans (le_max_right _ _)

/-- `Mₙ` is attained by some Birkhoff sum `Sₖ`, `k ≤ n`. -/
theorem exists_birkhoffMax_eq (n : ℕ) (x : α) :
    ∃ k ≤ n, birkhoffMax f g n x = birkhoffSum f g k x := by
  induction n generalizing x with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ n ih =>
    rw [birkhoffMax_succ]
    rcases le_total (g x + birkhoffMax f g n (f x)) 0 with h | h
    · exact ⟨0, Nat.zero_le _, by rw [max_eq_left h, birkhoffSum_zero_apply]⟩
    · obtain ⟨k, hk, hk'⟩ := ih (f x)
      exact ⟨k + 1, Nat.succ_le_succ hk, by rw [max_eq_right h, hk', birkhoffSum_succ_apply']⟩

/-- `Mₙ = max_{0 ≤ k ≤ n} Sₖ`. -/
theorem birkhoffMax_eq_sup' (n : ℕ) (x : α) :
    birkhoffMax f g n x =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (birkhoffSum f g · x) := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun k hk ↦
    birkhoffSum_le_birkhoffMax (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) x)
  obtain ⟨k, hk, hk'⟩ := exists_birkhoffMax_eq (f := f) (g := g) n x
  rw [hk']
  exact Finset.le_sup' (birkhoffSum f g · x) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

/-- `Mₙ` is monotone in `n`. -/
theorem birkhoffMax_mono (x : α) : Monotone (birkhoffMax f g · x) := fun m n hmn ↦ by
  obtain ⟨k, hk, hk'⟩ := exists_birkhoffMax_eq (f := f) (g := g) m x
  simp only [hk']
  exact birkhoffSum_le_birkhoffMax (hk.trans hmn) x

/-- `Mₙ x > 0` iff some partial sum `Sₖ x`, `k ≤ n`, is positive. -/
theorem birkhoffMax_pos_iff (n : ℕ) (x : α) :
    0 < birkhoffMax f g n x ↔ ∃ k ≤ n, 0 < birkhoffSum f g k x := by
  constructor
  · intro h
    obtain ⟨k, hk, hk'⟩ := exists_birkhoffMax_eq (f := f) (g := g) n x
    exact ⟨k, hk, hk' ▸ h⟩
  · rintro ⟨k, hk, h⟩
    exact h.trans_le (birkhoffSum_le_birkhoffMax hk x)

/-- **Garsia's inequality**: where `Mₙ > 0`, `Mₙ ≤ g + Mₙ ∘ f`. -/
theorem birkhoffMax_le_add_comp {n : ℕ} {x : α} (h : 0 < birkhoffMax f g n x) :
    birkhoffMax f g n x ≤ g x + birkhoffMax f g n (f x) := by
  cases n with
  | zero => exact absurd h (lt_irrefl 0)
  | succ n =>
    have h' : 0 ≤ g x + birkhoffMax f g n (f x) := by
      by_contra hneg
      rw [birkhoffMax_succ, max_eq_left (not_le.1 hneg).le] at h
      exact lt_irrefl 0 h
    rw [birkhoffMax_succ, max_eq_right h']
    exact add_le_add_right (birkhoffMax_mono (f x) (Nat.le_succ n)) _

end Pointwise

section Integral

variable [MeasurableSpace α] {μ : Measure α} {f : α → α} {g : α → ℝ}

/-- `Mₙ` is integrable when `g` is integrable and `f` is measure preserving. -/
theorem integrable_birkhoffMax (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) (n : ℕ) :
    Integrable (birkhoffMax f g n) μ := by
  induction n with
  | zero => exact integrable_zero _ _ _
  | succ n ih =>
    have h := hg.add (hf.integrable_comp_of_integrable ih)
    exact (integrable_zero α ℝ μ).sup h

/-- **Maximal ergodic lemma** (Garsia's form): for a measure-preserving `f` and an integrable real
`g`, `∫_{Mₙ > 0} g dμ ≥ 0`, where `Mₙ = max (0, S₁, …, Sₙ)`. Any measure `μ`.
This strengthens Davidson (2021), proof of Lemma 14.5, (14.13), p. 275 (which bounds only the
Cesàro sum `∑ⱼ ∫_{M ∩ Λⱼ} X₁ dP ≥ 0`), with `M = Ω`: here each `j` separately (Hopf–Garsia). -/
theorem setIntegral_birkhoffMax_pos_nonneg (hf : MeasurePreserving f μ μ) (hg : Integrable g μ)
    (n : ℕ) : 0 ≤ ∫ x in {x | 0 < birkhoffMax f g n x}, g x ∂μ := by
  set A := {x | 0 < birkhoffMax f g n x}
  have hM := integrable_birkhoffMax hf hg n
  have hMf : Integrable (fun x ↦ birkhoffMax f g n (f x)) μ := hf.integrable_comp_of_integrable hM
  have hA : NullMeasurableSet A μ :=
    nullMeasurableSet_lt aemeasurable_const hM.aemeasurable
  have hpt : ∀ x, birkhoffMax f g n x - birkhoffMax f g n (f x) ≤ A.indicator g x := by
    intro x
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      linarith [birkhoffMax_le_add_comp (f := f) (g := g) hx]
    · rw [indicator_of_notMem hx]
      have h0 : birkhoffMax f g n x ≤ 0 := not_lt.1 hx
      linarith [birkhoffMax_nonneg (f := f) (g := g) n (f x)]
  have hcomp : ∫ x, birkhoffMax f g n (f x) ∂μ = ∫ x, birkhoffMax f g n x ∂μ := by
    rw [← integral_map hf.measurable.aemeasurable (by rw [hf.map_eq]; exact hM.aestronglyMeasurable),
      hf.map_eq]
  rw [← integral_indicator₀ hA]
  calc (0 : ℝ) = ∫ x, (birkhoffMax f g n x - birkhoffMax f g n (f x)) ∂μ := by
        rw [integral_sub hM hMf, hcomp, sub_self]
    _ ≤ ∫ x, A.indicator g x ∂μ := integral_mono (hM.sub hMf) (hg.indicator₀ hA) hpt

/-- **Maximal ergodic lemma**, supremum form: `∫_{supₙ Sₙ > 0} g dμ ≥ 0`. Any measure `μ`.
Davidson (2021), Lemma 14.5, p. 275, with `M = Ω` and `β = 0` (the step (14.14)–(14.15)). -/
theorem setIntegral_exists_birkhoffSum_pos_nonneg (hf : MeasurePreserving f μ μ)
    (hg : Integrable g μ) : 0 ≤ ∫ x in {x | ∃ n, 0 < birkhoffSum f g n x}, g x ∂μ := by
  have hU : {x | ∃ n, 0 < birkhoffSum f g n x} = ⋃ n, {x | 0 < birkhoffMax f g n x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, birkhoffMax_pos_iff]
    exact ⟨fun ⟨n, h⟩ ↦ ⟨n, n, le_rfl, h⟩, fun ⟨_, k, _, h⟩ ↦ ⟨k, h⟩⟩
  rw [hU]
  have hlim := tendsto_setIntegral_of_monotone₀ (μ := μ) (f := g)
    (s := fun n ↦ {x | 0 < birkhoffMax f g n x})
    (fun n ↦ nullMeasurableSet_lt aemeasurable_const
      (integrable_birkhoffMax hf hg n).aemeasurable)
    (fun m n hmn x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact lt_of_lt_of_le hx (birkhoffMax_mono x hmn)) hg.integrableOn
  exact ge_of_tendsto' hlim fun n ↦ setIntegral_birkhoffMax_pos_nonneg hf hg n

/-- **Davidson's maximal lemma** (D 14.5): for a measure-preserving `f` on a finite measure space,
an integrable real `g`, an `f`-invariant measurable set `s` and `β : ℝ`, with
`Λ(β) = {x | ∃ n, n β < Sₙ x} = {supₙ (Sₙ - n β) > 0}`,
`β μ(s ∩ Λ(β)) ≤ ∫_{s ∩ Λ(β)} g dμ`.
Davidson (2021), Lemma 14.5, p. 275, inequality (14.8). Davidson's invariant events are
a.e.-invariant; strict invariance (`invariants f`) is used here, which loses nothing by
`exists_measurableSet_invariants_ae_eq`. -/
theorem mul_measureReal_le_setIntegral_of_measurableSet_invariants [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) {s : Set α}
    (hs : MeasurableSet[invariants f] s) (β : ℝ) :
    β * μ.real (s ∩ {x | ∃ n : ℕ, n * β < birkhoffSum f g n x}) ≤
      ∫ x in s ∩ {x | ∃ n : ℕ, n * β < birkhoffSum f g n x}, g x ∂μ := by
  set Λ := s ∩ {x | ∃ n : ℕ, n * β < birkhoffSum f g n x}
  set g' : α → ℝ := s.indicator (fun x ↦ g x - β)
  have hg' : Integrable g' μ := (hg.sub (integrable_const β)).indicator hs.1
  have hsum : ∀ n x, birkhoffSum f (fun x ↦ g x - β) n x = birkhoffSum f g n x - n * β := by
    intro n x
    simp [birkhoffSum, Finset.sum_sub_distrib]
  have hset : {x | ∃ n, 0 < birkhoffSum f g' n x} = Λ := by
    ext x
    simp only [g', birkhoffSum_indicator_of_preimage_eq hs.2, Λ, mem_ofPred_eq, mem_inter_iff]
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, hsum, sub_pos, hx, true_and]
    · simp [hx]
  have key := setIntegral_exists_birkhoffSum_pos_nonneg hf hg'
  rw [hset, setIntegral_indicator hs.1] at key
  have hΛ : Λ ∩ s = Λ := inter_eq_left.2 inter_subset_left
  rw [hΛ, integral_sub hg.integrableOn (integrable_const β).integrableOn, setIntegral_const,
    smul_eq_mul] at key
  linarith

end Integral

end MartingaleLimit
