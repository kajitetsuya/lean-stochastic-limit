/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing.Coupling
import Mathlib.Probability.Independence.InfinitePi

/-!
# Coupling a mixing sequence with independent variables

A sequence `V 0, V 1, …` in which `V j` is weakly dependent on the variables up to `j - m` is coupled, on
the product of the probability space with a sequence of uniform variables, to a sequence `W` with the same
one-dimensional distributions, such that the variables `W` at indices at distance at least `m` are
independent. With `m = 2` and blocks of variables, this is the reduction to independent variables behind the
exponential inequalities for mixing sequences (Rio 2017, Section 6.2).

## Main results

* `exists_coupling_sequence`: the coupling.
* `iIndepFun_nat_of_indepFun_lt`: independence of a sequence from independence of each variable and the
  previous ones.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal unitInterval

namespace StrongMixing

theorem map_prod_prod_comm {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {mγ : MeasurableSpace γ} (μ : Measure α) (ν : Measure β) (π : Measure γ) [SFinite μ] [SFinite ν]
    [SFinite π] :
    ((μ.prod ν).prod π).map (fun p : (α × β) × γ => ((p.1.1, p.2), p.1.2)) = (μ.prod π).prod ν := by
  have hm : Measurable fun p : (α × β) × γ => ((p.1.1, p.2), p.1.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hm, lintegral_prod _ (show Measurable fun p : (α × β) × γ => f ((p.1.1, p.2), p.1.2) from hf.comp hm).aemeasurable,
    lintegral_prod _ (Measurable.lintegral_prod_right'
      (show Measurable fun p : (α × β) × γ => f ((p.1.1, p.2), p.1.2) from hf.comp hm)).aemeasurable,
    lintegral_prod _ hf.aemeasurable, lintegral_prod _ (Measurable.lintegral_prod_right' hf).aemeasurable]
  refine lintegral_congr fun a => ?_
  exact lintegral_lintegral_swap (f := fun b c => f ((a, c), b)) (hf.comp (by fun_prop)).aemeasurable

theorem map_fst_comp {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure ν] {f : α → γ} (hf : Measurable f) :
    (μ.prod ν).map (fun p => f p.1) = μ.map f := by
  have h := Measure.map_map (μ := μ.prod ν) hf measurable_fst
  rw [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h.symm

theorem map_snd_comp {α β γ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ}
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [SFinite ν] {f : β → γ} (hf : Measurable f) :
    (μ.prod ν).map (fun p => f p.2) = ν.map f := by
  have h := Measure.map_map (μ := μ.prod ν) hf measurable_snd
  rw [Measure.map_snd_prod, measure_univ, one_smul] at h
  exact h.symm

/-- Adjoining an independent first coordinate preserves independence. -/
theorem indepFun_prodMk_fst {α β A B : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {mA : MeasurableSpace A} {mB : MeasurableSpace B} (μ : Measure α) (π : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure π] {F : β → A} {G : β → B} (hF : Measurable F) (hG : Measurable G)
    (h : IndepFun F G π) : IndepFun (fun p : α × β => (p.1, F p.2)) (fun p => G p.2) (μ.prod π) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro E C hE hC
  have hE' : MeasurableSet ((fun p : α × β => (p.1, F p.2)) ⁻¹' E) :=
    (measurable_fst.prodMk (hF.comp measurable_snd)) hE
  have hC' : MeasurableSet ((fun p : α × β => G p.2) ⁻¹' C) := (hG.comp measurable_snd) hC
  have h1 : (μ.prod π) ((fun p => G p.2) ⁻¹' C) = π (G ⁻¹' C) := by
    rw [← Measure.map_apply (show Measurable fun p : α × β => G p.2 from hG.comp measurable_snd) hC, ← Measure.map_apply hG hC]
    exact congrArg (· C) (map_snd_comp μ π hG)
  rw [Measure.prod_apply (hE'.inter hC'), h1, Measure.prod_apply hE',
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hE')]
  exact lintegral_congr fun x => h _ _ (measurable_prodMk_left hE) hC

/-- A sequence is independent if each variable is independent of a σ-algebra that contains the previous
ones. -/
theorem iIndepFun_nat_of_indepFun_lt {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : ℕ → Ω → E} {ℱ : ℕ → MeasurableSpace Ω}
    (hW : ∀ i j, i < j → Measurable[ℱ j] (W i))
    (hind : ∀ j, Indep (ℱ j) (mE.comap (W j)) μ) : iIndepFun W μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s B hB
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert j s hs ih =>
    have hj : j ∉ s := fun h => lt_irrefl _ (hs j h)
    have h1 : MeasurableSet[ℱ j] (⋂ i ∈ s, W i ⁻¹' B i) :=
      @Finset.measurableSet_biInter _ _ (ℱ j) _ s fun i hi =>
        hW i j (hs i hi) (hB i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert hj, Finset.set_biInter_insert, inter_comm,
      (Indep_iff (ℱ j) _ μ).1 (hind j) _ _ h1 ⟨B j, hB j (Finset.mem_insert_self _ _), rfl⟩,
      ih fun i hi => hB i (Finset.mem_insert_of_mem hi), mul_comm]

/-- **Coupling with independent variables.** Let `T j` generate the past of `V` up to `j - m`, with dependence
of `V j` on `T j` at most `a j`. On the product with a sequence of uniform variables, there are `W j` with the
distributions of `V j` and with `E |V j - W j| ≤ 2 ∫_{(0, 2 a j)} Q_{V j}`, independent along every
subsequence with gaps of at least `m`. -/
theorem exists_coupling_sequence {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : ℕ → Type*} [mS : ∀ j, MeasurableSpace (S j)] {T : ∀ j, Ω → S j} {V : ℕ → Ω → ℝ} {a : ℕ → ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hT : ∀ j, Measurable (T j)) (hV : ∀ j, Measurable (V j))
    (hTT : ∀ i j, i ≤ j → Measurable[(mS j).comap (T j)] (T i))
    (hTV : ∀ i j, i + m ≤ j → Measurable[(mS j).comap (T j)] (V i))
    (hmix : ∀ j, LevelMixingLE μ ((mS j).comap (T j)) (V j) (a j)) :
    ∃ W : ℕ → Ω × (ℕ → I) → ℝ, (∀ j, Measurable (W j)) ∧
      (∀ j, (μ.prod (Measure.infinitePi fun _ => volume)).map (W j) = μ.map (V j)) ∧
      (∀ j, ∫⁻ p, ‖V j p.1 - W j p‖ₑ ∂(μ.prod (Measure.infinitePi fun _ => volume)) ≤
        2 * ∫⁻ u in Ioo 0 (2 * a j), normQuantile μ (V j) u) ∧
      ∀ φ : ℕ → ℕ, (∀ i, φ i + m ≤ φ (i + 1)) →
        iIndepFun (fun i => W (φ i)) (μ.prod (Measure.infinitePi fun _ => volume)) := by
  set π : Measure (ℕ → I) := Measure.infinitePi fun _ => volume with hπ
  set P := μ.prod π with hP
  -- the coupling of each variable, first on the product with one uniform variable
  have key : ∀ j, ∃ g : (S j × ℝ) × I → ℝ, Measurable g ∧
      P.map (fun p => (T j p.1, g ((T j p.1, V j p.1), p.2 j))) = (μ.map (T j)).prod (μ.map (V j)) ∧
      ∫⁻ p, ‖V j p.1 - g ((T j p.1, V j p.1), p.2 j)‖ₑ ∂P ≤
        2 * ∫⁻ u in Ioo 0 (2 * a j), normQuantile μ (V j) u := fun j => by
    have hTP : P.map (fun p => T j p.1) = μ.map (T j) := map_fst_comp μ π (hT j)
    have hVP : P.map (fun p => V j p.1) = μ.map (V j) := map_fst_comp μ π (hV j)
    have hQ : normQuantile P (fun p => V j p.1) = normQuantile μ (V j) := by
      refine tailQuantile_eq_of_tail_eq fun t => ?_
      have hB : MeasurableSet {x : ℝ | t < ‖x‖ₑ} := measurableSet_lt measurable_const measurable_eNorm
      have h1 := congrArg (· {x : ℝ | t < ‖x‖ₑ}) hVP
      simp only [Measure.map_apply (hV j) hB] at h1
      rw [Measure.map_apply (show Measurable fun p : Ω × (ℕ → I) => V j p.1 from (hV j).comp measurable_fst) hB]
        at h1
      exact h1
    have hU : P.map (fun p => p.2 j) = volume := by
      rw [hP, map_snd_comp μ π (measurable_pi_apply j), hπ]
      exact Measure.infinitePi_map_eval _ j
    have hind : IndepFun (fun p : Ω × (ℕ → I) => (T j p.1, V j p.1)) (fun p => p.2 j) P :=
      (indepFun_prod (μ := μ) (ν := π) ((hT j).prodMk (hV j)) (measurable_pi_apply j))
    have hmix' : LevelMixingLE P ((mS j).comap fun p => T j p.1) (fun p => V j p.1) (a j) := by
      rintro A ⟨B, hB, rfl⟩ t
      have h1 := hmix j (T j ⁻¹' B) ⟨B, hB, rfl⟩ t
      have h2 : ∀ C : Set Ω, P.real (Prod.fst ⁻¹' C) = μ.real C := fun C => by
        rw [measureReal_def, hP, ← prod_univ, Measure.prod_prod, measure_univ, mul_one]; rfl
      have h3 := h2 (T j ⁻¹' B ∩ {ω | t < V j ω})
      have h4 := h2 (T j ⁻¹' B)
      have h5 := h2 {ω | t < V j ω}
      rw [← h3, ← h4, ← h5] at h1
      exact h1
    obtain ⟨g, hg, h1, h2⟩ := exists_coupling_of_levelMixing (T := fun p : Ω × (ℕ → I) => T j p.1)
      (X := fun p => V j p.1) (U := fun p => p.2 j) ((hT j).comp measurable_fst) ((hV j).comp measurable_fst)
      ((measurable_pi_apply j).comp measurable_snd) hU hind hmix'
    rw [hTP, hVP] at h1
    rw [hQ] at h2
    exact ⟨g, hg, h1, h2⟩
  choose g hg hgT hgL using key
  have hWm : ∀ j, Measurable fun p : Ω × (ℕ → I) => g j ((T j p.1, V j p.1), p.2 j) := fun j =>
    (hg j).comp ((((hT j).comp measurable_fst).prodMk ((hV j).comp measurable_fst)).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hTprob : ∀ j, IsProbabilityMeasure (μ.map (T j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hT j).aemeasurable).2 inferInstance
  have hVprob : ∀ j, IsProbabilityMeasure (μ.map (V j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hV j).aemeasurable).2 inferInstance
  refine ⟨fun j p => g j ((T j p.1, V j p.1), p.2 j), hWm, fun j => ?_, hgL, fun φ hφ => ?_⟩
  · have h1 : P.map (fun p => g j ((T j p.1, V j p.1), p.2 j)) =
        (P.map fun p => (T j p.1, g j ((T j p.1, V j p.1), p.2 j))).map Prod.snd := by
      exact (Measure.map_map measurable_snd (((hT j).comp measurable_fst).prodMk (hWm j))).symm
    rw [h1, hgT j, Measure.map_snd_prod]; simp
  -- the variable `W j` is independent of the past and of the uniform variables used before
  let D : ∀ j : ℕ, Ω × (ℕ → I) → S j × (Finset.range j → I) := fun j p => (T j p.1, fun i => p.2 i)
  have hDm : ∀ j, Measurable (D j) := fun j => ((hT j).comp measurable_fst).prodMk
    (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd)
  have hind : ∀ j, IndepFun (D j) (fun p => g j ((T j p.1, V j p.1), p.2 j)) P := fun j => by
    have h0 : IndepFun (fun x : ℕ → I => x j) (fun x => fun i : Finset.range j => x i) π := by
      have h1 : iIndepFun (fun (i : ℕ) (x : ℕ → I) => x i) π :=
        iIndepFun_infinitePi (P := fun _ => volume) (X := fun _ => id) fun _ => measurable_id
      have h2 := h1.indepFun_finset {j} (Finset.range j) (by simp) fun i => measurable_pi_apply i
      exact h2.comp (measurable_pi_apply (⟨j, Finset.mem_singleton_self j⟩ : ({j} : Finset ℕ))) measurable_id
    have h1 : IndepFun (fun p : Ω × (ℕ → I) => (T j p.1, g j ((T j p.1, V j p.1), p.2 j)))
        (fun p => fun i : Finset.range j => p.2 i) P := by
      have h1 := indepFun_prodMk_fst μ π (measurable_pi_apply j)
        (measurable_pi_iff.2 fun i => measurable_pi_apply _) h0
      have h2 : Measurable fun q : Ω × I => (T j q.1, g j ((T j q.1, V j q.1), q.2)) :=
        ((hT j).comp measurable_fst).prodMk ((hg j).comp
          ((((hT j).comp measurable_fst).prodMk ((hV j).comp measurable_fst)).prodMk measurable_snd))
      exact h1.comp h2 measurable_id
    have hrm : Measurable fun p : Ω × (ℕ → I) => fun i : Finset.range j => p.2 i :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
    have hTWm := ((hT j).comp (measurable_fst (β := ℕ → I))).prodMk (hWm j)
    have h2 := (indepFun_iff_map_prod_eq_prod_map_map hTWm.aemeasurable hrm.aemeasurable).1 h1
    set ρ := P.map fun p : Ω × (ℕ → I) => fun i : Finset.range j => p.2 i with hρ
    have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hrm.aemeasurable).2 inferInstance
    have h3 : P.map (fun p => (D j p, g j ((T j p.1, V j p.1), p.2 j))) =
        ((μ.map (T j)).prod ρ).prod (μ.map (V j)) := by
      rw [← map_prod_prod_comm, ← hgT j]
      erw [← h2]
      rw [Measure.map_map (by fun_prop) (hTWm.prodMk hrm)]
      rfl
    have h4 : P.map (D j) = (μ.map (T j)).prod ρ := by
      have : P.map (D j) = (P.map (fun p => (D j p, g j ((T j p.1, V j p.1), p.2 j)))).map Prod.fst := by
        exact (Measure.map_map measurable_fst ((hDm j).prodMk (hWm j))).symm
      rw [this, h3, Measure.map_fst_prod]; simp
    have h5 : P.map (fun p => g j ((T j p.1, V j p.1), p.2 j)) = μ.map (V j) := by
      have : P.map (fun p => g j ((T j p.1, V j p.1), p.2 j)) =
          (P.map (fun p => (D j p, g j ((T j p.1, V j p.1), p.2 j)))).map Prod.snd := by
        exact (Measure.map_map measurable_snd ((hDm j).prodMk (hWm j))).symm
      rw [this, h3, Measure.map_snd_prod]; simp
    rw [indepFun_iff_map_prod_eq_prod_map_map (hDm j).aemeasurable (hWm j).aemeasurable, h3, h4, h5]
  have hφm : ∀ i j, i < j → φ i + m ≤ φ j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact hφ i
    | succ j _ ih => have := hφ j; omega
  refine iIndepFun_nat_of_indepFun_lt (ℱ := fun j => MeasurableSpace.comap (D (φ j)) inferInstance)
    (fun i j hij => ?_) fun j => hind (φ j)
  have hl := hφm i j hij
  set l := φ i
  set k := φ j
  have hDc : Measurable[MeasurableSpace.comap (D k) inferInstance] (D k) := comap_measurable _
  have hTc : MeasurableSpace.comap (fun p : Ω × (ℕ → I) => T k p.1) (mS k) ≤
      MeasurableSpace.comap (D k) inferInstance := (measurable_fst.comp hDc).comap_le
  have hfst : ∀ C, MeasurableSet[(mS k).comap (T k)] C →
      MeasurableSet[MeasurableSpace.comap (D k) inferInstance] (Prod.fst ⁻¹' C : Set (Ω × (ℕ → I))) := by
    rintro _ ⟨B, hB, rfl⟩
    exact hTc _ ⟨B, hB, rfl⟩
  have h1 : Measurable[MeasurableSpace.comap (D k) inferInstance] fun p : Ω × (ℕ → I) => p.2 l :=
    (measurable_pi_apply (⟨l, Finset.mem_range.2 (by omega)⟩ : Finset.range k)).comp (measurable_snd.comp hDc)
  have h2 : Measurable[MeasurableSpace.comap (D k) inferInstance] fun p : Ω × (ℕ → I) => T l p.1 :=
    fun B hB => hfst _ (hTT l k (by omega) hB)
  have h3 : Measurable[MeasurableSpace.comap (D k) inferInstance] fun p : Ω × (ℕ → I) => V l p.1 :=
    fun B hB => hfst _ (hTV l k hl hB)
  exact (hg l).comp ((h2.prodMk h3).prodMk h1)

end StrongMixing
