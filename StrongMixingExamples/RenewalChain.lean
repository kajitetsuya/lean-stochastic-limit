/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import StrongMixing
import Mathlib.Probability.IdentDistribIndep

/-!
# A stationary Markov chain with geometric mixing rates

At each time `t` the chain keeps its value (when `(ζ t).1 = false`, with probability `ρ < 1`) or takes the fresh value
`(ζ t).2`. The pairs `ζ t` are independent and identically distributed, and the values are bounded. The chain is
stationary, its dependence has infinite range, and its covariances are `ρ ^ k v`. For fair coin flips and fair signs, it
is the symmetric two-state chain.

## Main results

* `exists_coupling_chain`: the future agrees with variables that are independent of the past, up to an event of
  probability `ρ ^ k`.
* `strongMixing_chain`: the strong mixing coefficients are at most `2 ρ ^ k`.
* `covariance_cchain`: the covariances.
* `clt_chain`: the central limit theorem, with variance `v (1 + ρ) / (1 - ρ)`.
* `lil_chain`, `fourth_moment_chain`: the bounded law of the iterated logarithm, and the fourth moments of the partial
  sums.
* `clt_two_state`: a two-state chain on `{-1, 1}` for which the variance of the limit is `3`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set StrongMixing LongRunVariance
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace StrongMixingExamples.RenewalChain

theorem prodMk' {Ω α β : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β] {f : Ω → α} {g : Ω → β}
    (hf : Measurable[m] f) (hg : Measurable[m] g) : Measurable[m] fun ω => (f ω, g ω) := hf.prodMk hg

theorem pi' {Ω α : Type*} {m : MeasurableSpace Ω} [MeasurableSpace α] {f : ℕ → Ω → α}
    (hf : ∀ n, Measurable[m] (f n)) : Measurable[m] fun ω n => f n ω := Measurable.of_eval hf

/-- The value at the first renewal, looking back. -/
noncomputable def firstVal (z : ℕ → Bool × ℝ) : ℝ :=
  open scoped Classical in if h : ∃ n, (z n).1 = true then (z (Nat.find h)).2 else 0

theorem firstVal_eq (z : ℕ → Bool × ℝ) :
    firstVal z = if (z 0).1 = true then (z 0).2 else firstVal fun n => z (n + 1) := by
  classical
  unfold firstVal
  by_cases h0 : (z 0).1 = true
  · have h : ∃ n, (z n).1 = true := ⟨0, h0⟩
    rw [dite_eq_left h, ite_eq_left h0, (Nat.find_eq_zero h).2 h0]
  · rw [ite_eq_right h0]
    by_cases h2 : ∃ n, (z (n + 1)).1 = true
    · have h1 : ∃ n, (z n).1 = true := ⟨_, h2.choose_spec⟩
      rw [dite_eq_left h1, dite_eq_left h2, Nat.find_comp_succ h1 h2 h0]
    · have h1 : ¬ ∃ n, (z n).1 = true := by
        rintro ⟨n, hn⟩
        cases n with
        | zero => exact h0 hn
        | succ n => exact h2 ⟨n, hn⟩
      rw [dite_eq_right h1, dite_eq_right h2]

theorem measurable_firstVal : Measurable firstVal := by
  classical
  have h1 : ∀ n, MeasurableSet {z : ℕ → Bool × ℝ | (z n).1 = true} := fun n =>
    (measurable_fst.comp (measurable_pi_apply n)) (measurableSet_singleton true)
  intro s hs
  have e : firstVal ⁻¹' s = (⋃ n, ({z | (z n).1 = true} ∩ ⋂ k ∈ Iio n, {z | (z k).1 = true}ᶜ) ∩ {z | (z n).2 ∈ s}) ∪
      ((⋂ n, {z | (z n).1 = true}ᶜ) ∩ {_z | (0 : ℝ) ∈ s}) := by
    ext z
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, mem_Iio]
    unfold firstVal
    by_cases h : ∃ n, (z n).1 = true
    · rw [dite_eq_left h]
      constructor
      · intro hz
        exact .inl ⟨Nat.find h, ⟨Nat.find_spec h, fun k hk => Nat.find_min h hk⟩, hz⟩
      · rintro (⟨n, ⟨h2, h3⟩, h4⟩ | ⟨h2, _⟩)
        · rwa [(Nat.find_eq_iff h).2 ⟨h2, h3⟩]
        · exact absurd h.choose_spec (h2 _)
    · rw [dite_eq_right h]
      constructor
      · exact fun hz => .inr ⟨fun n hn => h ⟨n, hn⟩, hz⟩
      · rintro (⟨n, ⟨h2, _⟩, _⟩ | ⟨_, h3⟩)
        · exact absurd ⟨n, h2⟩ h
        · exact h3
  rw [e]
  refine (MeasurableSet.iUnion fun n => ((h1 n).inter (.biInter (to_countable _) fun k _ => (h1 k).compl)).inter
    ((measurable_snd.comp (measurable_pi_apply n)) hs)).union ((MeasurableSet.iInter fun n => (h1 n).compl).inter ?_)
  exact .const _

theorem abs_firstVal_le {z : ℕ → Bool × ℝ} {M : ℝ} (hM : 0 ≤ M) (h : ∀ n, |(z n).2| ≤ M) : |firstVal z| ≤ M := by
  unfold firstVal
  split_ifs
  · exact h _
  · simpa using hM

/-- The chain run for `k` steps from the value `x`. -/
def run (x : ℝ) (z : ℕ → Bool × ℝ) : ℕ → ℝ
  | 0 => x
  | k + 1 => if (z (k + 1)).1 = true then (z (k + 1)).2 else run x z k

theorem run_eq_of_exists {x y : ℝ} {z : ℕ → Bool × ℝ} {k : ℕ} (h : ∃ i ∈ Finset.Icc 1 k, (z i).1 = true) :
    run x z k = run y z k := by
  induction k with
  | zero => obtain ⟨i, hi, _⟩ := h; simp at hi
  | succ k ih =>
    simp only [run]
    split_ifs with h1
    · rfl
    · refine ih ?_
      obtain ⟨i, hi, h2⟩ := h
      rw [Finset.mem_Icc] at hi
      refine ⟨i, Finset.mem_Icc.2 ⟨hi.1, ?_⟩, h2⟩
      rcases Nat.lt_or_ge k i with h3 | h3
      · obtain rfl : i = k + 1 := by omega
        exact absurd h2 h1
      · exact h3

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ζ : ℤ → Ω → Bool × ℝ}

theorem measurable_run {m : MeasurableSpace Ω} {x : Ω → ℝ} {z : ℕ → Ω → Bool × ℝ} (hx : Measurable[m] x) {k : ℕ}
    (hz : ∀ i, 1 ≤ i → i ≤ k → Measurable[m] (z i)) : Measurable[m] fun ω => run (x ω) (fun i => z i ω) k := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    have h := hz (k + 1) (by omega) le_rfl
    simp only [run]
    exact Measurable.ite ((measurable_fst.comp h) (measurableSet_singleton true)) (measurable_snd.comp h)
      (ih fun i h1 h2 => hz i h1 (by omega))

/-- **A σ-field is weakly dependent on a variable that has an independent copy up to a small event.** -/
theorem alphaMixingLE_of_eq_off {β : Type*} [mβ : MeasurableSpace β] {m : MeasurableSpace Ω}
    {Z Z' : Ω → β} (hind : Indep m (mβ.comap Z') μ) {N : Set Ω}
    (hN : ∀ ω, ω ∉ N → Z ω = Z' ω) {δ : ℝ} (hδ : μ.real N ≤ δ) : AlphaMixingLE μ m (mβ.comap Z) (2 * δ) := by
  rintro A _ hA ⟨B, hB, rfl⟩
  have hd : ∀ A : Set Ω, |μ.real (A ∩ Z ⁻¹' B) - μ.real (A ∩ Z' ⁻¹' B)| ≤ δ := fun A => by
    have h1 : A ∩ Z ⁻¹' B ⊆ A ∩ Z' ⁻¹' B ∪ N := fun ω hω => by
      by_cases h : ω ∈ N
      · exact .inr h
      · exact .inl ⟨hω.1, by simpa [mem_preimage, hN ω h] using hω.2⟩
    have h2 : A ∩ Z' ⁻¹' B ⊆ A ∩ Z ⁻¹' B ∪ N := fun ω hω => by
      by_cases h : ω ∈ N
      · exact .inr h
      · exact .inl ⟨hω.1, by simpa [mem_preimage, hN ω h] using hω.2⟩
    have h3 := (measureReal_mono h1 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    have h4 := (measureReal_mono h2 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    rw [abs_le]; constructor <;> linarith
  have h5 : μ.real (A ∩ Z' ⁻¹' B) = μ.real A * μ.real (Z' ⁻¹' B) := by
    rw [measureReal_def, (Indep_iff _ _ μ).1 hind A _ hA ⟨B, hB, rfl⟩, ENNReal.toReal_mul]; rfl
  have h6 := hd univ
  simp only [univ_inter] at h6
  have h7 := hd A
  rw [h5] at h7
  have hA1 : μ.real A ≤ 1 := measureReal_le_one
  have hA0 : 0 ≤ μ.real A := measureReal_nonneg
  have h8 : |μ.real A * (μ.real (Z ⁻¹' B) - μ.real (Z' ⁻¹' B))| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hA0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hA1).trans h6
  rw [abs_le] at h7 h8 ⊢
  constructor <;> nlinarith

/-! ### The chain -/

noncomputable def chain (ζ : ℤ → Ω → Bool × ℝ) (t : ℤ) (ω : Ω) : ℝ := firstVal fun n => ζ (t - n) ω

omit mΩ in
theorem chain_succ (t : ℤ) (ω : Ω) :
    chain ζ (t + 1) ω = if (ζ (t + 1) ω).1 = true then (ζ (t + 1) ω).2 else chain ζ t ω := by
  unfold chain
  rw [firstVal_eq]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]

omit mΩ in
theorem chain_add (t : ℤ) (k : ℕ) (ω : Ω) : chain ζ (t + k) ω = run (chain ζ t ω) (fun i => ζ (t + i) ω) k := by
  induction k with
  | zero => simp [run]
  | succ k ih => simp only [run]; rw [← ih, Nat.cast_succ, ← add_assoc, chain_succ]

/-- The information at time `t`: the value and the innovation. -/
@[instance_reducible]
noncomputable def info (ζ : ℤ → Ω → Bool × ℝ) (t : ℤ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => (chain ζ t ω, ζ t ω)) inferInstance

section

variable (hζ : ∀ t, Measurable (ζ t))

/-- The σ-field of the innovations with times in `s`. -/
@[instance_reducible]
def inn (ζ : ℤ → Ω → Bool × ℝ) (s : Set ℤ) : MeasurableSpace Ω :=
  ⨆ t ∈ s, MeasurableSpace.comap (ζ t) inferInstance

omit mΩ in
theorem measurable_inn {s : Set ℤ} {t : ℤ} (h : t ∈ s) : Measurable[inn ζ s] (ζ t) :=
  measurable_iff_comap_le.2 (le_iSup₂ (f := fun t (_ : t ∈ s) => MeasurableSpace.comap (ζ t) inferInstance) t h)

omit mΩ in
theorem measurable_chain_inn {s t : ℤ} (h : t ≤ s) : Measurable[inn ζ (Iic s)] (chain ζ t) :=
  measurable_firstVal.comp (pi' fun n =>
    measurable_inn (show t - (n : ℤ) ∈ Iic s by simp only [mem_Iic]; omega))

omit mΩ in
theorem pastSigmaAlgebra_le (t : ℤ) : pastSigmaAlgebra (info ζ) t ≤ inn ζ (Iic t) := iSup₂_le fun s hs => by
  exact measurable_iff_comap_le.1 (prodMk' (measurable_chain_inn hs)
    (measurable_inn hs))

omit mΩ in
theorem futureSigmaAlgebra_le (t : ℤ) : futureSigmaAlgebra (info ζ) t ≤
    MeasurableSpace.comap (fun ω => (chain ζ t ω, fun i : ℕ => ζ (t + i) ω)) inferInstance := iSup₂_le fun s hs => by
  obtain ⟨k, rfl⟩ := Int.le.dest hs
  set m := MeasurableSpace.comap (fun ω => (chain ζ t ω, fun i : ℕ => ζ (t + i) ω)) inferInstance
  have h0 : Measurable[m] fun ω => (chain ζ t ω, fun i : ℕ => ζ (t + i) ω) := comap_measurable _
  have h1 : ∀ i : ℕ, Measurable[m] (ζ (t + i)) := fun i => (measurable_pi_apply i).comp (measurable_snd.comp h0)
  have h2 : Measurable[m] (chain ζ (t + k)) := by
    rw [show chain ζ (t + k) = fun ω => run (chain ζ t ω) (fun i => ζ (t + i) ω) k from funext (chain_add t k)]
    exact measurable_run (measurable_fst.comp h0) fun i _ _ => h1 i
  exact measurable_iff_comap_le.1 (prodMk' h2 (h1 k))

include hζ

theorem inn_le (s : Set ℤ) : inn ζ s ≤ mΩ := iSup₂_le fun t _ => (hζ t).comap_le

theorem measurable_chain (t : ℤ) : Measurable (chain ζ t) := (measurable_chain_inn le_rfl).mono (inn_le hζ _) le_rfl

theorem info_le (t : ℤ) : info ζ t ≤ mΩ := ((measurable_chain hζ t).prodMk (hζ t)).comap_le

variable (hi : iIndepFun ζ μ) {ρ : ℝ} (hρ : ∀ t, μ.real {ω | (ζ t ω).1 = false} = ρ)

include hi

theorem indep_inn {s t : Set ℤ} (h : Disjoint s t) : Indep (inn ζ s) (inn ζ t) μ :=
  indep_iSup_of_disjoint (fun t => (hζ t).comap_le) hi h

include hρ

/-- **Coupling.** The value at time `t + k` and the innovations from time `t + k` on agree with variables that are
independent of the past up to time `t`, unless there is no renewal at the times `t + 1, …, t + k`. -/
theorem exists_coupling_chain (k : ℕ) (t : ℤ) : ∃ (Z' : Ω → ℝ × (ℕ → Bool × ℝ)) (N : Set Ω), Measurable Z' ∧
    Indep (inn ζ (Iic t)) (MeasurableSpace.comap Z' inferInstance) μ ∧
    (∀ ω, ω ∉ N → (chain ζ (t + k) ω, fun i : ℕ => ζ (t + k + i) ω) = Z' ω) ∧ μ.real N ≤ ρ ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨fun _ => (0, fun _ => (false, 0)), univ, measurable_const, by
      rw [MeasurableSpace.comap_const]; exact indep_bot_right _, fun ω h => absurd (mem_univ ω) h, by simp⟩
  let Z' : Ω → ℝ × (ℕ → Bool × ℝ) := fun ω => (run 0 (fun i => ζ (t + i) ω) k, fun i => ζ (t + k + i) ω)
  have hZ'm : Measurable[inn ζ (Ioi t)] Z' :=
    prodMk'
      (measurable_run (m := inn ζ (Ioi t)) (x := fun _ => 0) (z := fun i => ζ (t + i)) (@measurable_const _ _ _ (inn ζ (Ioi t)) _)
        fun i h1 _ => measurable_inn (show t + (i : ℤ) ∈ Ioi t by simp only [mem_Ioi]; omega))
      (pi' fun i => measurable_inn (show t + (k : ℤ) + (i : ℤ) ∈ Ioi t by simp only [mem_Ioi]; omega))
  refine ⟨Z', ⋂ i ∈ Finset.Icc 1 k, ζ (t + (i : ℕ)) ⁻¹' {d | d.1 = false}, hZ'm.mono (inn_le hζ _) le_rfl,
    indep_of_indep_of_le_right (indep_inn hζ hi (Set.disjoint_left.2 fun x h1 h2 => absurd (mem_Ioi.1 h2) (not_lt.2 (mem_Iic.1 h1))))
      (measurable_iff_comap_le.1 hZ'm), fun ω hω => ?_, ?_⟩
  · refine Prod.ext ?_ rfl
    simp only [Z']
    rw [chain_add]
    refine run_eq_of_exists ?_
    simpa only [mem_iInter, mem_preimage, mem_ofPred_eq, not_forall, Bool.not_eq_false, exists_prop] using hω
  · have hinj : Function.Injective fun i : ℕ => t + (i : ℤ) := fun i j h => by simpa using h
    have h1 := (hi.precomp hinj).measure_inter_preimage_eq_mul (Finset.Icc 1 k) (sets := fun _ => {d | d.1 = false})
      fun i _ => measurable_fst (measurableSet_singleton false)
    rw [measureReal_def, h1, ENNReal.toReal_prod]
    refine le_of_eq ?_
    rw [Finset.prod_congr rfl fun i _ => (show (μ (ζ (t + (i : ℕ)) ⁻¹' {d | d.1 = false})).toReal = ρ from hρ _)]
    simp

/-- **The chain is strongly mixing at the geometric rate `2 ρ ^ k`.** -/
theorem strongMixing_chain (k : ℕ) (t : ℤ) :
    AlphaMixingLE μ (pastSigmaAlgebra (info ζ) t) (futureSigmaAlgebra (info ζ) (t + k)) (2 * ρ ^ k) := by
  obtain ⟨Z', N, _, h1, h2, h3⟩ := exists_coupling_chain hζ hi hρ k t
  exact (alphaMixingLE_of_eq_off h1 h2 h3).mono (pastSigmaAlgebra_le t) (futureSigmaAlgebra_le (t + k)) le_rfl

end

/-! ### Stationarity, moments, and covariances -/

section

variable (hζ : ∀ t, Measurable (ζ t)) (hi : iIndepFun ζ μ) (hd : ∀ t, IdentDistrib (ζ t) (ζ 0) μ μ)

include hζ hi hd

/-- The law of the reversed innovations does not depend on the time. -/
theorem identDistrib_back (s t : ℤ) : IdentDistrib (fun ω (n : ℕ) => ζ (s - n) ω) (fun ω (n : ℕ) => ζ (t - n) ω) μ μ := by
  have h := fun s : ℤ => hi.precomp (g := fun n : ℕ => s - (n : ℤ)) fun i j h => by simpa using h
  exact IdentDistrib.pi (fun n => (hd _).trans (hd _).symm) (h s) (h t)

theorem identDistrib_chain (s t : ℤ) : IdentDistrib (chain ζ s) (chain ζ t) μ μ :=
  (identDistrib_back hζ hi hd s t).comp measurable_firstVal

/-- The chain, centered. -/
noncomputable def cchain (μ : Measure Ω) (ζ : ℤ → Ω → Bool × ℝ) (t : ℤ) (ω : Ω) : ℝ := chain ζ t ω - ∫ ω, chain ζ 0 ω ∂μ

variable {ρ : ℝ} (hρ : μ.real {ω | (ζ 0 ω).1 = false} = ρ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t ω, |(ζ t ω).2| ≤ M)

omit hζ hi hd [IsProbabilityMeasure μ] mΩ in
include hM hb in
theorem abs_chain_le (t : ℤ) (ω : Ω) : |chain ζ t ω| ≤ M := abs_firstVal_le hM fun _ => hb _ _

include hM hb

theorem abs_cchain_le (t : ℤ) (ω : Ω) : |cchain μ ζ t ω| ≤ 2 * M := by
  have h1 : |∫ ω, chain ζ 0 ω ∂μ| ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := chain ζ 0) (C := M) (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_chain_le hM hb 0 ω)
    simpa using this
  have h2 := abs_chain_le hM hb t ω
  unfold cchain
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

theorem memLp_cchain (t : ℤ) (p : ℝ≥0∞) : MemLp (cchain μ ζ t) p μ :=
  MemLp.of_bound ((measurable_chain hζ t).sub_const _).aestronglyMeasurable (2 * M)
    (.of_forall fun ω => abs_cchain_le hζ hi hd hM hb t ω)

theorem integral_cchain (t : ℤ) : ∫ ω, cchain μ ζ t ω ∂μ = 0 := by
  have h1 : Integrable (chain ζ t) μ :=
    .of_bound (measurable_chain hζ t).aestronglyMeasurable M (.of_forall fun ω => abs_chain_le hM hb t ω)
  unfold cchain
  rw [integral_sub h1 (integrable_const _), (identDistrib_chain hζ hi hd t 0).integral_eq]; simp

include hρ

/-- One step of the chain, tested against a bounded variable known at time `t`. -/
theorem integral_mul_chain_succ {t : ℤ} {Y : Ω → ℝ} (hY : Measurable[inn ζ (Iic t)] Y) {C : ℝ} (hC : ∀ ω, |Y ω| ≤ C)
    {f : ℝ → ℝ} (hf : Measurable f) {F : ℝ} (hF : ∀ x, |x| ≤ M → |f x| ≤ F) :
    ∫ ω, Y ω * f (chain ζ (t + 1) ω) ∂μ = ρ * (∫ ω, Y ω * f (chain ζ t ω) ∂μ) +
      (∫ ω, Y ω ∂μ) * ∫ ω, (if (ζ 0 ω).1 = true then f (ζ 0 ω).2 else 0) ∂μ := by
  have hYm : Measurable Y := hY.mono (inn_le hζ _) le_rfl
  let g : Bool × ℝ → ℝ := fun d => if d.1 = false then 1 else 0
  let h : Bool × ℝ → ℝ := fun d => if d.1 = true then f d.2 else 0
  have hg : Measurable g := Measurable.ite (measurable_fst (measurableSet_singleton false)) measurable_const measurable_const
  have hh : Measurable h := Measurable.ite (measurable_fst (measurableSet_singleton true)) (hf.comp measurable_snd) measurable_const
  have hind : ∀ {V : Ω → ℝ}, Measurable[inn ζ (Iic t)] V → ∀ {k : Bool × ℝ → ℝ}, Measurable k →
      IndepFun V (fun ω => k (ζ (t + 1) ω)) μ := fun {V} hV {k} hk => by
    refine (IndepFun_iff_Indep _ _ μ).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (indep_inn hζ hi (s := Iic t) (t := {t + 1}) ?_) ?_) hV.comap_le)
    · rw [Set.disjoint_singleton_right]; simp
    · exact (hk.comp (measurable_inn (mem_singleton (t + 1)))).comap_le
  have hYf : Measurable[inn ζ (Iic t)] fun ω => Y ω * f (chain ζ t ω) := hY.mul (hf.comp (measurable_chain_inn le_rfl))
  have e : ∀ ω, Y ω * f (chain ζ (t + 1) ω) = Y ω * f (chain ζ t ω) * g (ζ (t + 1) ω) + Y ω * h (ζ (t + 1) ω) := fun ω => by
    rw [chain_succ]
    simp only [g, h]
    rcases (ζ (t + 1) ω).1.eq_false_or_eq_true with h | h <;> simp [h]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProbabilityMeasure μ).some)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0 (by simpa using hM))
  have hg1 : ∀ d, |g d| ≤ 1 := fun d => by simp only [g]; split_ifs <;> simp
  have hi1 : Integrable (fun ω => Y ω * f (chain ζ t ω) * g (ζ (t + 1) ω)) μ :=
    .of_bound ((hYf.mono (inn_le hζ _) le_rfl).mul (hg.comp (hζ _))).aestronglyMeasurable (C * F * 1) (.of_forall fun ω => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul (hC ω) (hF _ (abs_chain_le hM hb t ω)) (norm_nonneg _) hC0) (hg1 _) (norm_nonneg _) (by positivity))
  have hi2 : Integrable (fun ω => Y ω * h (ζ (t + 1) ω)) μ :=
    .of_bound (hYm.mul (hh.comp (hζ _))).aestronglyMeasurable (C * F) (.of_forall fun ω => by
      rw [norm_mul]
      refine mul_le_mul (hC ω) ?_ (norm_nonneg _) hC0
      simp only [h]
      split_ifs
      · exact hF _ (hb _ _)
      · simpa using hF0)
  simp_rw [e]
  rw [integral_add hi1 hi2,
    (hind hYf hg).integral_fun_mul_eq_mul_integral (hYf.mono (inn_le hζ _) le_rfl).aestronglyMeasurable (hg.comp (hζ _)).aestronglyMeasurable,
    (hind hY hh).integral_fun_mul_eq_mul_integral hYm.aestronglyMeasurable (hh.comp (hζ _)).aestronglyMeasurable]
  have e1 : ∫ ω, g (ζ (t + 1) ω) ∂μ = ρ := by
    rw [show ∫ ω, g (ζ (t + 1) ω) ∂μ = ∫ ω, g (ζ 0 ω) ∂μ from ((hd (t + 1)).comp hg).integral_eq, ← hρ,
      ← integral_indicator_one (show MeasurableSet {ω | (ζ 0 ω).1 = false} from (hζ 0) (measurable_fst (measurableSet_singleton false)))]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp [g, indicator_apply]
  have e2 : ∫ ω, h (ζ (t + 1) ω) ∂μ = ∫ ω, h (ζ 0 ω) ∂μ := ((hd (t + 1)).comp hh).integral_eq
  rw [e1, e2, mul_comm _ ρ]

/-- **The covariances of the chain.** -/
theorem covariance_cchain (s : ℤ) (k : ℕ) :
    ∫ ω, cchain μ ζ s ω * cchain μ ζ (s + k) ω ∂μ = ρ ^ k * ∫ ω, cchain μ ζ 0 ω ^ 2 ∂μ := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, add_zero, pow_zero, one_mul, ← sq]
    exact ((identDistrib_chain hζ hi hd s 0).comp (u := fun x => (x - ∫ ω, chain ζ 0 ω ∂μ) ^ 2) (by fun_prop)).integral_eq
  | succ k ih =>
    have h := integral_mul_chain_succ hζ hi hd hρ hM hb (t := s + k) (Y := cchain μ ζ s)
      ((measurable_chain_inn (by omega)).sub_const _) (abs_cchain_le hζ hi hd hM hb s)
      (f := fun x => x - ∫ ω, chain ζ 0 ω ∂μ) (by fun_prop) (F := M + |∫ ω, chain ζ 0 ω ∂μ|)
      (fun x hx => (abs_sub _ _).trans (by linarith))
    rw [integral_cchain hζ hi hd hM hb s, zero_mul, add_zero] at h
    rw [Nat.cast_succ, ← add_assoc]
    refine h.trans ?_
    rw [show (∫ ω, cchain μ ζ s ω * (chain ζ (s + k) ω - ∫ ω, chain ζ 0 ω ∂μ) ∂μ) = _ from ih]
    ring

/-- The stationary moments: `(1 - ρ) E f(X 0) = E[f(ε); renewal]`. With `f = 1`, `x`, `x²`, the variance of the
chain is that of the fresh values given a renewal, so it is positive unless these are constant. -/
theorem moment_chain {f : ℝ → ℝ} (hf : Measurable f) {F : ℝ} (hF : ∀ x, |x| ≤ M → |f x| ≤ F) :
    (1 - ρ) * ∫ ω, f (chain ζ 0 ω) ∂μ = ∫ ω, (if (ζ 0 ω).1 = true then f (ζ 0 ω).2 else 0) ∂μ := by
  have h := integral_mul_chain_succ hζ hi hd hρ hM hb (t := 0) (Y := fun _ => 1)
    (@measurable_const _ _ _ (inn ζ (Iic 0)) _) (C := 1) (fun _ => by simp) hf hF
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  rw [show (∫ ω, f (chain ζ (0 + 1) ω) ∂μ) = ∫ ω, f (chain ζ 0 ω) ∂μ from
    ((identDistrib_chain hζ hi hd (0 + 1) 0).comp hf).integral_eq] at h
  linarith

/-! ### Limit theorems -/

variable (hρ1 : ρ < 1)

include hρ1

omit hζ hi hd hM hb in
theorem rate_nonneg : 0 ≤ ρ := hρ ▸ measureReal_nonneg

omit hζ hi hd hM hb in
theorem summable_rate : Summable fun k : ℕ => 2 * ρ ^ k :=
  (summable_geometric_of_lt_one (rate_nonneg hρ hρ1) hρ1).mul_left 2

/-- **Central limit theorem for the chain.** -/
theorem clt_chain : TendstoInDistribution
    (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), cchain μ ζ t ω) atTop id (fun _ => μ)
      (gaussianReal 0 ((∫ ω, cchain μ ζ 0 ω ^ 2 ∂μ) * ((1 + ρ) / (1 - ρ))).toNNReal) := by
  have hρ0 := rate_nonneg hρ hρ1
  have hρt : ∀ t, μ.real {ω | (ζ t ω).1 = false} = ρ := fun t => by
    rw [← hρ, measureReal_def, measureReal_def]
    exact congrArg _ ((hd t).measure_mem_eq (measurable_fst (measurableSet_singleton false)))
  have h := tendstoInDistribution_sum_of_covarianceStationary (X := cchain μ ζ) (info_le hζ)
    (strongMixing_chain hζ hi hρt)
    (mixingIntegral_ne_top_of_bounded (.of_forall (abs_cchain_le hζ hi hd hM hb 0)) (fun k => by positivity)
      (summable_rate hρ hρ1))
    (fun t => by
      have h0 : Measurable[info ζ t] fun ω => (chain ζ t ω, ζ t ω) := comap_measurable _
      exact ((measurable_fst.comp h0).sub_const _).stronglyMeasurable)
    (fun t => (identDistrib_chain hζ hi hd t 0).comp (u := fun x => x - ∫ ω, chain ζ 0 ω ∂μ) (by fun_prop))
    (memLp_cchain hζ hi hd hM hb 0 2) (integral_cchain hζ hi hd hM hb 0) (γ := fun k => ρ ^ k * ∫ ω, cchain μ ζ 0 ω ^ 2 ∂μ)
    (fun s k => covariance_cchain hζ hi hd hρ hM hb s k)
  convert h using 3
  have h1 : 1 - ρ ≠ 0 := by linarith
  rw [tsum_mul_right]
  simp_rw [pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_lt_one hρ0 hρ1]
  field_simp
  ring

/-! The one-sided theorems, for the chain at the times `0, 1, 2, …`. -/

omit hρ1 in
theorem mixing_nat (j i : ℕ) : AlphaMixingLE μ
    ((⟨fun n : ℕ => pastSigmaAlgebra (info ζ) n, fun _ _ h => biSup_mono fun _ hs => le_trans (mem_Iic.1 hs) (Int.ofNat_le.2 h),
      fun _ => iSup₂_le fun s _ => info_le hζ s⟩ : Filtration ℕ mΩ) j)
      (sequenceFutureSigmaAlgebra (fun (n : ℕ) => cchain μ ζ n) (j + i)) (2 * ρ ^ i) := by
  have hρt : ∀ t, μ.real {ω | (ζ t ω).1 = false} = ρ := fun t => by
    rw [← hρ, measureReal_def, measureReal_def]
    exact congrArg _ ((hd t).measure_mem_eq (measurable_fst (measurableSet_singleton false)))
  refine (strongMixing_chain hζ hi hρt i j).mono le_rfl (iSup₂_le fun k hk => ?_) le_rfl
  have h0 : Measurable[info ζ k] fun ω => (chain ζ k ω, ζ k ω) := comap_measurable _
  have h1 : info ζ k ≤ futureSigmaAlgebra (info ζ) (j + i) :=
    le_iSup₂ (f := fun s (_ : s ∈ Ici ((j : ℤ) + i)) => info ζ s) (k : ℤ) (by simp only [mem_Ici]; omega)
  exact (((measurable_fst.comp h0).sub_const _).mono h1 le_rfl).comap_le

omit hζ hi hd hM hb in
theorem lintegral_mixingLength_ne_top (s : ℕ) :
    ∫⁻ u in Ioo 0 1, mixingLength (fun k => 2 * ρ ^ k) u ^ ((s : ℝ) + 1) ≠ ∞ := by
  have hρ0 := rate_nonneg hρ hρ1
  refine lintegral_mixingLength_rpow_ne_top (by linarith [s.cast_nonneg (α := ℝ)]) ?_
  have h1 : Summable fun k : ℕ => ((k : ℝ) + 1) ^ s * (2 * (2 * ρ ^ k)) := by
    have h := (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one s (r := ρ) (by rwa [Real.norm_of_nonneg hρ0]))
    rcases eq_or_lt_of_le hρ0 with h0 | h0
    · exact summable_of_ne_finset_zero (s := {0}) fun k hk => by
        rw [Finset.mem_singleton] at hk; simp [← h0, hk]
    · refine (h.mul_left (4 / ρ)).congr fun k => ?_
      push_cast
      field_simp
      ring
  have h2 := h1.tsum_ofReal_ne_top
  convert h2 using 3 with k
  rw [add_sub_cancel_right, Real.rpow_natCast, ← ENNReal.ofReal_mul (by positivity)]

/-- **Bounded law of the iterated logarithm for the chain.** -/
theorem lil_chain : ∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
    |∑ i ∈ Finset.range n, cchain μ ζ i ω| ≤ C * √(n * Real.log (Real.log n)) := by
  have hρ0 := rate_nonneg hρ hρ1
  refine exists_ae_eventually_abs_sum_le_of_mixing (X := fun n : ℕ => cchain μ ζ n) (isQuantileBound_tailQuantile μ (fun ω => ‖cchain μ ζ 0 ω‖ₑ))
    (fun i j h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le h) zero_le_two) (fun i => ?_)
    (fun i => memLp_cchain hζ hi hd hM hb i 2) (fun i => integral_cchain hζ hi hd hM hb i)
    (mixing_nat hζ hi hd hρ hM hb) (fun k u _ => (normQuantile_eq_of_identDistrib
      ((identDistrib_chain hζ hi hd k 0).comp (u := fun x => x - ∫ ω, chain ζ 0 ω ∂μ) (by fun_prop)) u).le) ?_
  · have h0 : Measurable[info ζ i] fun ω => (chain ζ i ω, ζ i ω) := comap_measurable _
    exact (((measurable_fst.comp h0).sub_const _).mono (le_iSup₂ (f := fun s (_ : s ∈ Iic (i : ℤ)) => info ζ s) (i : ℤ) (mem_Iic.2 le_rfl))
      le_rfl).stronglyMeasurable
  · have h1 := lintegral_mixingLength_ne_top hρ hρ1 0
    simp only [Nat.cast_zero, zero_add, ENNReal.rpow_one] at h1
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h1 (b := ENNReal.ofReal (2 * M) ^ 2) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) ?_
    rw [← lintegral_mul_const' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact lintegral_mono fun u => mul_le_mul' le_rfl (pow_le_pow_left (tailQuantile_le_of_ae_le (.of_forall fun ω => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (abs_cchain_le hζ hi hd hM hb 0 ω)) u) 2)

/-- The fourth moments of the partial sums have the order `n ^ 2`. -/
theorem fourth_moment_chain : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ n : ℕ,
    ∫⁻ ω, ⨆ k ≤ n, ‖∑ i ∈ Finset.range k, cchain μ ζ i ω‖ₑ ^ (4 : ℝ) ∂μ ≤ C * (n : ℝ≥0∞) ^ ((4 : ℝ) / 2) := by
  have hρ0 := rate_nonneg hρ hρ1
  refine exists_forall_lintegral_iSup_rpow_le (X := fun n : ℕ => cchain μ ζ n) (isQuantileBound_tailQuantile μ (fun ω => ‖cchain μ ζ 0 ω‖ₑ))
    (fun i j h => mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le h) zero_le_two) (fun i => ?_)
    (fun i => memLp_cchain hζ hi hd hM hb i 2) (fun i => integral_cchain hζ hi hd hM hb i)
    (mixing_nat hζ hi hd hρ hM hb) (fun k u _ => (normQuantile_eq_of_identDistrib
      ((identDistrib_chain hζ hi hd k 0).comp (u := fun x => x - ∫ ω, chain ζ 0 ω ∂μ) (by fun_prop)) u).le) (by norm_num) ?_
  · have h0 : Measurable[info ζ i] fun ω => (chain ζ i ω, ζ i ω) := comap_measurable _
    exact (((measurable_fst.comp h0).sub_const _).mono (le_iSup₂ (f := fun s (_ : s ∈ Iic (i : ℤ)) => info ζ s) (i : ℤ) (mem_Iic.2 le_rfl))
      le_rfl).stronglyMeasurable
  · have h1 := lintegral_mixingLength_ne_top hρ hρ1 2
    rw [show ((2 : ℕ) : ℝ) + 1 = 4 - 1 by norm_num] at h1
    have h3 : ENNReal.ofReal (2 * M) ^ (4 : ℝ) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top h1 h3) ?_
    rw [← lintegral_mul_const' _ _ h3]
    exact lintegral_mono fun u => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (tailQuantile_le_of_ae_le (.of_forall fun ω => by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (abs_cchain_le hζ hi hd hM hb 0 ω)) u) (by norm_num))

end

/-! ### A concrete instance: the two-state chain on `{-1, 1}` that is refreshed with probability `1 / 2` -/

/-- Two fair coins. -/
noncomputable def coins : Measure (Bool × Bool) := ∑ d : Bool × Bool, (4 : ℝ≥0∞)⁻¹ • Measure.dirac d

instance : IsProbabilityMeasure coins := ⟨by
  have h : (4 : ℝ≥0∞) * 4⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  simp [coins, Fintype.sum_prod_type]
  rw [← h]; ring⟩

theorem integral_coins (f : Bool × Bool → ℝ) :
    ∫ d, f d ∂coins = (f (true, true) + f (true, false) + f (false, true) + f (false, false)) / 4 := by
  unfold coins
  rw [integral_finsetSum_measure fun d _ => (integrable_dirac (by simp)).smul_measure (by simp)]
  simp only [integral_smul_measure, integral_dirac, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul]
  norm_num
  ring

/-- The space of all sequences of pairs of coins. -/
noncomputable def flips : Measure (ℤ → Bool × Bool) := Measure.infinitePi fun _ => coins

instance : IsProbabilityMeasure flips := by unfold flips; infer_instance

/-- The first coin decides on a refresh, and the second gives the new sign. -/
noncomputable def toStep (d : Bool × Bool) : Bool × ℝ := (d.1, if d.2 = true then 1 else -1)

noncomputable def step (t : ℤ) (ω : ℤ → Bool × Bool) : Bool × ℝ := toStep (ω t)

theorem measurable_toStep : Measurable toStep := measurable_of_countable _

theorem measurable_step (t : ℤ) : Measurable (step t) := measurable_toStep.comp (measurable_pi_apply t)

theorem map_eval_flips (t : ℤ) : flips.map (fun ω => ω t) = coins :=
  Measure.infinitePi_map_eval (fun _ : ℤ => coins) t

theorem integral_flips (t : ℤ) (f : Bool × Bool → ℝ) : ∫ ω, f (ω t) ∂flips = ∫ d, f d ∂coins := by
  rw [← map_eval_flips t, integral_map (measurable_pi_apply t).aemeasurable (measurable_of_countable f).aestronglyMeasurable]

theorem identDistrib_step (t : ℤ) : IdentDistrib (step t) (step 0) flips flips :=
  (show IdentDistrib (fun ω : ℤ → Bool × Bool => ω t) (fun ω : ℤ → Bool × Bool => ω 0) flips flips from
    ⟨(measurable_pi_apply t).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [map_eval_flips, map_eval_flips]⟩).comp measurable_toStep

theorem iIndepFun_step : iIndepFun step flips :=
  iIndepFun_infinitePi (P := fun _ : ℤ => coins) (X := fun _ => toStep) fun _ => measurable_toStep

theorem abs_step_le (t : ℤ) (ω : ℤ → Bool × Bool) : |(step t ω).2| ≤ 1 := by
  simp only [step, toStep]; split_ifs <;> simp

theorem keep_step : flips.real {ω | (step 0 ω).1 = false} = 1 / 2 := by
  have hm : MeasurableSet {ω : ℤ → Bool × Bool | (step 0 ω).1 = false} :=
    (measurable_step 0) (measurable_fst (measurableSet_singleton false))
  rw [← integral_indicator_one hm]
  have h := integral_flips 0 fun d => if d.1 = false then 1 else 0
  rw [integral_coins] at h
  refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) (h.trans (by norm_num))
  simp [indicator_apply, step, toStep]

/-- **The central limit theorem for this chain has the variance `3`**, against `1` for independent signs. -/
theorem clt_two_state : TendstoInDistribution
    (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * ∑ t ∈ Finset.Ico 0 (n : ℤ), chain step t ω) atTop id (fun _ => flips)
      (gaussianReal 0 3) := by
  have e1 : ∫ ω, chain step 0 ω ∂flips = 0 := by
    have h := moment_chain measurable_step iIndepFun_step identDistrib_step keep_step zero_le_one abs_step_le
      (f := fun x => x) measurable_id (F := 1) fun x hx => hx
    have h2 := integral_flips 0 fun d => if (toStep d).1 = true then (toStep d).2 else 0
    rw [integral_coins] at h2
    rw [show (∫ ω, (if (step 0 ω).1 = true then (step 0 ω).2 else 0) ∂flips) = 0 from
      h2.trans (by norm_num [toStep])] at h
    linarith
  have e2 : ∫ ω, cchain flips step 0 ω ^ 2 ∂flips = 1 := by
    have h := moment_chain measurable_step iIndepFun_step identDistrib_step keep_step zero_le_one abs_step_le
      (f := fun x => x ^ 2) (by fun_prop) (F := 1) fun x hx => by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hx
    have h2 := integral_flips 0 fun d => if (toStep d).1 = true then (toStep d).2 ^ 2 else 0
    rw [integral_coins] at h2
    rw [show (∫ ω, (if (step 0 ω).1 = true then (step 0 ω).2 ^ 2 else 0) ∂flips) = 1 / 2 from
      h2.trans (by norm_num [toStep])] at h
    simp only [cchain, e1, sub_zero]
    linarith
  have h := clt_chain measurable_step iIndepFun_step identDistrib_step keep_step zero_le_one abs_step_le (by norm_num)
  rw [e2] at h
  simp only [cchain, e1, sub_zero] at h
  convert h using 2
  rw [show (1 : ℝ) * ((1 + 1 / 2) / (1 - 1 / 2)) = 3 by norm_num]
  ext; simp

end StrongMixingExamples.RenewalChain
