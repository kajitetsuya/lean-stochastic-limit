/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Ergodic.Invariant
import MartingaleLimit.Rosenthal
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# A maximal inequality for stationary sequences

Let `T` preserve the probability measure `μ`, and let `F₀` be a σ-field with `F₀ ≤ T⁻¹ F₀`, so that
`T^{-k} F₀` is a filtration. For a square-integrable and `F₀`-measurable `f`, the partial sums
`S k = ∑_{j < k} f ∘ T^j` satisfy
`‖max_{k ≤ 2 ^ r} |S k|‖₂ ≤ C ∑_{j ≤ r} 2 ^ ((r - j) / 2) ‖E[S (2 ^ j) | F₀]‖₂`
with a universal constant `C`. This is a dyadic form of the maximal inequality of Peligrad and Utev
(2005), "A new maximal inequality and invariance principle for stationary sequences", *Annals of
Probability* 33. The proof is a recursion: the pair sums `f + f ∘ T` are the sum of a martingale
difference `f ∘ T - E[f ∘ T | F₀]` for `T ^ 2` and of `f + E[f ∘ T | F₀]`, which is again
`F₀`-measurable.

## Main definitions

* `comapIterateFiltration`: the filtration `T^{-k} F₀`.
* `maxNormBirkhoffSum T f n`: the maximum of `|S k|` over `k ≤ n`, as an extended nonnegative number.

## Main results

* `condExp_comp_comap`: `E[g ∘ φ | φ⁻¹ m] = E[g | m] ∘ φ` for a measure-preserving map `φ`.
* `eLpNorm_maxNormBirkhoffSum_le_of_condExp_eq_zero`: the case of martingale differences.
* `eLpNorm_maxNormBirkhoffSum_two_pow_le`: the maximal inequality.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

variable {Ω : Type*} {F₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {T : Ω → Ω}

section Shift

private theorem setIntegral_preimage_comp {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν) {s : Set Ω'}
    (hs : MeasurableSet s) {g : Ω' → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ ω in φ ⁻¹' s, g (φ ω) ∂μ = ∫ ω in s, g ω ∂ν := by
  have h := hφ.restrict_preimage hs
  rw [← h.map_eq, integral_map h.aemeasurable (h.map_eq.symm ▸ hg.restrict)]

/-- **Conditional expectations commute with a measure-preserving map** `φ`:
`E[g ∘ φ | φ⁻¹ m] = E[g | m] ∘ φ`. -/
theorem condExp_comp_comap {Ω' : Type*} {m mΩ' : MeasurableSpace Ω'} {ν : Measure Ω'}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {φ : Ω → Ω'} (hφ : MeasurePreserving φ μ ν)
    (hm : m ≤ mΩ') {g : Ω' → ℝ} (hg : Integrable g ν) :
    μ[g ∘ φ | m.comap φ] =ᵐ[μ] ν[g | m] ∘ φ := by
  have hmc : m.comap φ ≤ mΩ := (MeasurableSpace.comap_mono hm).trans hφ.measurable.comap_le
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmc (hφ.integrable_comp_of_integrable hg)
    (fun _ _ _ => (hφ.integrable_comp_of_integrable integrable_condExp).integrableOn)
    (fun s hs _ => ?_) ?_).symm
  · obtain ⟨s', hs', rfl⟩ := hs
    have h1 := setIntegral_preimage_comp hφ (hm _ hs')
      (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable (g := ν[g | m])
    have h2 := setIntegral_preimage_comp hφ (hm _ hs') hg.aestronglyMeasurable
    simp only [Function.comp_apply]
    rw [h1, h2, setIntegral_condExp hm hg hs']
  · exact (stronglyMeasurable_condExp.comp_measurable (comap_measurable φ)).aestronglyMeasurable

theorem comap_iterate_mono (hF : F₀ ≤ F₀.comap T) : Monotone fun k => F₀.comap T^[k] := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [Function.iterate_succ', ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hF

theorem le_comap_iterate (hF : F₀ ≤ F₀.comap T) (k : ℕ) : F₀ ≤ F₀.comap T^[k] := by
  simpa using comap_iterate_mono hF (Nat.zero_le k)

/-- The filtration `T^{-k} F₀` of a σ-field with `F₀ ≤ T⁻¹ F₀`. -/
def comapIterateFiltration (hm : F₀ ≤ mΩ) (hT : Measurable T) (hF : F₀ ≤ F₀.comap T) :
    Filtration ℕ mΩ where
  seq k := F₀.comap T^[k]
  mono' := comap_iterate_mono hF
  le' k := (MeasurableSpace.comap_mono hm).trans (hT.iterate k).comap_le

theorem comapIterateFiltration_apply (hm : F₀ ≤ mΩ) (hT : Measurable T) (hF : F₀ ≤ F₀.comap T) (k : ℕ) :
    comapIterateFiltration hm hT hF k = F₀.comap T^[k] := rfl

variable [IsFiniteMeasure μ]

/-- `E[g ∘ T^k | F₀] = E[E[g | F₀] ∘ T^k | F₀]`. -/
theorem condExp_comp_iterate (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ) (hF : F₀ ≤ F₀.comap T)
    {g : Ω → ℝ} (hg : Integrable g μ) (k : ℕ) :
    μ[g ∘ T^[k] | F₀] =ᵐ[μ] μ[μ[g | F₀] ∘ T^[k] | F₀] :=
  have hle : F₀.comap T^[k] ≤ mΩ := (comapIterateFiltration hm hT.measurable hF).le k
  (condExp_condExp_of_le (f := g ∘ T^[k]) (le_comap_iterate hF k) hle).symm.trans
    (condExp_congr_ae (condExp_comp_comap (hT.iterate k) hm hg))

theorem eLpNorm_condExp_comp_iterate_le (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {g : Ω → ℝ} (hg : Integrable g μ) (k : ℕ) :
    eLpNorm (μ[g ∘ T^[k] | F₀]) 2 μ ≤ eLpNorm (μ[g | F₀]) 2 μ := by
  rw [eLpNorm_congr_ae (condExp_comp_iterate hT hm hF hg k)]
  exact (eLpNorm_condExp_le_eLpNorm _ one_le_two).trans_eq
    (eLpNorm_comp_measurePreserving (stronglyMeasurable_condExp.mono hm).aestronglyMeasurable
      (hT.iterate k))

theorem birkhoffSum_eq_sum (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) :
    birkhoffSum T f n = ∑ j ∈ Finset.range n, f ∘ T^[j] := by
  ext ω; simp [birkhoffSum]

omit [IsFiniteMeasure μ] in
theorem memLp_birkhoffSum (hT : MeasurePreserving T μ μ) {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ)
    (n : ℕ) : MemLp (birkhoffSum T f n) p μ := by
  rw [birkhoffSum_eq_sum]
  exact memLp_finsetSum' _ fun j _ => hf.comp_measurePreserving (hT.iterate j)

/-- Sums of martingale differences have conditional mean zero. -/
theorem condExp_birkhoffSum_eq_zero (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {d : Ω → ℝ} (hd : Integrable d μ) (hd0 : μ[d | F₀] =ᵐ[μ] 0) (n : ℕ) :
    μ[birkhoffSum T d n | F₀] =ᵐ[μ] 0 := by
  rw [birkhoffSum_eq_sum]
  refine (condExp_finsetSum (fun j _ => (hT.iterate j).integrable_comp_of_integrable hd) _).trans ?_
  have h : ∀ j, μ[d ∘ T^[j] | F₀] =ᵐ[μ] 0 := fun j => by
    refine (condExp_comp_iterate hT hm hF hd j).trans ?_
    refine (condExp_congr_ae ((hT.iterate j).quasiMeasurePreserving.ae_eq_comp hd0)).trans ?_
    exact (condExp_zero (μ := μ) (m := F₀) (E := ℝ)).eventuallyEq
  filter_upwards [ae_all_iff.2 h] with ω hω
  simp [Finset.sum_apply, hω]

end Shift

section Max

/-- The maximum over `k ≤ n` of the absolute values of the partial sums `∑_{j < k} f ∘ T^j`. -/
noncomputable def maxNormBirkhoffSum (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ k ∈ Finset.range (n + 1), ‖birkhoffSum T f k ω‖ₑ

theorem le_maxNormBirkhoffSum {T : Ω → Ω} {f : Ω → ℝ} {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    ‖birkhoffSum T f k ω‖ₑ ≤ maxNormBirkhoffSum T f n ω :=
  le_iSup₂_of_le (f := fun k (_ : k ∈ Finset.range (n + 1)) => ‖birkhoffSum T f k ω‖ₑ) k
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) le_rfl

theorem maxNormBirkhoffSum_le {T : Ω → Ω} {f : Ω → ℝ} {n : ℕ} {ω : Ω} {a : ℝ≥0∞}
    (h : ∀ k ≤ n, ‖birkhoffSum T f k ω‖ₑ ≤ a) : maxNormBirkhoffSum T f n ω ≤ a :=
  iSup₂_le fun k hk => h k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))

theorem maxNormBirkhoffSum_mono (T : Ω → Ω) (f : Ω → ℝ) (ω : Ω) : Monotone fun n => maxNormBirkhoffSum T f n ω :=
  fun _ _ h => maxNormBirkhoffSum_le fun _ hk => le_maxNormBirkhoffSum (hk.trans h) ω

theorem maxNormBirkhoffSum_add_le (T : Ω → Ω) (f g : Ω → ℝ) (n : ℕ) (ω : Ω) :
    maxNormBirkhoffSum T (f + g) n ω ≤ maxNormBirkhoffSum T f n ω + maxNormBirkhoffSum T g n ω :=
  maxNormBirkhoffSum_le fun k hk => by
    rw [birkhoffSum_add_apply]
    exact (eNorm_add_le _ _).trans (add_le_add (le_maxNormBirkhoffSum hk ω) (le_maxNormBirkhoffSum hk ω))

theorem aemeasurable_maxNormBirkhoffSum (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (n : ℕ) : AEMeasurable (maxNormBirkhoffSum T f n) μ := by
  refine AEMeasurable.biSup _ (Finset.range (n + 1)).countable_toSet fun k _ => ?_
  rw [birkhoffSum_eq_sum]
  exact (Finset.aestronglyMeasurable_sum _ fun j _ =>
    hf.comp_measurePreserving (hT.iterate j)).eNorm

theorem eLpNorm_two_eq {u : Ω → ℝ≥0∞} (hu : AEMeasurable u μ) :
    eLpNorm u 2 μ = (∫⁻ ω, u ω ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu.aestronglyMeasurable]
  simp

theorem eLpNorm_two_eq' {u : Ω → ℝ} (hu : AEStronglyMeasurable u μ) :
    ∫⁻ ω, ‖u ω‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm u 2 μ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu, ← ENNReal.rpow_mul]
  simp

/-- The maximum of `n` variables has an `L²` norm of at most `√n` times the largest `L²` norm. -/
theorem eLpNorm_iSup_range_le {g : ℕ → Ω → ℝ} {a : ℝ≥0∞}
    (hg : ∀ j, AEStronglyMeasurable (g j) μ) (ha : ∀ j, eLpNorm (g j) 2 μ ≤ a) (n : ℕ) :
    eLpNorm (fun ω => ⨆ j ∈ Finset.range n, ‖g j ω‖ₑ) 2 μ ≤ (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * a := by
  rw [eLpNorm_two_eq (u := fun ω => ⨆ j ∈ Finset.range n, ‖g j ω‖ₑ)
    (AEMeasurable.biSup _ (Finset.range n).countable_toSet fun j _ => (hg j).eNorm)]
  have h1 : ∫⁻ ω, (⨆ j ∈ Finset.range n, ‖g j ω‖ₑ) ^ (2 : ℝ) ∂μ ≤ n * a ^ (2 : ℝ) := calc
    _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range n, ‖g j ω‖ₑ ^ (2 : ℝ) ∂μ := by
        refine lintegral_mono fun ω => (ENNReal.le_rpow_inv_iff two_pos).1 (iSup₂_le fun j hj => ?_)
        rw [ENNReal.le_rpow_inv_iff two_pos]
        exact Finset.single_le_sum (f := fun j => ‖g j ω‖ₑ ^ (2 : ℝ)) (fun _ _ => zero_le) hj
    _ = ∑ j ∈ Finset.range n, eLpNorm (g j) 2 μ ^ (2 : ℝ) := by
        rw [lintegral_finsetSum' _ fun j _ => (hg j).eNorm.pow_const _]
        exact Finset.sum_congr rfl fun j _ => eLpNorm_two_eq' (hg j)
    _ ≤ ∑ _j ∈ Finset.range n, a ^ (2 : ℝ) :=
        Finset.sum_le_sum fun j _ => ENNReal.rpow_le_rpow (ha j) two_pos.le
    _ = n * a ^ (2 : ℝ) := by simp
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
  simp

/-- The constant of `eLpNorm_maxNormBirkhoffSum_le_of_condExp_eq_zero`. -/
noncomputable def maximalL2Const : ℝ≥0∞ := (rosenthalConst 2 * 2) ^ (1 / 2 : ℝ)

theorem maximalL2Const_ne_top : maximalL2Const ≠ ∞ :=
  ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top (rosenthalConst_ne_top 2) ENNReal.ofNat_ne_top)

variable [IsProbabilityMeasure μ]

/-- **Maximal inequality for stationary martingale differences.** -/
theorem eLpNorm_maxNormBirkhoffSum_le_of_condExp_eq_zero (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {d : Ω → ℝ} (hdm : StronglyMeasurable[F₀.comap T] d) (hd : MemLp d 2 μ)
    (hd0 : μ[d | F₀] =ᵐ[μ] 0) (n : ℕ) :
    eLpNorm (maxNormBirkhoffSum T d n) 2 μ ≤ maximalL2Const * ((n : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm d 2 μ) := by
  set ℱ := comapIterateFiltration hm hT.measurable hF
  have hX : ∀ j, MemLp (d ∘ T^[j]) 2 μ := fun j => hd.comp_measurePreserving (hT.iterate j)
  have hmd : ∀ j, μ[d ∘ T^[j] | ℱ j] =ᵐ[μ] 0 := fun j =>
    (condExp_comp_comap (hT.iterate j) hm (hd.integrable one_le_two)).trans
      ((hT.iterate j).quasiMeasurePreserving.ae_eq_comp hd0)
  have hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (d ∘ T^[j]) := fun j => by
    have h : ℱ (j + 1) = (F₀.comap T).comap T^[j] := by
      rw [MeasurableSpace.comap_comp, ← Function.iterate_succ']; rfl
    rw [h]
    exact hdm.comp_measurable (comap_measurable _)
  have hn : ∀ j, ∫⁻ ω, ‖(d ∘ T^[j]) ω‖ₑ ^ (2 : ℝ) ∂μ = eLpNorm d 2 μ ^ (2 : ℝ) := fun j => by
    rw [eLpNorm_two_eq' (hX j).aestronglyMeasurable, eLpNorm_comp_measurePreserving hd.aestronglyMeasurable (hT.iterate j)]
  have h1 := lintegral_iSup_range_rpow_le_rosenthal hXm hX hmd two_pos n
  have h2 : ∫⁻ ω, ENNReal.ofReal (compensator (fun j ω => (d ∘ T^[j]) ω ^ 2) ℱ μ n ω ^ ((2 : ℝ) / 2)) ∂μ
      = n * eLpNorm d 2 μ ^ (2 : ℝ) := by
    simp only [div_self (two_ne_zero' ℝ), Real.rpow_one, compensator]
    have h0 : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ (μ[fun ω => (d ∘ T^[j]) ω ^ 2 | ℱ j]) ω :=
      ae_all_iff.2 fun j => condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    rw [lintegral_congr_ae (h0.mono fun ω hω => ENNReal.ofReal_sum_of_nonneg fun j _ => hω j),
      lintegral_finsetSum _ fun j _ => (stronglyMeasurable_condExp.mono (ℱ.le j)).measurable.ennreal_ofReal]
    have h3 : ∀ j, ∫⁻ ω, ENNReal.ofReal ((μ[fun ω => (d ∘ T^[j]) ω ^ 2 | ℱ j]) ω) ∂μ =
        eLpNorm d 2 μ ^ (2 : ℝ) := fun j => by
      rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp
        (condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)), integral_condExp (ℱ.le j),
        ofReal_integral_eq_lintegral_ofReal (hX j).integrable_sq (ae_of_all _ fun _ => sq_nonneg _),
        ← hn j]
      refine lintegral_congr fun ω => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) two_pos.le]
      norm_num
    rw [Finset.sum_congr rfl fun j _ => h3 j]
    simp
  rw [h2] at h1
  simp only [hn, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← two_mul] at h1
  have h4 : ∀ ω, maxNormBirkhoffSum T d n ω = ⨆ k ∈ Finset.range (n + 1), ‖∑ j ∈ Finset.range k, (d ∘ T^[j]) ω‖ₑ :=
    fun ω => rfl
  rw [eLpNorm_two_eq (aemeasurable_maxNormBirkhoffSum hT hd.aestronglyMeasurable n)]
  simp_rw [h4]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg (n : ℝ≥0∞) _ (by positivity), ← ENNReal.rpow_mul]
  simp [maximalL2Const]

theorem birkhoffSum_add_fun (T : Ω → Ω) (f g : Ω → ℝ) (n : ℕ) :
    birkhoffSum T (f + g) n = birkhoffSum T f n + birkhoffSum T g n :=
  funext fun _ => birkhoffSum_add_apply _ _ _ _ _

theorem birkhoffSum_two_mul (T : Ω → Ω) (f : Ω → ℝ) (n : ℕ) :
    birkhoffSum T f (2 * n) = birkhoffSum T^[2] (f + f ∘ T) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    ext ω
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, birkhoffSum_succ_apply, birkhoffSum_succ_apply, ih,
      birkhoffSum_succ_apply, ← Function.iterate_mul]
    simp only [Pi.add_apply, Function.comp_apply, Function.iterate_succ_apply', add_assoc]

/-- Two steps of `T` are one step of `T ^ 2`: the conditional mean given `F₀` of the first `2 n`
summands is that of `n` summands of `f + E[f ∘ T | F₀]` under `T ^ 2`. -/
theorem condExp_birkhoffSum_two_mul (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hf : Integrable f μ) (n : ℕ) :
    μ[birkhoffSum T^[2] (f + μ[f ∘ T | F₀]) n | F₀] =ᵐ[μ] μ[birkhoffSum T f (2 * n) | F₀] := by
  have hfT := hT.integrable_comp_of_integrable hf
  have hd : Integrable (f ∘ T - μ[f ∘ T | F₀]) μ := hfT.sub integrable_condExp
  have hd0 : μ[f ∘ T - μ[f ∘ T | F₀] | F₀] =ᵐ[μ] 0 := by
    refine (condExp_sub hfT integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  have h1 : birkhoffSum T f (2 * n) =
      birkhoffSum T^[2] (f + μ[f ∘ T | F₀]) n + birkhoffSum T^[2] (f ∘ T - μ[f ∘ T | F₀]) n := by
    rw [birkhoffSum_two_mul, ← birkhoffSum_add_fun]
    congr 1
    abel
  rw [h1]
  refine EventuallyEq.symm ((condExp_add (integrable_birkhoffSum (hT.iterate 2)
    (hf.add integrable_condExp) n) (integrable_birkhoffSum (hT.iterate 2) hd n) _).trans ?_)
  filter_upwards [condExp_birkhoffSum_eq_zero (hT.iterate 2) hm (le_comap_iterate hF 2) hd hd0 n]
    with ω hω
  rw [Pi.add_apply, hω, Pi.zero_apply, add_zero]

/-- One step of the recursion. -/
theorem eLpNorm_maxNormBirkhoffSum_two_mul_le (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hfm : StronglyMeasurable[F₀] f) (hf : MemLp f 2 μ) (n : ℕ) :
    eLpNorm (maxNormBirkhoffSum T f (2 * n)) 2 μ ≤
      (2 * maximalL2Const + 1) * ((n : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 μ) +
        eLpNorm (maxNormBirkhoffSum T^[2] (f + μ[f ∘ T | F₀]) n) 2 μ := by
  have hfT : MemLp (f ∘ T) 2 μ := hf.comp_measurePreserving hT
  have hQ : MemLp (μ[f ∘ T | F₀]) 2 μ := hfT.condExp one_le_two
  set d := f ∘ T - μ[f ∘ T | F₀] with hd
  set h := f + μ[f ∘ T | F₀] with hh
  have hd2 : MemLp d 2 μ := hfT.sub hQ
  have hd0 : μ[d | F₀] =ᵐ[μ] 0 := by
    refine (condExp_sub (hfT.integrable one_le_two) integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable hm stronglyMeasurable_condExp integrable_condExp, sub_self]
  have hdm : StronglyMeasurable[F₀.comap T^[2]] d := by
    have h1 : StronglyMeasurable[F₀.comap T] (f ∘ T) := hfm.comp_measurable (comap_measurable T)
    have h2 : F₀.comap T ≤ F₀.comap T^[2] :=
      comap_iterate_mono hF one_le_two
    exact (h1.mono h2).sub (stronglyMeasurable_condExp.mono (le_comap_iterate hF 2))
  have hfTn : eLpNorm (f ∘ T) 2 μ = eLpNorm f 2 μ := eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hT
  have hdn : eLpNorm d 2 μ ≤ 2 * eLpNorm f 2 μ := by
    refine (eLpNorm_sub_le one_le_two).trans ?_
    rw [two_mul]
    exact add_le_add hfTn.le ((eLpNorm_condExp_le_eLpNorm _ one_le_two).trans hfTn.le)
  let g : Ω → ℝ≥0∞ := fun ω => ⨆ j ∈ Finset.range n, ‖(f ∘ T^[2]^[j]) ω‖ₑ
  have hpt : ∀ ω, maxNormBirkhoffSum T f (2 * n) ω ≤
      maxNormBirkhoffSum T^[2] d n ω + g ω + maxNormBirkhoffSum T^[2] h n ω := fun ω => by
    have hev : ∀ k ≤ n, ‖birkhoffSum T f (2 * k) ω‖ₑ ≤
        maxNormBirkhoffSum T^[2] d n ω + maxNormBirkhoffSum T^[2] h n ω := fun k hk => by
      have : birkhoffSum T f (2 * k) = birkhoffSum T^[2] d k + birkhoffSum T^[2] h k := by
        rw [birkhoffSum_two_mul, ← birkhoffSum_add_fun]
        congr 1
        rw [hd, hh]; abel
      rw [this]
      exact (eNorm_add_le _ _).trans (add_le_add (le_maxNormBirkhoffSum hk ω) (le_maxNormBirkhoffSum hk ω))
    refine maxNormBirkhoffSum_le fun k hk => ?_
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · refine (hev m (by omega)).trans ?_
      rw [add_right_comm]
      exact le_self_add
    · rw [birkhoffSum_succ_apply, add_right_comm]
      refine (eNorm_add_le _ _).trans (add_le_add (hev m (by omega)) ?_)
      refine le_iSup₂_of_le (f := fun j (_ : j ∈ Finset.range n) => ‖(f ∘ T^[2]^[j]) ω‖ₑ) m
        (Finset.mem_range.2 (by omega)) ?_
      rw [Function.comp_apply, ← Function.iterate_mul]
  have hgn : eLpNorm g 2 μ ≤ (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 μ :=
    eLpNorm_iSup_range_le (fun j => (hf.comp_measurePreserving ((hT.iterate 2).iterate j)).aestronglyMeasurable)
      (fun j => (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable ((hT.iterate 2).iterate j)).le) n
  calc eLpNorm (maxNormBirkhoffSum T f (2 * n)) 2 μ
      ≤ eLpNorm (maxNormBirkhoffSum T^[2] d n + g + maxNormBirkhoffSum T^[2] h n) 2 μ :=
        eLpNorm_mono_eNorm (aemeasurable_maxNormBirkhoffSum hT hf.aestronglyMeasurable
          _).aestronglyMeasurable hpt
    _ ≤ eLpNorm (maxNormBirkhoffSum T^[2] d n) 2 μ + eLpNorm g 2 μ + eLpNorm (maxNormBirkhoffSum T^[2] h n) 2 μ :=
        (eLpNorm_add_le one_le_two).trans
          (add_le_add (eLpNorm_add_le one_le_two) le_rfl)
    _ ≤ maximalL2Const * ((n : ℝ≥0∞) ^ (1 / 2 : ℝ) * (2 * eLpNorm f 2 μ)) +
          (n : ℝ≥0∞) ^ (1 / 2 : ℝ) * eLpNorm f 2 μ + eLpNorm (maxNormBirkhoffSum T^[2] h n) 2 μ := by
        gcongr
        refine (eLpNorm_maxNormBirkhoffSum_le_of_condExp_eq_zero (hT.iterate 2) hm (le_comap_iterate hF 2)
          hdm hd2 hd0 n).trans ?_
        gcongr
    _ = _ := by ring

/-- **Maximal inequality for stationary sequences**, in dyadic form. -/
theorem eLpNorm_maxNormBirkhoffSum_two_pow_le (hm : F₀ ≤ mΩ) (r : ℕ) :
    ∀ {T : Ω → Ω} (_ : MeasurePreserving T μ μ) (_ : F₀ ≤ F₀.comap T) {f : Ω → ℝ}
      (_ : StronglyMeasurable[F₀] f) (_ : MemLp f 2 μ),
      eLpNorm (maxNormBirkhoffSum T f (2 ^ r)) 2 μ ≤ (2 * maximalL2Const + 1) *
        ∑ j ∈ Finset.range (r + 1), (2 : ℝ≥0∞) ^ (((r : ℝ) - j) / 2) *
          eLpNorm (μ[birkhoffSum T f (2 ^ j) | F₀]) 2 μ := by
  induction r with
  | zero =>
    intro T hT hF f hfm hf
    have h1 : eLpNorm (maxNormBirkhoffSum T f (2 ^ 0)) 2 μ ≤ eLpNorm f 2 μ := by
      refine eLpNorm_mono_eNorm (aemeasurable_maxNormBirkhoffSum hT hf.aestronglyMeasurable
        _).aestronglyMeasurable fun ω => maxNormBirkhoffSum_le fun k hk => ?_
      rw [pow_zero] at hk
      interval_cases k <;> simp
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, birkhoffSum_one,
      condExp_of_stronglyMeasurable hm hfm (hf.integrable one_le_two)]
    simp only [CharP.cast_eq_zero, sub_zero, zero_div, ENNReal.rpow_zero, one_mul]
    refine h1.trans (le_mul_of_one_le_left zero_le le_add_self)
  | succ r ih =>
    intro T hT hF f hfm hf
    have hQ : MemLp (μ[f ∘ T | F₀]) 2 μ := (hf.comp_measurePreserving hT).condExp one_le_two
    have h1 := ih (hT.iterate 2) (le_comap_iterate hF 2) (hfm.add stronglyMeasurable_condExp)
      (hf.add hQ)
    rw [pow_succ']
    refine (eLpNorm_maxNormBirkhoffSum_two_mul_le hT hm hF hfm hf _).trans ?_
    refine (add_le_add le_rfl h1).trans ?_
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    rw [Finset.sum_range_succ' _ (r + 1), add_comm]
    refine add_le_add (Finset.sum_le_sum fun j _ => le_of_eq ?_) ?_
    · 
      rw [eLpNorm_congr_ae (condExp_birkhoffSum_two_mul hT hm hF (hf.integrable one_le_two) (2 ^ j)),
        ← pow_succ']
      push_cast
      congr 2
      ring
    · rw [pow_zero, birkhoffSum_one, condExp_of_stronglyMeasurable hm hfm (hf.integrable one_le_two)]
      gcongr
      rw [Nat.cast_pow, Nat.cast_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      refine ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_
      push_cast
      linarith

/-- The constant of `eLpNorm_maxNormBirkhoffSum_le`. -/
noncomputable def maxwellWoodroofeConst : ℝ≥0∞ := 2 * (2 * maximalL2Const + 1)

omit [IsProbabilityMeasure μ] in
theorem maxwellWoodroofeConst_ne_top : maxwellWoodroofeConst ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top maximalL2Const_ne_top, ENNReal.one_ne_top⟩)

variable (μ T F₀) in
/-- The dyadic Maxwell–Woodroofe seminorm `∑_j 2 ^ (-j / 2) ‖E[S (2 ^ j) | F₀]‖₂`, where
`S n = ∑_{i < n} f ∘ T^i`. -/
noncomputable def maxwellWoodroofeNorm (f : Ω → ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * eLpNorm (μ[birkhoffSum T f (2 ^ j) | F₀]) 2 μ

/-- **Maximal inequality for stationary sequences**: the maximum of the first `n` partial sums has an
`L²` norm of order `√n` if the Maxwell–Woodroofe seminorm is finite. -/
theorem eLpNorm_maxNormBirkhoffSum_le (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ) (hF : F₀ ≤ F₀.comap T)
    {f : Ω → ℝ} (hfm : StronglyMeasurable[F₀] f) (hf : MemLp f 2 μ) (n : ℕ) :
    eLpNorm (maxNormBirkhoffSum T f n) 2 μ ≤
      maxwellWoodroofeConst * ((n : ℝ≥0∞) ^ (1 / 2 : ℝ) * maxwellWoodroofeNorm F₀ μ T f) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : maxNormBirkhoffSum T f 0 = 0 := funext fun ω => le_antisymm (maxNormBirkhoffSum_le fun k hk => by
      simp [Nat.le_zero.1 hk]) zero_le
    simp [this]
  set r := Nat.clog 2 n with hr
  have h1 : n ≤ 2 ^ r := Nat.le_pow_clog one_lt_two n
  have h2 : 2 ^ r ≤ 2 ^ 2 * n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · have h3 := Nat.pow_pred_clog_lt_self 2 h
      have h4 : r ≠ 0 := (Nat.clog_pos one_lt_two h).ne'
      have h5 : 2 ^ r = 2 * 2 ^ (Nat.clog 2 n).pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, ← hr, Nat.sub_add_cancel (by omega)]
      omega
    · obtain rfl : n = 1 := by omega
      simp [hr]
  have h3 : (2 : ℝ≥0∞) ^ ((r : ℝ) / 2) ≤ 2 * (n : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
    have h4 : ((2 : ℝ≥0∞) ^ r) ^ (1 / 2 : ℝ) ≤ (2 ^ 2 * n) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (by exact_mod_cast h2) (by positivity)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast 2 2,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h4
    norm_num at h4
    simpa [div_eq_mul_inv] using h4
  calc eLpNorm (maxNormBirkhoffSum T f n) 2 μ ≤ eLpNorm (maxNormBirkhoffSum T f (2 ^ r)) 2 μ :=
        eLpNorm_mono_eNorm (aemeasurable_maxNormBirkhoffSum hT hf.aestronglyMeasurable
          _).aestronglyMeasurable fun ω => maxNormBirkhoffSum_mono T f ω h1
    _ ≤ (2 * maximalL2Const + 1) * ∑ j ∈ Finset.range (r + 1), (2 : ℝ≥0∞) ^ (((r : ℝ) - j) / 2) *
          eLpNorm (μ[birkhoffSum T f (2 ^ j) | F₀]) 2 μ :=
        eLpNorm_maxNormBirkhoffSum_two_pow_le hm r hT hF hfm hf
    _ = (2 * maximalL2Const + 1) * ((2 : ℝ≥0∞) ^ ((r : ℝ) / 2) * ∑ j ∈ Finset.range (r + 1),
          (2 : ℝ≥0∞) ^ (-(j : ℝ) / 2) * eLpNorm (μ[birkhoffSum T f (2 ^ j) | F₀]) 2 μ) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc, ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top]
        congr 2
        ring
    _ ≤ (2 * maximalL2Const + 1) * ((2 * (n : ℝ≥0∞) ^ (1 / 2 : ℝ)) * maxwellWoodroofeNorm F₀ μ T f) := by
        gcongr
        exact sum_le_tsum _
    _ = _ := by rw [maxwellWoodroofeConst]; ring

end Max

end MartingaleLimit
