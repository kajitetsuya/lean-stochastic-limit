/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import FunctionalLimit.Approximation
import LongRunVariance.Consistency

/-!
# Regrouping short-range dependent arrays

The array `X n t` satisfies the condition `LongRunVariance.ShortRange`, with a decomposition into
martingale differences `D n t j` that is kept explicit here (`IsShortRangeDecomp`), because stable convergence
refers to the filtration. The lags `|j| ≤ N` are regrouped into one martingale difference array. All
limits are taken along `atTop ×ˢ l`, so `N` and `n` tend to infinity together and in any way. This
replaces the choice of a truncation level that depends on the row.

## Main definitions

* `IsShortRangeDecomp l μ ℱ I b S c X D`: short-range dependence with explicit data.
* `UniformlyNegligible l I c`: the sizes `c n t` tend to zero uniformly in `t ∈ I n`.
* `lagRange N`: the lags `|j| ≤ N`.

## Main results

* `IsShortRangeDecomp.tendsto_measure_sum_antidiagonalSum`: the partial sums of the regrouped array are uniformly
  close to those of `X`.
* `IsShortRangeDecomp.eventually_sum_setIntegral_antidiagonalSum_le`: the Lindeberg condition.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology LongRunVariance
open scoped InnerProductSpace ENNReal

namespace FunctionalLimit

/-- The lags `|j| ≤ N`. -/
def lagRange (N : ℕ) : Finset ℤ := Finset.Icc (-N : ℤ) N

theorem lagRange_mono : Monotone lagRange := fun a b h =>
  Finset.Icc_subset_Icc (by omega) (by omega)

theorem abs_le_of_mem_lagRange {N : ℕ} {j : ℤ} (h : j ∈ lagRange N) : |j| ≤ N :=
  abs_le.2 (Finset.mem_Icc.1 h)

/-- The part of a series outside the lags `|j| ≤ N`. -/
noncomputable def lagTail (a : ℤ → ℝ) (N : ℕ) : ℝ := ∑' j, a j - ∑ j ∈ lagRange N, a j

theorem tendsto_lagTail {a : ℤ → ℝ} (ha : Summable a) : Tendsto (lagTail a) atTop (𝓝 0) := by
  have := (tendsto_const_nhds (x := ∑' j, a j)).sub (ha.hasSum.comp tendsto_Icc_atTop)
  rwa [sub_self] at this

theorem lagTail_nonneg {a : ℤ → ℝ} (ha : Summable a) (h0 : ∀ j, 0 ≤ a j) (N : ℕ) : 0 ≤ lagTail a N :=
  sub_nonneg.2 (ha.sum_le_tsum _ fun j _ => h0 j)

theorem sum_lagRange_sdiff_le {a : ℤ → ℝ} (ha : Summable a) (h0 : ∀ j, 0 ≤ a j) {N₀ N : ℕ}
    (h : N₀ ≤ N) : ∑ j ∈ lagRange N \ lagRange N₀, a j ≤ lagTail a N₀ := by
  have h1 := Finset.sum_sdiff (f := a) (lagRange_mono h)
  have h2 := ha.sum_le_tsum (lagRange N) fun j _ => h0 j
  unfold lagTail; linarith

section Elementary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Chebyshev's inequality for a function with a small second moment. -/
theorem measure_ge_le_of_integral_sq_le {g : Ω → ℝ} (hg : MemLp g 2 μ) {a r : ℝ} (ha : 0 < a)
    (h : ∫ ω, g ω ^ 2 ∂μ ≤ r) : μ {ω | a ≤ g ω} ≤ ENNReal.ofReal (r / a ^ 2) := by
  have h1 := meas_ge_le_ofReal_integral_div (μ := μ) hg.integrable_sq (pow_pos ha 2)
  refine (measure_mono fun ω hω => ?_).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
  · change a ^ 2 ≤ ‖g ω ^ 2‖
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ ha.le hω 2
  · refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) h) (sq_nonneg _)
    simp

/-- The part of a sum of two vectors above a level. -/
theorem indicator_norm_add_sq_le {E : Type*} [NormedAddCommGroup E] (x y : E) {ε : ℝ} :
    (if ε < ‖x + y‖ then ‖x + y‖ ^ 2 else 0) ≤
      4 * ‖x‖ ^ 2 + 4 * (if ε / 2 < ‖y‖ then ‖y‖ ^ 2 else 0) := by
  have h := norm_add_le x y
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hs := norm_nonneg (x + y)
  split_ifs with h1 h2 h2
  · nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  · have : ‖x + y‖ ≤ 2 * ‖x‖ := by linarith
    nlinarith
  · positivity
  · positivity

/-- The part of a finite sum above a level, in terms of the summands. -/
theorem indicator_norm_sum_sq_le {E β : Type*} [NormedAddCommGroup E] (J : Finset β) (x : β → E) (ε : ℝ) : (if ε < ‖∑ j ∈ J, x j‖ then ‖∑ j ∈ J, x j‖ ^ 2 else 0) ≤
      (J.card : ℝ) ^ 2 * ∑ j ∈ J, if ε / J.card < ‖x j‖ then ‖x j‖ ^ 2 else 0 := by
  have h0 : ∀ j ∈ J, 0 ≤ (if ε / J.card < ‖x j‖ then ‖x j‖ ^ 2 else 0) := fun j _ => by
    split_ifs <;> positivity
  split_ifs with h
  · rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    obtain ⟨j, hj, hmax⟩ := J.exists_max_image (fun j => ‖x j‖) hJ
    have hn : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
    have h1 : ‖∑ j ∈ J, x j‖ ≤ J.card * ‖x j‖ :=
      (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hmax).trans (by simp))
    have h2 : ε / J.card < ‖x j‖ := by rw [div_lt_iff₀ hn]; linarith
    have h3 := Finset.single_le_sum h0 hj
    rw [ite_eq_left h2] at h3
    calc _ ≤ (J.card * ‖x j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (J.card : ℝ) ^ 2 * ‖x j‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg h0)

theorem setIntegral_eq_integral_ite {E : Type*} [NormedAddCommGroup E] {f : Ω → E} (hf : MemLp f 2 μ)
    (a : ℝ) : Integrable (fun ω => if a < ‖f ω‖ then ‖f ω‖ ^ 2 else 0) μ ∧
      ∫ ω in {ω | a < ‖f ω‖}, ‖f ω‖ ^ 2 ∂μ = ∫ ω, (if a < ‖f ω‖ then ‖f ω‖ ^ 2 else 0) ∂μ := by
  have hm : NullMeasurableSet {ω | a < ‖f ω‖} μ :=
    nullMeasurableSet_lt aemeasurable_const hf.norm.aestronglyMeasurable.aemeasurable
  have e : (fun ω => if a < ‖f ω‖ then ‖f ω‖ ^ 2 else 0) =
      {ω | a < ‖f ω‖}.indicator fun ω => ‖f ω‖ ^ 2 := by
    ext ω; simp [Set.indicator_apply]
  rw [e, ← integral_indicator₀ hm]
  exact ⟨hf.norm.integrable_sq.indicator₀ hm, rfl⟩

end Elementary

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {ℱ : ∀ n, Filtration ℤ (mΩ n)}
  {I : ι → Finset ℤ} {b : ℤ → ℝ} {S : ℝ} {c : ι → ℤ → ℝ}
  {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  {X : ∀ n, ℤ → Ω n → E} {D : ∀ n, ℤ → ℤ → Ω n → E}

/-- **Short-range dependence with explicit data**: the filtrations `ℱ n`, the weights `b`, the bound
`S`, and the martingale differences `D n t j` of `LongRunVariance.ShortRange`. -/
structure IsShortRangeDecomp (l : Filter ι) (μ : ∀ n, Measure (Ω n)) (ℱ : ∀ n, Filtration ℤ (mΩ n))
    (I : ι → Finset ℤ) (b : ℤ → ℝ) (S : ℝ) (c : ι → ℤ → ℝ) (X : ∀ n, ℤ → Ω n → E)
    (D : ∀ n, ℤ → ℤ → Ω n → E) : Prop where
  one_le : ∀ j, 1 ≤ b j
  summable : Summable fun j => (b j)⁻¹
  c_nonneg : ∀ n t, 0 ≤ c n t
  sum_le : ∀ n, ∑ t ∈ I n, c n t ^ 2 ≤ S
  decomp : ∀ n, IsMartingaleDecomp (μ n) (ℱ n) (I n) b (c n) (X n) (D n)
  lindeberg : ∀ j, ∀ η > 0, ∃ K, ∀ᶠ n in l,
    ∑ t ∈ I n, ∫ ω in {ω | K * c n t < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n ≤ η

theorem shortRangeWith_iff :
    ShortRangeWith l μ ℱ I c X ↔ ∃ b S D, IsShortRangeDecomp l μ ℱ I b S c X D :=
  ⟨fun ⟨b, S, D, h1, h2, h3, h4, h5, h6⟩ => ⟨b, S, D, h1, h2, h3, h4, h5, h6⟩,
    fun ⟨b, S, D, h⟩ => ⟨b, S, D, h.1, h.2, h.3, h.4, h.5, h.6⟩⟩

theorem shortRange_iff : ShortRange l μ I c X ↔ ∃ ℱ b S D, IsShortRangeDecomp l μ ℱ I b S c X D :=
  exists_congr fun _ => shortRangeWith_iff

/-- The sizes `c n t` tend to zero uniformly in `t ∈ I n`. -/
def UniformlyNegligible (l : Filter ι) (I : ι → Finset ℤ) (c : ι → ℤ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n in l, ∀ t ∈ I n, c n t ≤ ε

namespace IsShortRangeDecomp

theorem b_pos (hX : IsShortRangeDecomp l μ ℱ I b S c X D) (j : ℤ) : 0 < b j := one_pos.trans_le (hX.one_le j)

theorem inv_nonneg (hX : IsShortRangeDecomp l μ ℱ I b S c X D) (j : ℤ) : 0 ≤ (b j)⁻¹ :=
  (inv_pos.2 (hX.b_pos j)).le

theorem tsum_nonneg (hX : IsShortRangeDecomp l μ ℱ I b S c X D) : 0 ≤ ∑' j, (b j)⁻¹ :=
  _root_.tsum_nonneg hX.inv_nonneg

theorem S_nonneg (hX : IsShortRangeDecomp l μ ℱ I b S c X D) (n : ι) : 0 ≤ S :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hX.sum_le n)

theorem shortRange (hX : IsShortRangeDecomp l μ ℱ I b S c X D) : ShortRange l μ I c X :=
  shortRange_iff.2 ⟨ℱ, b, S, D, hX⟩

/-- The condition passes to subsets of the index sets. -/
theorem subset (hX : IsShortRangeDecomp l μ ℱ I b S c X D) {I' : ι → Finset ℤ} (h : ∀ n, I' n ⊆ I n) :
    IsShortRangeDecomp l μ ℱ I' b S c X D where
  one_le := hX.one_le
  summable := hX.summable
  c_nonneg := hX.c_nonneg
  sum_le n := (Finset.sum_le_sum_of_subset_of_nonneg (h n) fun _ _ _ => sq_nonneg _).trans (hX.sum_le n)
  decomp n := (hX.decomp n).subset (h n)
  lindeberg j η hη := by
    obtain ⟨K, hK⟩ := hX.lindeberg j η hη
    refine ⟨K, hK.mono fun n hn => le_trans ?_ hn⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (h n) fun _ _ _ => integral_nonneg fun _ => sq_nonneg _

/-- Under negligible sizes, the squares above any fixed level are negligible in the aggregate. -/
theorem eventually_sum_setIntegral_le (hX : IsShortRangeDecomp l μ ℱ I b S c X D) (hc : UniformlyNegligible l I c)
    (J : Finset ℤ) {m η : ℝ} (hm : 0 < m) (hη : 0 < η) : ∀ᶠ n in l, ∀ j ∈ J,
      ∑ t ∈ I n, ∫ ω in {ω | m < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n ≤ η := by
  refine (Finset.eventually_all J).2 fun j _ => ?_
  obtain ⟨K, hK⟩ := hX.lindeberg j η hη
  filter_upwards [hK, hc (m / (|K| + 1)) (by positivity)] with n h1 h2
  refine (Finset.sum_le_sum fun t ht => ?_).trans h1
  refine setIntegral_mono_set (((hX.decomp n).isMartingaleDifference j).memLp t ht).norm.integrable_sq.integrableOn
    (.of_forall fun _ => sq_nonneg _) (.of_forall fun ω hω => ?_)
  have h3 := h2 t ht
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := mul_le_mul_of_nonneg_right (le_abs_self K) (hX.c_nonneg n t)
  have h5 : K * c n t ≤ m := by linarith [hX.c_nonneg n t]
  exact h5.trans_lt hω

/-- The largest `‖D n t j‖` with `t ∈ I n` and `j ∈ J` tends to zero in probability. -/
theorem tendsto_measure_exists_lt (hX : IsShortRangeDecomp l μ ℱ I b S c X D) (hc : UniformlyNegligible l I c)
    (J : Finset ℤ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun n => μ n {ω | ∃ j ∈ J, ∃ t ∈ I n, m < ‖D n t j ω‖}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ
    exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  have hη : 0 < r * m ^ 2 / (J.card + 1) := by positivity
  filter_upwards [hX.eventually_sum_setIntegral_le hc J hm hη] with n hn
  have h1 : ∀ j ∈ J, ∀ t ∈ I n, μ n {ω | m < ‖D n t j ω‖} ≤
      ENNReal.ofReal ((∫ ω in {ω | m < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n) / m ^ 2) := by
    intro j _ t ht
    have hD := ((hX.decomp n).isMartingaleDifference j).memLp t ht
    obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite hD m
    rw [e1]
    have h2 := meas_ge_le_ofReal_integral_div i1 (pow_pos hm 2)
    refine (measure_mono fun ω hω => ?_).trans (h2.trans (le_of_eq ?_))
    · have hω' : m < ‖D n t j ω‖ := hω
      simp only [Set.mem_ofPred_eq, hω', ite_true]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hm.le hω'.le 2
    · congr 2
      refine integral_congr_ae (.of_forall fun ω => ?_)
      exact Real.norm_of_nonneg (by split_ifs <;> positivity)
  calc _ ≤ μ n (⋃ j ∈ J, ⋃ t ∈ I n, {ω | m < ‖D n t j ω‖}) := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨j, hj, t, ht, h⟩ := hω
        simp only [Set.mem_iUnion]; exact ⟨j, hj, t, ht, h⟩
    _ ≤ ∑ j ∈ J, ∑ t ∈ I n, μ n {ω | m < ‖D n t j ω‖} :=
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _)
    _ ≤ ∑ j ∈ J, ∑ t ∈ I n, ENNReal.ofReal
          ((∫ ω in {ω | m < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n) / m ^ 2) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun t ht => h1 j hj t ht
    _ = ∑ j ∈ J, ENNReal.ofReal
          ((∑ t ∈ I n, ∫ ω in {ω | m < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n) / m ^ 2) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun t _ =>
          div_nonneg (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)]
    _ ≤ ∑ j ∈ J, ENNReal.ofReal (r / (J.card + 1)) := by
        refine Finset.sum_le_sum fun j hj => ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (pow_pos hm 2)]
        exact (hn j hj).trans (le_of_eq (by ring))
    _ = ENNReal.ofReal (J.card * (r / (J.card + 1))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans hr
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Uniform closeness of the partial sums.** The partial sums of the regrouped array with lags
`|j| ≤ N` are close to those of `X`, uniformly over all partial sums, as `N` and `n` tend to
infinity. -/
theorem tendsto_measure_sum_antidiagonalSum (hX : IsShortRangeDecomp l μ ℱ I b S c X D) (hc : UniformlyNegligible l I c)
    (hI : ∀ n, ∀ t ∈ I n, 0 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun p : ℕ × ι => μ p.2 {ω | ∃ k : ℤ, 0 ≤ k ∧ ε ≤
      ‖∑ s ∈ Finset.Ico 0 k, antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s -
        prefixSum (I p.2) (fun t => X p.2 t ω) k‖}) (atTop ×ˢ l) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨δ', hδ', hδδ⟩ : ∃ δ' : ℝ≥0∞, 0 < δ' ∧ δ' + δ' + δ' ≤ δ :=
    ⟨δ / 3, ENNReal.div_pos hδ.ne' (by simp), (ENNReal.add_thirds δ).le⟩
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ δ' := by
    obtain ⟨r, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hδ'
    exact ⟨r, ENNReal.ofReal_pos.1 h2.1, h2.2.le⟩
  have hη : 0 < r * (ε / 9) ^ 2 / 2 := by positivity
  have h1 : Tendsto (fun N => 8 * lagTail (fun j => (b j)⁻¹) N * S) atTop (𝓝 0) := by
    simpa using ((tendsto_lagTail hX.summable).const_mul 8).mul_const S
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds hη))
  set A : ℝ := ∑ j ∈ lagRange N₀, 2 * |(j : ℝ)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hm : 0 < ε / 4 / (A + 1) := by positivity
  filter_upwards [(eventually_ge_atTop N₀).prod_mk ((hX.tendsto_measure_exists_lt hc (lagRange N₀)
    hm).eventually (gt_mem_nhds hδ'))] with ⟨N, n⟩ ⟨hN, hn⟩
  have hS := hX.sum_le n
  have hS0 := hX.S_nonneg n
  obtain ⟨g, hg, hg0, hgd, hgs⟩ := exists_prefixSum_sub_le (hX.decomp n) hX.b_pos hX.summable
    (lagRange N) hη
  obtain ⟨g', hg', hg'0, hg'd, hg's⟩ := exists_sum_prefixSum_le (hX.decomp n) hX.b_pos
  have hτ := lagTail_nonneg hX.summable hX.inv_nonneg
  have b1 : ∫ ω, g ω ^ 2 ∂μ n ≤ r * (ε / 9) ^ 2 := by
    have h2 := hN₀ N hN
    have h3 : 8 * lagTail (fun j => (b j)⁻¹) N * ∑ t ∈ I n, c n t ^ 2 ≤
        8 * lagTail (fun j => (b j)⁻¹) N * S := by
      have := hτ N
      gcongr
    change _ ≤ 8 * lagTail (fun j => (b j)⁻¹) N * _ + _ at hgs
    linarith
  have b2 : ∫ ω, (∑ j ∈ lagRange N \ lagRange N₀, g' j ω) ^ 2 ∂μ n ≤ r * (ε / 9) ^ 2 := by
    refine (hg's _).trans ?_
    have h2 := hN₀ N₀ le_rfl
    have h3 := sum_lagRange_sdiff_le hX.summable hX.inv_nonneg hN
    calc _ ≤ 4 * lagTail (fun j => (b j)⁻¹) N₀ * S := by
          have h4 : 0 ≤ ∑ t ∈ I n, c n t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have := hτ N₀
          gcongr
      _ ≤ _ := by
          have : 0 ≤ lagTail (fun j => (b j)⁻¹) N₀ * S := mul_nonneg (hτ _) hS0
          nlinarith
  have hε9 : 0 < ε / 9 := by positivity
  have p1 := (measure_ge_le_of_integral_sq_le hg hε9 b1).trans
    ((ENNReal.ofReal_le_ofReal (by rw [mul_div_cancel_right₀ _ (by positivity)])).trans hr)
  have p2 := (measure_ge_le_of_integral_sq_le (memLp_finsetSum _ fun j _ => hg' j) hε9 b2).trans
    ((ENNReal.ofReal_le_ofReal (by rw [mul_div_cancel_right₀ _ (by positivity)])).trans hr)
  refine le_trans (measure_mono fun ω hω => ?_) ((measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add p1 p2)) hn.le).trans hδδ))
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_exists, not_and, not_lt] at hcon
  obtain ⟨⟨c1, c2⟩, c3⟩ := hcon
  obtain ⟨k, hk, hωk⟩ := hω
  have d1 := norm_sum_antidiagonalSum_sub_prefixSum_le (hI n) (lagRange_mono hN) hm.le
    (fun j hj t ht => c3 j hj t ht) (fun j k => hg'd j ω k) hk
  have d2 := hgd ω k
  rw [prefixSum_sub] at d2
  have d3 := norm_sub_le_norm_sub_add_norm_sub
    (∑ s ∈ Finset.Ico 0 k, antidiagonalSum (I n) (lagRange N) (fun t j => D n t j ω) s)
    (prefixSum (I n) (fun t => ∑ j ∈ lagRange N, D n t j ω) k) (prefixSum (I n) (fun t => X n t ω) k)
  rw [norm_sub_rev (prefixSum (I n) (fun t => ∑ j ∈ lagRange N, D n t j ω) k)] at d3
  have d4 : A * (ε / 4 / (A + 1)) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  change ε ≤ _ at hωk
  linarith

/-- **The Lindeberg condition for the regrouped array**, uniformly over finite sets of times. -/
theorem eventually_sum_setIntegral_antidiagonalSum_le (hX : IsShortRangeDecomp l μ ℱ I b S c X D)
    (hc : UniformlyNegligible l I c) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ p : ℕ × ι in atTop ×ˢ l, ∀ T : Finset ℤ, ∑ s ∈ T,
      ∫ ω in {ω | ε < ‖antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s‖},
        ‖antidiagonalSum (I p.2) (lagRange p.1) (fun t j => D p.2 t j ω) s‖ ^ 2 ∂μ p.2 ≤ η := by
  classical
  have h1 : Tendsto (fun N => 4 * (lagTail (fun j => (b j)⁻¹) N * S)) atTop (𝓝 0) := by
    simpa using ((tendsto_lagTail hX.summable).mul_const S).const_mul 4
  obtain ⟨N₀, hN₀⟩ := (h1.eventually (gt_mem_nhds (half_pos hη))).exists
  set J := lagRange N₀
  have hJ : (0 : ℝ) < J.card := by
    refine Nat.cast_pos.2 (Finset.card_pos.2 ⟨0, ?_⟩)
    simp [J, lagRange]
  have hm : 0 < ε / 2 / J.card := by positivity
  have hη' : 0 < η / (8 * (J.card : ℝ) ^ 3) := by positivity
  filter_upwards [(eventually_ge_atTop N₀).prod_mk (hX.eventually_sum_setIntegral_le hc J hm hη')]
    with ⟨N, n⟩ ⟨hN, hn⟩ T
  have hS := hX.sum_le n
  have hd := hX.decomp n
  let R : ℤ → Ω n → E := fun s ω => antidiagonalSum (I n) (lagRange N \ J) (fun t j => D n t j ω) s
  let f : ℤ → ℤ → Ω n → E := fun s j ω => if s - j ∈ I n then D n (s - j) j ω else 0
  have hf : ∀ s j, MemLp (f s j) 2 (μ n) := fun s j => by
    by_cases h : s - j ∈ I n
    · simpa only [f, h, ite_true] using (hd.isMartingaleDifference j).memLp _ h
    · simp only [f, h, ite_false]; exact MemLp.zero'
  let q : ℤ → ℤ → ℝ := fun s j => ∫ ω, (if ε / 2 / J.card < ‖f s j ω‖ then ‖f s j ω‖ ^ 2 else 0) ∂μ n
  have iR : ∀ s, Integrable (fun ω => ‖R s ω‖ ^ 2) (μ n) := fun s =>
    (memLp_antidiagonalSum hd _ s).norm.integrable_sq
  have iq : ∀ s, ∀ j ∈ J, Integrable (fun ω => if ε / 2 / J.card < ‖f s j ω‖ then ‖f s j ω‖ ^ 2
      else 0) (μ n) := fun s j _ => (setIntegral_eq_integral_ite (hf s j) _).1
  have k1 : ∀ s, ∫ ω in {ω | ε < ‖antidiagonalSum (I n) (lagRange N) (fun t j => D n t j ω) s‖},
        ‖antidiagonalSum (I n) (lagRange N) (fun t j => D n t j ω) s‖ ^ 2 ∂μ n ≤
      4 * ∫ ω, ‖R s ω‖ ^ 2 ∂μ n + 4 * ((J.card : ℝ) ^ 2 * ∑ j ∈ J, q s j) := by
    intro s
    obtain ⟨i1, e1⟩ := setIntegral_eq_integral_ite (memLp_antidiagonalSum hd (lagRange N) s) ε
    rw [e1, ← integral_const_mul, ← integral_finsetSum _ (iq s), ← integral_const_mul,
      ← integral_const_mul, ← integral_add ((iR s).const_mul 4)
        (((integrable_finsetSum _ (iq s)).const_mul _).const_mul 4)]
    refine integral_mono i1 (((iR s).const_mul 4).add
        (((integrable_finsetSum _ (iq s)).const_mul _).const_mul 4)) fun ω => ?_
    beta_reduce
    rw [← antidiagonalSum_sdiff_add (lagRange_mono hN)]
    refine (indicator_norm_add_sq_le _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left ?_ zero_le_four))
    exact indicator_norm_sum_sq_le J (fun j => f s j ω) (ε / 2)
  have k2 : ∑ s ∈ T, ∫ ω, ‖R s ω‖ ^ 2 ∂μ n ≤ lagTail (fun j => (b j)⁻¹) N₀ * S := by
    refine (sum_integral_norm_antidiagonalSum_sq_le hd hX.b_pos _ T).trans ?_
    have h4 : 0 ≤ ∑ t ∈ I n, c n t ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have := lagTail_nonneg hX.summable hX.inv_nonneg N₀
    exact mul_le_mul (sum_lagRange_sdiff_le hX.summable hX.inv_nonneg hN) hS h4 this
  have k3 : ∀ j ∈ J, ∑ s ∈ T, q s j ≤ η / (8 * (J.card : ℝ) ^ 3) := by
    intro j hj
    refine le_trans ?_ (hn j hj)
    have e : ∀ s, q s j = if s - j ∈ I n then
        ∫ ω in {ω | ε / 2 / J.card < ‖D n (s - j) j ω‖}, ‖D n (s - j) j ω‖ ^ 2 ∂μ n else 0 := by
      intro s
      by_cases h : s - j ∈ I n
      · rw [ite_eq_left h, (setIntegral_eq_integral_ite ((hd.isMartingaleDifference j).memLp _ h) _).2]
        simp only [q, f, h, ite_true]
      · simp [q, f, h]
    simp_rw [e]
    rw [← Finset.sum_filter, ← Finset.sum_image (f := fun t =>
      ∫ ω in {ω | ε / 2 / J.card < ‖D n t j ω‖}, ‖D n t j ω‖ ^ 2 ∂μ n) (g := fun s => s - j)
      (fun _ _ _ _ h => by simpa using h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => integral_nonneg fun _ => sq_nonneg _
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    exact (Finset.mem_filter.1 hs).2
  calc _ ≤ ∑ s ∈ T, (4 * ∫ ω, ‖R s ω‖ ^ 2 ∂μ n + 4 * ((J.card : ℝ) ^ 2 * ∑ j ∈ J, q s j)) :=
        Finset.sum_le_sum fun s _ => k1 s
    _ = 4 * ∑ s ∈ T, ∫ ω, ‖R s ω‖ ^ 2 ∂μ n + 4 * ((J.card : ℝ) ^ 2 * ∑ j ∈ J, ∑ s ∈ T, q s j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_comm (s := T)]
    _ ≤ 4 * (lagTail (fun j => (b j)⁻¹) N₀ * S) +
          4 * ((J.card : ℝ) ^ 2 * (J.card * (η / (8 * (J.card : ℝ) ^ 3)))) := by
        gcongr
        exact (Finset.sum_le_sum k3).trans (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ η / 2 + η / 2 := by
        refine add_le_add hN₀.le (le_of_eq ?_)
        field_simp; ring
    _ = η := add_halves η

end IsShortRangeDecomp

end FunctionalLimit
