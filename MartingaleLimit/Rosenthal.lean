/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Domination
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The Burkholder–Rosenthal inequality

For square-integrable martingale differences `X j` and every real `p > 0`,
`E sup |S|^p ≤ C_p E max(⟨S⟩^(1/2), sup |X|)^p`, with an explicit constant. The proof is a good-`λ`
inequality, which needs neither Burkholder's square function inequality nor `p ≥ 2`.

## Main statements

* `lintegral_rpow_le_of_goodLambda`: a good-`λ` inequality implies a moment inequality.
* `measureReal_goodLambda`: the good-`λ` inequality for martingales.
* `lintegral_iSup_rpow_le_burkholder`: the inequality on an infinite horizon.
* `lintegral_iSup_range_rpow_le_burkholder`: on a finite horizon, with
  `E ⟨S⟩^(p/2) + E max |X j|^p` on the right-hand side.
* `lintegral_iSup_range_rpow_le_rosenthal`: on a finite horizon, with
  `E ⟨S⟩^(p/2) + ∑ E |X j|^p` on the right-hand side.

## References

* Burkholder (1973), *Ann. Probab.* 1, 19–42, Theorem 21.1; Rosenthal (1970), *Israel J. Math.* 8.
* Hall and Heyde (1980), *Martingale Limit Theory and Its Application*, Chapter 2.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

section GoodLambda

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The truncated form, for a bounded real function. -/
private theorem goodLambda_real [IsFiniteMeasure μ] {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω) {M : ℝ} (hM : ∀ ω, f ω ≤ M)
    {p β δ : ℝ} (hp : 0 < p) (hβ : 0 < β) (hδ : 0 < δ) {ε : ℝ≥0∞}
    (hε : ENNReal.ofReal (β ^ p) * ε ≤ 2⁻¹)
    (h : ∀ t > 0, μ {ω | β * t < f ω} ≤ ε * μ {ω | t < f ω} + μ {ω | δ * t < g ω}) :
    ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ ≤
      2 * ENNReal.ofReal ((β / δ) ^ p) * ∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂μ := by
  have hlayer : ∀ {u : Ω → ℝ} {c : ℝ}, Measurable u → (∀ ω, 0 ≤ u ω) → 0 < c →
      ENNReal.ofReal ((1 / c) ^ p) * ∫⁻ ω, ENNReal.ofReal (u ω ^ p) ∂μ =
        ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), μ {ω | c * t < u ω} *
          ENNReal.ofReal (t ^ (p - 1)) := fun {u c} hu hu0 hc => by
    have h1 := lintegral_rpow_eq_lintegral_meas_lt_mul μ (f := fun ω => u ω / c)
      (ae_of_all _ fun ω => div_nonneg (hu0 ω) hc.le) (hu.div_const c).aemeasurable hp
    have e : ∀ t, {ω | t < u ω / c} = {ω | c * t < u ω} := fun t => by
      ext ω; simp only [mem_ofPred_eq, lt_div_iff₀ hc, mul_comm]
    simp only [e] at h1
    rw [← h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (hu0 ω)]
    congr 2
    ring
  set A := ∫⁻ ω, ENNReal.ofReal (f ω ^ p) ∂μ with hA
  set B := ∫⁻ ω, ENNReal.ofReal (g ω ^ p) ∂μ with hB
  have hAt : A ≠ ∞ := by
    refine ((lintegral_mono (g := fun _ => ENNReal.ofReal (M ^ p)) fun ω =>
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf0 ω) (hM ω) hp.le)).trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hmeas : ∀ c : ℝ, Measurable fun t : ℝ => μ {ω | c * t < f ω} := fun c =>
    Antitone.measurable (f := fun s : ℝ => μ {ω | s < f ω})
      (fun a b hab => measure_mono fun ω (hω : b < f ω) => hab.trans_lt hω) |>.comp
      (measurable_const_mul c)
  have key : ENNReal.ofReal ((1 / β) ^ p) * A ≤ ε * A + ENNReal.ofReal ((1 / δ) ^ p) * B := by
    have h1 := hlayer hf hf0 one_pos
    simp only [div_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
    rw [hlayer hf hf0 hβ, hlayer hg hg0 hδ, hA, h1, mul_left_comm, ← mul_add]
    gcongr
    have hεt : ε ≠ ∞ := by
      rintro rfl
      rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne'] at hε
      exact absurd hε (by simp)
    have hw : Measurable fun t : ℝ => ENNReal.ofReal (t ^ (p - 1)) := by fun_prop
    have hm1 : Measurable fun t : ℝ => ε * (μ {ω | t < f ω} * ENNReal.ofReal (t ^ (p - 1))) := by
      have := hmeas 1
      simp only [one_mul] at this
      exact (this.mul hw).const_mul ε
    rw [← lintegral_const_mul' _ _ hεt, ← lintegral_add_left hm1]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    calc μ {ω | β * t < f ω} * ENNReal.ofReal (t ^ (p - 1))
        ≤ (ε * μ {ω | t < f ω} + μ {ω | δ * t < g ω}) * ENNReal.ofReal (t ^ (p - 1)) := by
          gcongr; exact h t ht
      _ = _ := by rw [add_mul, mul_assoc]
  have hββ : ENNReal.ofReal (β ^ p) * ENNReal.ofReal ((1 / β) ^ p) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hβ.le (by positivity),
      mul_one_div_cancel hβ.ne', Real.one_rpow, ENNReal.ofReal_one]
  have hβδ : ENNReal.ofReal (β ^ p) * ENNReal.ofReal ((1 / δ) ^ p) =
      ENNReal.ofReal ((β / δ) ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hβ.le (by positivity),
      mul_one_div]
  have h2 : A ≤ 2⁻¹ * A + ENNReal.ofReal ((β / δ) ^ p) * B := by
    calc A = ENNReal.ofReal (β ^ p) * (ENNReal.ofReal ((1 / β) ^ p) * A) := by
          rw [← mul_assoc, hββ, one_mul]
      _ ≤ ENNReal.ofReal (β ^ p) * (ε * A + ENNReal.ofReal ((1 / δ) ^ p) * B) := by gcongr
      _ = (ENNReal.ofReal (β ^ p) * ε) * A + ENNReal.ofReal ((β / δ) ^ p) * B := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, hβδ]
      _ ≤ _ := by gcongr
  have h3 : 2⁻¹ * A ≤ ENNReal.ofReal ((β / δ) ^ p) * B := by
    have hh : 2⁻¹ * A ≠ ∞ := ENNReal.mul_ne_top (by simp) hAt
    refine (ENNReal.add_le_add_iff_left hh).1 (le_trans (le_of_eq ?_) h2)
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  calc A = 2 * (2⁻¹ * A) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ 2 * (ENNReal.ofReal ((β / δ) ^ p) * B) := by gcongr
    _ = _ := by rw [mul_assoc]

/-- **From a good-`λ` inequality to a moment inequality.** If
`μ(F > β t, G ≤ δ t) ≤ ε μ(F > t)` for all `t > 0`, with `β ≥ 1` and `β ^ p ε ≤ 1 / 2`, then
`∫ F ^ p ≤ 2 (β / δ) ^ p ∫ G ^ p`. Finiteness of the left-hand side is part of the conclusion. -/
theorem lintegral_rpow_le_of_goodLambda [IsFiniteMeasure μ] {F G : Ω → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) {p β δ : ℝ} (hp : 0 < p) (hβ : 1 ≤ β) (hδ : 0 < δ) {ε : ℝ≥0∞}
    (hε : ENNReal.ofReal (β ^ p) * ε ≤ 2⁻¹)
    (h : ∀ t > 0, μ {ω | ENNReal.ofReal (β * t) < F ω ∧ G ω ≤ ENNReal.ofReal (δ * t)} ≤
      ε * μ {ω | ENNReal.ofReal t < F ω}) :
    ∫⁻ ω, F ω ^ p ∂μ ≤ 2 * ENNReal.ofReal ((β / δ) ^ p) * ∫⁻ ω, G ω ^ p ∂μ := by
  have hβ0 : 0 < β := one_pos.trans_le hβ
  by_cases hGt : ∫⁻ ω, G ω ^ p ∂μ = ∞
  · rw [hGt, ENNReal.mul_top]
    · exact le_top
    · exact mul_ne_zero two_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hGf : ∀ᵐ ω ∂μ, G ω ≠ ∞ := by
    filter_upwards [ae_lt_top (hG.pow_const p) hGt] with ω hω h'
    rw [h', ENNReal.top_rpow_of_pos hp] at hω
    exact lt_irrefl _ hω
  have hr : ∀ x : ℝ≥0∞, x ≠ ∞ → ENNReal.ofReal (x.toReal ^ p) = x ^ p := fun x hx => by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le, ENNReal.ofReal_toReal hx]
  -- the inequality for the truncations of `F`
  have hN : ∀ N : ℕ, ∫⁻ ω, min (F ω) N ^ p ∂μ ≤
      2 * ENNReal.ofReal ((β / δ) ^ p) * ∫⁻ ω, G ω ^ p ∂μ := fun N => by
    have hft : ∀ ω, min (F ω) N ≠ ∞ := fun ω =>
      ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top N)).ne
    have h1 := goodLambda_real (μ := μ) (f := fun ω => (min (F ω) N).toReal)
      (g := fun ω => (G ω).toReal) (hF.min measurable_const).ennreal_toReal hG.ennreal_toReal
      (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg) (M := N)
      (fun ω => ENNReal.toReal_le_of_le_ofReal N.cast_nonneg (by
        rw [ENNReal.ofReal_natCast]; exact min_le_right _ _)) hp hβ0 hδ hε fun t ht => ?_
    · simp only [hr _ (hft _)] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      exact lintegral_congr_ae (hGf.mono fun ω hω => hr _ hω)
    · have e : ∀ s : ℝ, 0 ≤ s → ∀ ω, s < (min (F ω) N).toReal ↔
          ENNReal.ofReal s < F ω ∧ ENNReal.ofReal s < N := fun s hs ω => by
        rw [← ENNReal.ofReal_lt_iff_lt_toReal hs (hft ω), lt_min_iff]
      calc μ {ω | β * t < (min (F ω) N).toReal}
          ≤ μ ({ω | ENNReal.ofReal (β * t) < F ω ∧ G ω ≤ ENNReal.ofReal (δ * t)} ∩
              {_ω | ENNReal.ofReal (β * t) < N} ∪ {ω | δ * t < (G ω).toReal}) := by
            refine measure_mono_ae ?_
            filter_upwards [hGf] with ω hω (h2 : β * t < _)
            rw [e _ (mul_nonneg hβ0.le (le_of_lt ht))] at h2
            by_cases h3 : G ω ≤ ENNReal.ofReal (δ * t)
            · exact Or.inl ⟨⟨h2.1, h3⟩, h2.2⟩
            · exact Or.inr ((ENNReal.ofReal_lt_iff_lt_toReal
                (mul_nonneg hδ.le (le_of_lt ht)) hω).1 (not_le.1 h3))
        _ ≤ μ ({ω | ENNReal.ofReal (β * t) < F ω ∧ G ω ≤ ENNReal.ofReal (δ * t)} ∩
              {_ω | ENNReal.ofReal (β * t) < N}) + μ {ω | δ * t < (G ω).toReal} :=
            measure_union_le _ _
        _ ≤ _ := by
            gcongr
            by_cases h4 : ENNReal.ofReal (β * t) < N
            · have h5 : ENNReal.ofReal t < N :=
                (ENNReal.ofReal_le_ofReal (by nlinarith)).trans_lt h4
              refine (measure_mono inter_subset_left).trans ((h t ht).trans (le_of_eq ?_))
              congr 2
              ext ω
              rw [mem_ofPred_eq, mem_ofPred_eq, e t ht.le]
              simp [h5]
            · simp [h4]
  have hsup : ∀ ω, ⨆ N : ℕ, min (F ω) N ^ p = F ω ^ p := fun ω => by
    refine iSup_eq_of_tendsto (fun a b hab => ?_) ?_
    · have : (a : ℝ≥0∞) ≤ b := Nat.cast_le.2 hab
      gcongr
    · have h1 : Tendsto (fun N : ℕ => min (F ω) N) atTop (𝓝 (min (F ω) ∞)) :=
        tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
      rw [min_top_right] at h1
      exact (ENNReal.continuous_rpow_const.tendsto _).comp h1
  calc ∫⁻ ω, F ω ^ p ∂μ = ∫⁻ ω, ⨆ N : ℕ, min (F ω) N ^ p ∂μ := by simp_rw [hsup]
    _ = ⨆ N : ℕ, ∫⁻ ω, min (F ω) N ^ p ∂μ := by
        refine lintegral_iSup (fun N => (hF.min measurable_const).pow_const p) fun a b hab ω => ?_
        have : (a : ℝ≥0∞) ≤ b := Nat.cast_le.2 hab
        dsimp only
        gcongr
    _ ≤ _ := iSup_le hN

end GoodLambda

section Martingale

/-- The pathwise step: between the first passages of the levels `a` and `b`, a sequence of partial
sums with increments at most `d` moves by at least `b - a - d`. -/
theorem le_abs_sum_between {x : ℕ → ℝ} {N : ℕ} {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hx : ∀ j < N, |x j| ≤ d) (h : ∃ k ≤ N, b < |∑ j ∈ Finset.range k, x j|) :
    b - a - d ≤ |∑ j ∈ Finset.range N,
      if (∃ k ≤ j, a < |∑ i ∈ Finset.range k, x i|) ∧
        ∀ k ≤ j, |∑ i ∈ Finset.range k, x i| ≤ b then x j else 0| := by
  classical
  set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, x j with hS
  have hb : ∃ k, b < |S k| := let ⟨k, _, h⟩ := h; ⟨k, h⟩
  have ha' : ∃ k, a < |S k| := let ⟨k, h⟩ := hb; ⟨k, hab.trans_lt h⟩
  set n := Nat.find hb with hn
  set m := Nat.find ha' with hm
  have hnN : n ≤ N := let ⟨k, hk, h⟩ := h; (Nat.find_min' hb h).trans hk
  have hmn : m ≤ n := Nat.find_min' ha' (hab.trans_lt (Nat.find_spec hb))
  have hcond : ∀ j, ((∃ k ≤ j, a < |S k|) ∧ ∀ k ≤ j, |S k| ≤ b) ↔ m ≤ j ∧ j < n := fun j => by
    refine and_congr ⟨fun ⟨k, hk, h⟩ => (Nat.find_min' ha' h).trans hk,
      fun h => ⟨m, h, Nat.find_spec ha'⟩⟩ ⟨fun h => ?_, fun h k hk => ?_⟩
    · by_contra hc
      exact absurd (Nat.find_spec hb) (not_lt.2 (h n (not_lt.1 hc)))
    · exact not_lt.1 (Nat.find_min hb (hk.trans_lt h))
  have e : ∑ j ∈ Finset.range N, (if (∃ k ≤ j, a < |S k|) ∧ ∀ k ≤ j, |S k| ≤ b then x j else 0) =
      S n - S m := by
    simp only [hcond]
    rw [← Finset.sum_filter, ← Finset.sum_Ico_eq_sub _ hmn]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨fun h => h.2, fun h => ⟨h.2.trans_le hnN, h⟩⟩
  have hm0 : m ≠ 0 := fun h0 => by
    have := Nat.find_spec ha'
    rw [← hm, h0] at this
    simp only [hS, Finset.range_zero, Finset.sum_empty, abs_zero] at this
    linarith
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have h1 : |S i| ≤ a := not_lt.1 (Nat.find_min ha' (by rw [← hm, hi]; exact Nat.lt_succ_self i))
  have h2 : |S m| ≤ a + d := by
    have : S m = S i + x i := by rw [hi, hS]; exact Finset.sum_range_succ _ _
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add h1 (hx i (by omega)))
  have h3 : b < |S n| := Nat.find_spec hb
  have h4 := abs_sub_abs_le_abs_sub (S n) (S m)
  change _ ≤ |∑ j ∈ Finset.range N,
    (if (∃ k ≤ j, a < |S k|) ∧ ∀ k ≤ j, |S k| ≤ b then x j else 0)|
  rw [e]
  linarith

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure μ] in
/-- The second moment of a martingale transform by predictable events. -/
theorem integral_sq_sum_indicator [IsFiniteMeasure μ]
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {s : ℕ → Set Ω}
    (hs : ∀ j, MeasurableSet[ℱ j] (s j)) (N : ℕ) :
    MemLp (fun ω => ∑ j ∈ Finset.range N, (s j).indicator (X j) ω) 2 μ ∧
    ∫ ω, (∑ j ∈ Finset.range N, (s j).indicator (X j) ω) ^ 2 ∂μ =
      ∫ ω, ∑ j ∈ Finset.range N, (s j).indicator (fun ω => X j ω ^ 2) ω ∂μ := by
  have hD : ∀ j, MemLp ((s j).indicator (X j)) 2 μ := fun j =>
    (hX j).indicator (ℱ.le j _ (hs j)).nullMeasurableSet
  have hDm : ∀ j, StronglyMeasurable[ℱ (j + 1)] ((s j).indicator (X j)) := fun j =>
    (hXm j).indicator (ℱ.mono (Nat.le_succ j) _ (hs j))
  have hU : ∀ N, MemLp (fun ω => ∑ j ∈ Finset.range N, (s j).indicator (X j) ω) 2 μ := fun N =>
    memLp_finsetSum _ fun j _ => hD j
  refine ⟨hU N, ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    set U : Ω → ℝ := fun ω => ∑ j ∈ Finset.range N, (s j).indicator (X j) ω with hUd
    have hW : StronglyMeasurable[ℱ N] ((s N).indicator U) :=
      (stronglyMeasurable_partialSum hDm N).indicator (hs N)
    have hWX : Integrable ((s N).indicator U * X N) μ :=
      ((hU N).indicator (ℱ.le N _ (hs N)).nullMeasurableSet).integrable_mul (hX N)
    have hcross : ∫ ω, U ω * (s N).indicator (X N) ω ∂μ = 0 := by
      have e : ∀ ω, U ω * (s N).indicator (X N) ω = ((s N).indicator U * X N) ω := fun ω => by
        by_cases h : ω ∈ s N <;> simp [h]
      simp_rw [e]
      rw [← integral_condExp (ℱ.le N)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hWX
        ((hX N).integrable one_le_two), hmd N] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    have i1 := (hU N).integrable_sq
    have i2 : Integrable (fun ω => 2 * (U ω * (s N).indicator (X N) ω)) μ :=
      ((hU N).integrable_mul (hD N)).const_mul 2
    have i3 := (hD N).integrable_sq
    have i4 : Integrable (fun ω => ∑ j ∈ Finset.range N,
        (s j).indicator (fun ω => X j ω ^ 2) ω) μ := integrable_finsetSum _ fun j _ =>
      (hX j).integrable_sq.indicator (ℱ.le j _ (hs j))
    have e3 : ∀ ω, (s N).indicator (X N) ω ^ 2 = (s N).indicator (fun ω => X N ω ^ 2) ω :=
      fun ω => by by_cases h : ω ∈ s N <;> simp [h]
    have e : ∀ ω, (∑ j ∈ Finset.range (N + 1), (s j).indicator (X j) ω) ^ 2 =
        (U ω ^ 2 + 2 * (U ω * (s N).indicator (X N) ω)) + (s N).indicator (X N) ω ^ 2 :=
      fun ω => by rw [Finset.sum_range_succ]; ring
    have i12 : Integrable (fun ω => U ω ^ 2 + 2 * (U ω * (s N).indicator (X N) ω)) μ := i1.add i2
    simp_rw [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, hcross, ih, mul_zero,
      add_zero]
    simp_rw [e3] at i3 ⊢
    rw [← integral_add i4 i3]
    simp_rw [Finset.sum_range_succ]

/-- **The good-`λ` inequality for martingales** (Burkholder (1973)). -/
theorem measureReal_goodLambda (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (N : ℕ) {β δ t : ℝ}
    (hβ : 1 + δ < β) (hδ : 0 < δ) (ht : 0 < t) :
    μ.real {ω | (∃ k ≤ N, β * t < |∑ j ∈ Finset.range k, X j ω|) ∧
        compensator (fun j ω => X j ω ^ 2) ℱ μ N ω ≤ (δ * t) ^ 2 ∧ ∀ j < N, |X j ω| ≤ δ * t} ≤
      (δ / (β - 1 - δ)) ^ 2 * μ.real {ω | ∃ k ≤ N, t < |∑ j ∈ Finset.range k, X j ω|} := by
  set S : ℕ → Ω → ℝ := fun k ω => ∑ j ∈ Finset.range k, X j ω with hS
  set V := compensator (fun j ω => X j ω ^ 2) ℱ μ with hV
  have hSm : ∀ k, StronglyMeasurable[ℱ k] (S k) := stronglyMeasurable_partialSum hXm
  have hE : ∀ (c : ℝ) j, MeasurableSet[ℱ j] {ω | ∃ k ≤ j, c < |S k ω|} := fun c j => by
    have : {ω | ∃ k ≤ j, c < |S k ω|} = ⋃ k ∈ Finset.range (j + 1), {ω | c < |S k ω|} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k hk =>
      ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) _
        ((hSm k).norm.measurable measurableSet_Ioi)
  set s : ℕ → Set Ω := fun j => {ω | ((∃ k ≤ j, t < |S k ω|) ∧ ∀ k ≤ j, |S k ω| ≤ β * t) ∧
    V (j + 1) ω ≤ (δ * t) ^ 2} with hsd
  have hs : ∀ j, MeasurableSet[ℱ j] (s j) := fun j => by
    have e : s j = ({ω | ∃ k ≤ j, t < |S k ω|} ∩ {ω | ∃ k ≤ j, β * t < |S k ω|}ᶜ) ∩
        {ω | V (j + 1) ω ≤ (δ * t) ^ 2} := by
      ext ω; simp [hsd]
    rw [e]
    exact ((hE t j).inter (hE (β * t) j).compl).inter
      ((stronglyMeasurable_compensator le_rfl).measurable measurableSet_Iic)
  obtain ⟨hU2, hUsq⟩ := integral_sq_sum_indicator hXm hX hmd hs N
  set U : Ω → ℝ := fun ω => ∑ j ∈ Finset.range N, (s j).indicator (X j) ω with hUd
  have h0 : ∀ j ω, 0 ≤ X j ω ^ 2 := fun _ _ => sq_nonneg _
  set A : Set Ω := {ω | ∃ k ≤ N, t < |S k ω|} with hA
  have hAm : MeasurableSet A := ℱ.le N _ (hE t N)
  have hEU : ∫ ω, U ω ^ 2 ∂μ ≤ (δ * t) ^ 2 * μ.real A := by
    rw [hUsq, integral_sum_indicator_eq (fun j => (hX j).integrable_sq) hs]
    have e : ∫ ω, A.indicator (fun _ => (δ * t) ^ 2) ω ∂μ = (δ * t) ^ 2 * μ.real A := by
      rw [integral_indicator_const _ hAm, smul_eq_mul, mul_comm]
    rw [← e]
    refine integral_mono_ae (integrable_finsetSum _ fun j _ =>
      integrable_condExp.indicator (ℱ.le j _ (hs j))) ((integrable_const _).indicator hAm) ?_
    filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) h0] with ω hω
    by_cases hωA : ω ∈ A
    · rw [indicator_of_mem hωA]
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_ite_succ_le hω (sq_nonneg (δ * t)) N)
      simp only [indicator_apply]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd h1.2 h2
      · exact hω j
      · exact le_rfl
    · rw [indicator_of_notMem hωA]
      refine le_of_eq (Finset.sum_eq_zero fun j hj => indicator_of_notMem (fun h => hωA ?_) _)
      obtain ⟨⟨⟨k, hk, h'⟩, -⟩, -⟩ := h
      exact ⟨k, hk.trans (Finset.mem_range.1 hj).le, h'⟩
  set c : ℝ := (β - 1 - δ) * t with hc
  have hc0 : 0 < c := mul_pos (by linarith) ht
  have hsub : ∀ᵐ ω ∂μ, ω ∈ {ω | (∃ k ≤ N, β * t < |S k ω|) ∧ V N ω ≤ (δ * t) ^ 2 ∧
      ∀ j < N, |X j ω| ≤ δ * t} → ω ∈ {ω | c ^ 2 ≤ U ω ^ 2} := by
    filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) h0] with ω hω ⟨h1, h2, h3⟩
    have h4 := le_abs_sum_between (x := fun j => X j ω) ht.le (by nlinarith : t ≤ β * t) h3 h1
    have e : U ω = ∑ j ∈ Finset.range N, (if (∃ k ≤ j, t < |∑ i ∈ Finset.range k, X i ω|) ∧
        ∀ k ≤ j, |∑ i ∈ Finset.range k, X i ω| ≤ β * t then X j ω else 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h5 : V (j + 1) ω ≤ (δ * t) ^ 2 :=
        (sum_range_mono_of_nonneg hω (Nat.succ_le_of_lt (Finset.mem_range.1 hj))).trans h2
      simp only [indicator_apply, hsd, mem_ofPred_eq, h5, and_true, hS]
    rw [← e] at h4
    change c ^ 2 ≤ U ω ^ 2
    rw [← sq_abs (U ω)]
    gcongr
    refine le_trans (le_of_eq ?_) h4
    rw [hc]; ring
  have hch := mul_meas_ge_le_integral_of_nonneg (μ := μ) (ae_of_all _ fun ω => sq_nonneg (U ω))
    hU2.integrable_sq (c ^ 2)
  have h6 : c ^ 2 * μ.real {ω | c ^ 2 ≤ U ω ^ 2} ≤ (δ * t) ^ 2 * μ.real A := hch.trans hEU
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  have h7 : (δ / (β - 1 - δ)) ^ 2 = (δ * t) ^ 2 / c ^ 2 := by
    rw [hc, ← div_pow, mul_div_mul_right _ _ ht.ne']
  rw [h7, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact h6

/-- The constant `2 (2 (1 + 2^((p+1)/2)))^p` of the Burkholder–Rosenthal inequality. -/
noncomputable def rosenthalConst (p : ℝ) : ℝ≥0∞ :=
  2 * ENNReal.ofReal ((2 * (1 + 2 ^ ((p + 1) / 2))) ^ p)

theorem rosenthalConst_ne_top (p : ℝ) : rosenthalConst p ≠ ∞ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top

private theorem ofReal_lt_eNorm {a x : ℝ} (ha : 0 ≤ a) : ENNReal.ofReal a < ‖x‖ₑ ↔ a < |x| := by
  rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha]

/-- **The Burkholder–Rosenthal inequality on an infinite horizon.** For square-integrable
martingale differences and every real `p > 0`,
`E sup_n |∑_{j<n} X j|^p ≤ C_p E max(sup_n (∑_{j<n} E[X j² | ℱ j])^(1/2), sup_j |X j|)^p`. -/
theorem lintegral_iSup_rpow_le_burkholder (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, (⨆ n, ‖∑ j ∈ Finset.range n, X j ω‖ₑ) ^ p ∂μ ≤ rosenthalConst p *
      ∫⁻ ω, max (⨆ n, ENNReal.ofReal √(compensator (fun j ω => X j ω ^ 2) ℱ μ n ω))
        (⨆ j, ‖X j ω‖ₑ) ^ p ∂μ := by
  have hXm' : ∀ j, Measurable (X j) := fun j => ((hXm j).mono (ℱ.le _)).measurable
  set q : ℝ := (2 ^ ((p + 1) / 2))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  set δ : ℝ := q / (1 + q) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by rw [hδ, div_lt_one (by positivity)]; linarith
  have hδq : δ / (2 - 1 - δ) = q := by
    rw [hδ]; field_simp; ring
  have hC : (2 / δ) ^ p = (2 * (1 + 2 ^ ((p + 1) / 2))) ^ p := by
    congr 1
    rw [hδ, hq]; field_simp; ring
  rw [rosenthalConst, ← hC]
  refine lintegral_rpow_le_of_goodLambda (β := 2) (ε := ENNReal.ofReal (q ^ 2))
    (Measurable.iSup fun n => (Finset.measurable_fun_sum _ fun j _ => hXm' j).eNorm)
    ((Measurable.iSup fun n => (measurable_compensator n).sqrt.ennreal_ofReal).max
      (Measurable.iSup fun j => (hXm' j).eNorm)) hp one_le_two hδ0 ?_ fun t ht => ?_
  · rw [← ENNReal.ofReal_mul (by positivity)]
    have : (2 : ℝ) ^ p * q ^ 2 = 2⁻¹ := by
      rw [hq, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_neg
        zero_le_two, ← Real.rpow_add two_pos, ← Real.rpow_neg_one]
      congr 1
      push_cast
      ring
    rw [this, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  · set A : ℕ → Set Ω := fun N => {ω | (∃ k ≤ N, 2 * t < |∑ j ∈ Finset.range k, X j ω|) ∧
      (∀ n, compensator (fun j ω => X j ω ^ 2) ℱ μ n ω ≤ (δ * t) ^ 2) ∧
        ∀ j, |X j ω| ≤ δ * t} with hA
    have hmono : Monotone A := fun a b hab ω ⟨⟨k, hk, h⟩, h'⟩ => ⟨⟨k, hk.trans hab, h⟩, h'⟩
    have hsub : {ω | ENNReal.ofReal (2 * t) < ⨆ n, ‖∑ j ∈ Finset.range n, X j ω‖ₑ ∧
        max (⨆ n, ENNReal.ofReal √(compensator (fun j ω => X j ω ^ 2) ℱ μ n ω))
          (⨆ j, ‖X j ω‖ₑ) ≤ ENNReal.ofReal (δ * t)} ⊆ ⋃ N, A N := by
      rintro ω ⟨h1, h2⟩
      obtain ⟨k, hk⟩ := lt_iSup_iff.1 h1
      rw [ofReal_lt_eNorm (by positivity)] at hk
      rw [max_le_iff, iSup_le_iff, iSup_le_iff] at h2
      refine mem_iUnion.2 ⟨k, ⟨k, le_rfl, hk⟩, fun n => ?_, fun j => ?_⟩
      · have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.1 n)
        exact (Real.sqrt_le_left (by positivity)).1 this
      · refine not_lt.1 fun h => absurd (h2.2 j) (not_le.2 ?_)
        exact (ofReal_lt_eNorm (by positivity)).2 h
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun N => ?_
    have h3 := measureReal_goodLambda hXm hX hmd N (β := 2) (by linarith) hδ0 ht
    rw [hδq] at h3
    calc μ (A N) ≤ μ {ω | (∃ k ≤ N, 2 * t < |∑ j ∈ Finset.range k, X j ω|) ∧
          compensator (fun j ω => X j ω ^ 2) ℱ μ N ω ≤ (δ * t) ^ 2 ∧
            ∀ j < N, |X j ω| ≤ δ * t} :=
          measure_mono fun ω ⟨h1, h2, h3⟩ => ⟨h1, h2 N, fun j _ => h3 j⟩
      _ ≤ ENNReal.ofReal (q ^ 2) * μ {ω | ∃ k ≤ N, t < |∑ j ∈ Finset.range k, X j ω|} := by
          rw [← ofReal_measureReal, ← ofReal_measureReal (μ := μ) (s := {ω | ∃ k ≤ N, _}),
            ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal h3
      _ ≤ _ := by
          gcongr
          rintro ⟨k, -, h⟩
          exact ((ofReal_lt_eNorm ht.le).2 h).trans_le
            (le_iSup (fun n => ‖∑ j ∈ Finset.range n, X j _‖ₑ) k)

/-- **The Burkholder–Rosenthal inequality on a finite horizon**, for every real `p > 0`:
`E max_{k ≤ N} |∑_{j<k} X j|^p ≤ C_p (E (∑_{j<N} E[X j² | ℱ j])^(p/2) + E max_{j<N} |X j|^p)`.
This is the inequality of Hall and Heyde (1980), Theorem 2.11, for square-integrable differences. -/
theorem lintegral_iSup_range_rpow_le_burkholder (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∫⁻ ω, (⨆ k ∈ Finset.range (N + 1), ‖∑ j ∈ Finset.range k, X j ω‖ₑ) ^ p ∂μ ≤
      rosenthalConst p *
        (∫⁻ ω, ENNReal.ofReal (compensator (fun j ω => X j ω ^ 2) ℱ μ N ω ^ (p / 2)) ∂μ +
          ∫⁻ ω, (⨆ j ∈ Finset.range N, ‖X j ω‖ₑ) ^ p ∂μ) := by
  set X' : ℕ → Ω → ℝ := fun j => if j < N then X j else 0 with hX'
  have hlt : ∀ {j}, j < N → X' j = X j := fun h => ite_eq_left h
  have hge : ∀ {j}, ¬ j < N → X' j = 0 := fun h => ite_eq_right h
  have h1 := lintegral_iSup_rpow_le_burkholder (μ := μ) (ℱ := ℱ) (X := X') (fun j => ?_)
    (fun j => ?_) (fun j => ?_) hp
  · refine (lintegral_mono fun ω => ?_).trans (h1.trans ?_)
    · refine ENNReal.rpow_le_rpow (iSup₂_le fun k hk => ?_) hp.le
      refine le_trans (le_of_eq ?_) (le_iSup (fun n => ‖∑ j ∈ Finset.range n, X' j ω‖ₑ) k)
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hlt ((Finset.mem_range.1 hj).trans_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))]
    · gcongr
      have hm : Measurable fun ω => (⨆ j ∈ Finset.range N, ‖X j ω‖ₑ) ^ p :=
        (Measurable.biSup _ (Finset.countable_toSet _) fun j _ =>
          ((hXm j).mono (ℱ.le _)).measurable.eNorm).pow_const p
      rw [← lintegral_add_right _ hm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_condExp_nonneg (μ := μ) (ℱ := ℱ) (Z := fun j ω => X j ω ^ 2)
        fun _ _ => sq_nonneg _] with ω hω
      have hV : ∀ n, compensator (fun j ω => X' j ω ^ 2) ℱ μ n ω ≤
          compensator (fun j ω => X j ω ^ 2) ℱ μ N ω := fun n => by
        have e : ∀ j, (μ[fun ω => X' j ω ^ 2 | ℱ j]) ω =
            if j < N then (μ[fun ω => X j ω ^ 2 | ℱ j]) ω else 0 := fun j => by
          split_ifs with h
          · rw [hlt h]
          · have : (fun ω => X' j ω ^ 2) = (0 : Ω → ℝ) := by funext ω; simp [hge h]
            rw [this, condExp_zero, Pi.zero_apply]
        simp only [compensator, e]
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hω j
        exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
      have hV0 : 0 ≤ compensator (fun j ω => X j ω ^ 2) ℱ μ N ω :=
        Finset.sum_nonneg fun j _ => hω j
      rcases le_total (⨆ n, ENNReal.ofReal √(compensator (fun j ω => X' j ω ^ 2) ℱ μ n ω))
        (⨆ j, ‖X' j ω‖ₑ) with h | h
      · rw [max_eq_right h]
        refine le_trans ?_ le_add_self
        refine ENNReal.rpow_le_rpow (iSup_le fun j => ?_) hp.le
        by_cases hj : j < N
        · rw [hlt hj]
          exact le_iSup₂ (f := fun j (_ : j ∈ Finset.range N) => ‖X j ω‖ₑ) j (Finset.mem_range.2 hj)
        · rw [hge hj]; simp
      · rw [max_eq_left h]
        refine le_trans ?_ le_self_add
        calc (⨆ n, ENNReal.ofReal √(compensator (fun j ω => X' j ω ^ 2) ℱ μ n ω)) ^ p
            ≤ ENNReal.ofReal √(compensator (fun j ω => X j ω ^ 2) ℱ μ N ω) ^ p := by
              gcongr
              exact iSup_le fun n => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hV n))
          _ = _ := by
              rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp.le, Real.sqrt_eq_rpow,
                ← Real.rpow_mul hV0]
              congr 2
              ring
  · by_cases h : j < N
    · rw [hlt h]; exact hXm j
    · rw [hge h]; exact stronglyMeasurable_zero
  · by_cases h : j < N
    · rw [hlt h]; exact hX j
    · rw [hge h]; exact MemLp.zero
  · by_cases h : j < N
    · rw [hlt h]; exact hmd j
    · rw [hge h, condExp_zero]

/-- **Rosenthal's inequality for martingales**, for every real `p > 0`:
`E max_{k ≤ N} |∑_{j<k} X j|^p ≤ C_p (E (∑_{j<N} E[X j² | ℱ j])^(p/2) + ∑_{j<N} E |X j|^p)`. The
version with `E max_{j<N} |X j|^p`, `lintegral_iSup_range_rpow_le_burkholder`, is sharper. For
`p ≥ 2` this is the upper bound in Hall and Heyde (1980), Theorem 2.12. -/
theorem lintegral_iSup_range_rpow_le_rosenthal (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∫⁻ ω, (⨆ k ∈ Finset.range (N + 1), ‖∑ j ∈ Finset.range k, X j ω‖ₑ) ^ p ∂μ ≤
      rosenthalConst p *
        (∫⁻ ω, ENNReal.ofReal (compensator (fun j ω => X j ω ^ 2) ℱ μ N ω ^ (p / 2)) ∂μ +
          ∑ j ∈ Finset.range N, ∫⁻ ω, ‖X j ω‖ₑ ^ p ∂μ) := by
  refine (lintegral_iSup_range_rpow_le_burkholder hXm hX hmd hp N).trans ?_
  gcongr
  rw [← lintegral_finsetSum' _ fun j _ =>
    (((hXm j).mono (ℱ.le _)).measurable.eNorm.pow_const p).aemeasurable]
  refine lintegral_mono fun ω => (ENNReal.le_rpow_inv_iff hp).1 (iSup₂_le fun j hj => ?_)
  rw [ENNReal.le_rpow_inv_iff hp]
  exact Finset.single_le_sum (f := fun j => ‖X j ω‖ₑ ^ p) (fun _ _ => zero_le) hj

end Martingale

end MartingaleLimit
