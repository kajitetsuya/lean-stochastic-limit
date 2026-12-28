/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance.StrongMixing
import StrongMixing.Quantile

/-!
# Rio's covariance inequality

The covariance of `X` and `Y` is at most `2 ∫₀^{2a} Q_X Q_Y`, where `Q_X` and `Q_Y` are the quantile
functions of `|X|` and `|Y|`, and `a` bounds the dependence between the level sets of the two variables.

We use three measures of dependence, from weak to strong, all without the factor `2` in Rio's definition:
* `TailMixingLE μ X Y a`: level sets `{s < X}` against level sets `{t < Y}`;
* `LevelMixingLE μ m Y a`: the σ-algebra `m` against level sets `{t < Y}`;
* `StrongMixing.AlphaMixingLE μ m₁ m₂ a`: two σ-algebras (Rosenblatt's coefficient).

## Main results

* `TailMixingLE.ofReal_abs_covariance_le`: Rio's inequality (Rio 2017, Theorem 1.1(a)).
* `LevelMixingLE.lintegral_mul_condExp_sub_le`: `E |f (E[Y | m] - E Y)| ≤ 2 ∫₀^{2a} Q_f Q_Y`, for `f`
  measurable with respect to `m`, without any condition on the product `f Y`.
* `lintegral_normQuantile_condExp_mul_le`: conditional expectations have smaller quantile functions,
  in the integrated sense.
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology LongRunVariance
open scoped ENNReal

namespace StrongMixing

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The quantile function of the norm of a random vector. -/
noncomputable abbrev normQuantile {E : Type*} [ENorm E] (μ : Measure Ω) (X : Ω → E) : ℝ → ℝ≥0∞ :=
  tailQuantile μ fun ω => ‖X ω‖ₑ

/-- The upper level sets of `X` and `Y` have dependence at most `a`. -/
def TailMixingLE (μ : Measure Ω) (X Y : Ω → ℝ) (a : ℝ) : Prop :=
  ∀ s t : ℝ, |μ.real ({ω | s < X ω} ∩ {ω | t < Y ω}) - μ.real {ω | s < X ω} * μ.real {ω | t < Y ω}| ≤ a

/-- The events of `m` and the upper level sets of `Y` have dependence at most `a`. -/
def LevelMixingLE (μ : Measure Ω) (m : MeasurableSpace Ω) (Y : Ω → ℝ) (a : ℝ) : Prop :=
  ∀ A, MeasurableSet[m] A → ∀ t : ℝ, |μ.real (A ∩ {ω | t < Y ω}) - μ.real A * μ.real {ω | t < Y ω}| ≤ a

theorem AlphaMixingLE.levelMixingLE {m₁ m₂ : MeasurableSpace Ω} {a : ℝ}
    (h : AlphaMixingLE μ m₁ m₂ a) {Y : Ω → ℝ} (hY : Measurable[m₂] Y) : LevelMixingLE μ m₁ Y a :=
  fun A hA _ => h A _ hA (hY measurableSet_Ioi)

section Level

variable [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {a : ℝ}

theorem TailMixingLE.nonneg (h : TailMixingLE μ X Y a) : 0 ≤ a := (abs_nonneg _).trans (h 0 0)

theorem LevelMixingLE.nonneg (h : LevelMixingLE μ m Y a) : 0 ≤ a :=
  (abs_nonneg _).trans (h ∅ (@MeasurableSet.empty _ m) 0)

theorem LevelMixingLE.mono (h : LevelMixingLE μ m Y a) {m' : MeasurableSpace Ω} (hm : m' ≤ m) {b : ℝ}
    (hab : a ≤ b) : LevelMixingLE μ m' Y b := fun A hA t => (h A (hm A hA) t).trans hab

theorem LevelMixingLE.tailMixingLE (h : LevelMixingLE μ m Y a) (hX : Measurable[m] X) :
    TailMixingLE μ X Y a := fun _ t => h _ (hX measurableSet_Ioi) t

/-- The dependence with the lower level sets is the same. -/
theorem abs_measureReal_inter_lt_sub_le (hY : Measurable Y) {A : Set Ω} (hA : MeasurableSet A)
    (h : ∀ t : ℝ, |μ.real (A ∩ {ω | t < Y ω}) - μ.real A * μ.real {ω | t < Y ω}| ≤ a) (t : ℝ) :
    |μ.real (A ∩ {ω | Y ω < t}) - μ.real A * μ.real {ω | Y ω < t}| ≤ a := by
  have hlt : ∀ s, MeasurableSet {ω | s < Y ω} := fun s => measurableSet_lt measurable_const hY
  -- the sets `{t ≤ Y}` are limits of upper level sets
  have hmono : Antitone fun n : ℕ => {ω | t - 1 / ((n : ℝ) + 1) < Y ω} := fun m n hmn ω hω => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
    simp only [mem_ofPred_eq] at hω ⊢; linarith
  have hint : ⋂ n : ℕ, {ω | t - 1 / ((n : ℝ) + 1) < Y ω} = {ω | t ≤ Y ω} := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun h => ?_, fun h n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t - 0)) :=
        tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
      rw [sub_zero] at h1
      exact le_of_tendsto' h1 fun n => (h n).le
    · have : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      linarith
  have lim : ∀ B, MeasurableSet B → Tendsto (fun n : ℕ => μ.real (B ∩ {ω | t - 1 / ((n : ℝ) + 1) < Y ω})) atTop
      (𝓝 (μ.real (B ∩ {ω | t ≤ Y ω}))) := fun B hB => by
    refine (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ?_
    rw [← hint, inter_iInter]
    exact tendsto_measure_iInter_atTop (fun n => (hB.inter (hlt (t - 1 / ((n : ℝ) + 1)))).nullMeasurableSet)
      (fun m n hmn => inter_subset_inter_right _ (hmono hmn)) ⟨0, measure_ne_top _ _⟩
  have l1 := lim A hA
  have l2 := lim univ .univ
  simp only [univ_inter] at l2
  have h1 : |μ.real (A ∩ {ω | t ≤ Y ω}) - μ.real A * μ.real {ω | t ≤ Y ω}| ≤ a :=
    le_of_tendsto' (l1.sub (l2.const_mul _)).abs fun n => h _
  have hle : MeasurableSet {ω | t ≤ Y ω} := measurableSet_le measurable_const hY
  have e : {ω | Y ω < t} = {ω | t ≤ Y ω}ᶜ := by ext; simp
  have e1 : μ.real (A ∩ {ω | Y ω < t}) = μ.real A - μ.real (A ∩ {ω | t ≤ Y ω}) := by
    rw [e, ← sdiff_eq, ← measureReal_inter_add_sdiff (μ := μ) (s := A) hle]; ring
  have e2 : μ.real {ω | Y ω < t} = 1 - μ.real {ω | t ≤ Y ω} := by rw [e, probReal_compl_eq_one_sub hle]
  rw [e1, e2]
  rw [abs_sub_comm] at h1
  convert h1 using 2; ring

theorem TailMixingLE.symm (h : TailMixingLE μ X Y a) : TailMixingLE μ Y X a := fun s t => by
  rw [inter_comm, mul_comm]; exact h t s

theorem TailMixingLE.neg_right (h : TailMixingLE μ X Y a) (hX : Measurable X) (hY : Measurable Y) :
    TailMixingLE μ X (fun ω => -Y ω) a := fun s t => by
  have := abs_measureReal_inter_lt_sub_le hY (measurableSet_lt measurable_const hX) (h s) (-t)
  simpa only [lt_neg (a := t)] using this

theorem TailMixingLE.neg_left (h : TailMixingLE μ X Y a) (hX : Measurable X) (hY : Measurable Y) :
    TailMixingLE μ (fun ω => -X ω) Y a := (h.symm.neg_right hY hX).symm

theorem LevelMixingLE.neg (h : LevelMixingLE μ m Y a) (hm : m ≤ mΩ) (hY : Measurable Y) :
    LevelMixingLE μ m (fun ω => -Y ω) a := fun A hA t => by
  have := abs_measureReal_inter_lt_sub_le hY (hm A hA) (h A hA) (-t)
  simpa only [lt_neg (a := t)] using this

theorem LevelMixingLE.sub_const (h : LevelMixingLE μ m Y a) (c : ℝ) :
    LevelMixingLE μ m (fun ω => Y ω - c) a := fun A hA t => by
  simpa only [lt_sub_iff_add_lt] using h A hA (t + c)

/-- Clipping does not increase the dependence. -/
theorem LevelMixingLE.clip (h : LevelMixingLE μ m Y a) (b c : ℝ) :
    LevelMixingLE μ m (fun ω => max b (min c (Y ω))) a := fun A hA t => by
  by_cases h1 : t < b
  · simpa [h1] using h.nonneg
  by_cases h2 : t < c
  · simpa [h1, h2] using h A hA t
  · simpa [h1, h2] using h.nonneg

end Level

/-! ### The inequality for nonnegative variables -/

section Nonneg

variable [IsProbabilityMeasure μ]

/-- The dependence of the level sets at `s` and `t`, as an extended nonnegative number. -/
noncomputable def tailDependence (μ : Measure Ω) (X Y : Ω → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |μ.real ({ω | s < X ω} ∩ {ω | t < Y ω}) - μ.real {ω | s < X ω} * μ.real {ω | t < Y ω}|

theorem measurable_measure_lt {Z : Ω → ℝ} (hZ : Measurable Z) : Measurable fun s : ℝ => μ {ω | s < Z ω} := by
  have h : MeasurableSet {q : ℝ × Ω | q.1 < Z q.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  exact measurable_measure_prodMk_left h

theorem measurable_measure_lt_inter {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable fun p : ℝ × ℝ => μ ({ω | p.1 < X ω} ∩ {ω | p.2 < Y ω}) := by
  have h1 : MeasurableSet {q : (ℝ × ℝ) × Ω | q.1.1 < X q.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h2 : MeasurableSet {q : (ℝ × ℝ) × Ω | q.1.2 < Y q.2} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h : MeasurableSet {q : (ℝ × ℝ) × Ω | q.1.1 < X q.2 ∧ q.1.2 < Y q.2} := h1.inter h2
  exact measurable_measure_prodMk_left h

theorem measurable_tailDependence {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) :
    Measurable (Function.uncurry (tailDependence μ X Y)) := by
  have h1 := measurable_measure_lt_inter (μ := μ) hX hY
  have h3 := measurable_measure_lt (μ := μ) hX
  have h4 := measurable_measure_lt (μ := μ) hY
  unfold tailDependence Function.uncurry
  have h5 := (h1.ennreal_toReal.sub ((h3.comp measurable_fst).ennreal_toReal.mul
    (h4.comp measurable_snd).ennreal_toReal)).norm.ennreal_ofReal
  exact h5

theorem measure_inter_le_add_tailDependence (X Y : Ω → ℝ) (s t : ℝ) :
    μ ({ω | s < X ω} ∩ {ω | t < Y ω}) ≤ μ {ω | s < X ω} * μ {ω | t < Y ω} + tailDependence μ X Y s t := by
  rw [tailDependence]
  generalize {ω | s < X ω} = A
  generalize {ω | t < Y ω} = B
  rw [← ofReal_measureReal (μ := μ) (s := A ∩ B), ← ofReal_measureReal (μ := μ) (s := A),
    ← ofReal_measureReal (μ := μ) (s := B), ← ENNReal.ofReal_mul measureReal_nonneg,
    ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (μ.real (A ∩ B) - μ.real A * μ.real B)])

theorem measure_mul_le_add_tailDependence (X Y : Ω → ℝ) (s t : ℝ) :
    μ {ω | s < X ω} * μ {ω | t < Y ω} ≤ μ ({ω | s < X ω} ∩ {ω | t < Y ω}) + tailDependence μ X Y s t := by
  rw [tailDependence]
  generalize {ω | s < X ω} = A
  generalize {ω | t < Y ω} = B
  rw [← ofReal_measureReal (μ := μ) (s := A ∩ B), ← ofReal_measureReal (μ := μ) (s := A),
    ← ofReal_measureReal (μ := μ) (s := B), ← ENNReal.ofReal_mul measureReal_nonneg,
    ← ENNReal.ofReal_add measureReal_nonneg (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by linarith [neg_abs_le (μ.real (A ∩ B) - μ.real A * μ.real B)])

theorem lintegral_lintegral_le_add {F G D : ℝ → ℝ → ℝ≥0∞} (hD : Measurable (Function.uncurry D))
    (h : ∀ s t, F s t ≤ G s t + D s t) : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), F s t ≤
      (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), G s t) + (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), D s t) := by
  have hD2 : Measurable fun s => ∫⁻ t in Ioi (0 : ℝ), D s t := hD.lintegral_prod_right
  rw [← lintegral_add_right _ hD2]
  refine lintegral_mono fun s => ?_
  have hD1 : Measurable (D s) := hD.comp measurable_prodMk_left
  rw [← lintegral_add_right _ hD1]
  exact lintegral_mono fun t => h s t

theorem lintegral_lintegral_add_le {D₁ D₂ D₃ D₄ M : ℝ → ℝ → ℝ≥0∞} (h2 : Measurable (Function.uncurry D₂))
    (h3 : Measurable (Function.uncurry D₃)) (h4 : Measurable (Function.uncurry D₄))
    (h : ∀ s t, 0 < s → 0 < t → D₁ s t + D₂ s t + D₃ s t + D₄ s t ≤ 2 * M s t) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), D₁ s t) + (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), D₂ s t) +
        (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), D₃ s t) + (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), D₄ s t) ≤
      2 * ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), M s t := by
  have m1 : ∀ {D : ℝ → ℝ → ℝ≥0∞}, Measurable (Function.uncurry D) →
      Measurable fun s => ∫⁻ t in Ioi (0 : ℝ), D s t := fun h => h.lintegral_prod_right
  have m2 : ∀ {D : ℝ → ℝ → ℝ≥0∞}, Measurable (Function.uncurry D) → ∀ s, Measurable (D s) :=
    fun h s => h.comp measurable_prodMk_left
  rw [← lintegral_add_right _ (m1 h2), ← lintegral_add_right _ (m1 h3), ← lintegral_add_right _ (m1 h4),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  rw [← lintegral_add_right _ (m2 h2 s), ← lintegral_add_right _ (m2 h3 s), ← lintegral_add_right _ (m2 h4 s),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact setLIntegral_mono' measurableSet_Ioi fun t ht => h s t hs ht

theorem ofReal_abs_covariance_le_of_nonneg {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω) (hXi : Integrable X μ) (hYi : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    ENNReal.ofReal |∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ| ≤
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), tailDependence μ X Y s t := by
  have hs : ∀ {Z : Ω → ℝ} {s : ℝ}, 0 < s → {ω | ENNReal.ofReal s < ENNReal.ofReal (Z ω)} = {ω | s < Z ω} :=
    fun {Z s} h => by ext ω; exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg h.le
  have eX : ENNReal.ofReal (∫ ω, X ω ∂μ) = ∫⁻ s in Ioi (0 : ℝ), μ {ω | s < X ω} := by
    rw [ofReal_integral_eq_lintegral_ofReal hXi (.of_forall hX0), lintegral_eq_lintegral_tail (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s h => by rw [hs h]
  have eY : ENNReal.ofReal (∫ ω, Y ω ∂μ) = ∫⁻ s in Ioi (0 : ℝ), μ {ω | s < Y ω} := by
    rw [ofReal_integral_eq_lintegral_ofReal hYi (.of_forall hY0), lintegral_eq_lintegral_tail (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s h => by rw [hs h]
  have eXY : ENNReal.ofReal (∫ ω, X ω * Y ω ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), μ ({ω | s < X ω} ∩ {ω | t < Y ω}) := by
    rw [ofReal_integral_eq_lintegral_ofReal hXY (.of_forall fun ω => mul_nonneg (hX0 ω) (hY0 ω))]
    simp_rw [ENNReal.ofReal_mul (hX0 _)]
    rw [lintegral_mul_eq_lintegral_tail (by fun_prop) (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s h =>
      setLIntegral_congr_fun measurableSet_Ioi fun t h' => by rw [hs h, hs h']
  have hmX := measurable_measure_lt (μ := μ) hX
  have hmY := measurable_measure_lt (μ := μ) hY
  have eP : ENNReal.ofReal ((∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), μ {ω | s < X ω} * μ {ω | t < Y ω} := by
    rw [ENNReal.ofReal_mul (integral_nonneg hX0), eX, eY, ← lintegral_mul_const _ hmX]
    exact lintegral_congr fun s => (lintegral_const_mul _ hmY).symm
  have hD := measurable_tailDependence (μ := μ) hX hY
  have q1 : ENNReal.ofReal (∫ ω, X ω * Y ω ∂μ) ≤ ENNReal.ofReal ((∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ) +
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), tailDependence μ X Y s t := by
    rw [eXY, eP]; exact lintegral_lintegral_le_add hD (measure_inter_le_add_tailDependence X Y)
  have q2 : ENNReal.ofReal ((∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ) ≤ ENNReal.ofReal (∫ ω, X ω * Y ω ∂μ) +
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), tailDependence μ X Y s t := by
    rw [eXY, eP]; exact lintegral_lintegral_le_add hD (measure_mul_le_add_tailDependence X Y)
  have n1 : 0 ≤ ∫ ω, X ω * Y ω ∂μ := integral_nonneg fun ω => mul_nonneg (hX0 ω) (hY0 ω)
  have n2 : 0 ≤ (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := mul_nonneg (integral_nonneg hX0) (integral_nonneg hY0)
  rcases abs_cases (∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ) with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h, ENNReal.ofReal_sub _ n2, tsub_le_iff_left]; exact q1
  · rw [h, neg_sub, ENNReal.ofReal_sub _ n1, tsub_le_iff_left]; exact q2

end Nonneg

/-! ### Rio's inequality -/

section Rio

variable [IsProbabilityMeasure μ]

/-- The sum over the four combinations of signs. -/
theorem sum_tailDependence_le {X Y : Ω → ℝ} {a : ℝ} (h : TailMixingLE μ X Y a) (hX : Measurable X) (hY : Measurable Y)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    tailDependence μ (fun ω => max (X ω) 0) (fun ω => max (Y ω) 0) s t +
      tailDependence μ (fun ω => max (X ω) 0) (fun ω => max (-Y ω) 0) s t +
      tailDependence μ (fun ω => max (-X ω) 0) (fun ω => max (Y ω) 0) s t +
      tailDependence μ (fun ω => max (-X ω) 0) (fun ω => max (-Y ω) 0) s t ≤
    2 * min (ENNReal.ofReal (2 * a))
      (min (μ {ω | ENNReal.ofReal s < ‖X ω‖ₑ}) (μ {ω | ENNReal.ofReal t < ‖Y ω‖ₑ})) := by
  let P : (Ω → ℝ) → Ω → ℝ := fun Z ω => max (Z ω) 0
  let N : (Ω → ℝ) → Ω → ℝ := fun Z ω => max (-Z ω) 0
  change tailDependence μ (P X) (P Y) s t + tailDependence μ (P X) (N Y) s t + tailDependence μ (N X) (P Y) s t +
    tailDependence μ (N X) (N Y) s t ≤ _
  have sP : ∀ (Z : Ω → ℝ) {r : ℝ}, 0 < r → {ω | r < P Z ω} = {ω | r < Z ω} := fun Z r hr => by
    ext ω; simp [P, hr.not_gt]
  have sN : ∀ (Z : Ω → ℝ) {r : ℝ}, 0 < r → {ω | r < N Z ω} = {ω | r < -Z ω} := fun Z r hr => by
    ext ω; simp only [N, mem_ofPred_eq, lt_max_iff, hr.not_gt, or_false]
  have sA : ∀ (Z : Ω → ℝ) {r : ℝ}, Measurable Z → 0 < r →
      (μ {ω | ENNReal.ofReal r < ‖Z ω‖ₑ}).toReal = μ.real {ω | r < Z ω} + μ.real {ω | r < -Z ω} := fun Z r hZ hr => by
    rw [← measureReal_union (s₂ := {ω | r < -Z ω}) _ (measurableSet_lt measurable_const hZ.neg)]
    · rw [Measure.real]; congr 2; ext ω
      simp only [mem_ofPred_eq, mem_union, ← lt_abs]
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le]
    · exact disjoint_left.2 fun ω h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; linarith
  simp only [tailDependence, sP _ hs, sP _ ht, sN _ hs, sN _ ht]
  have k1 := h s t
  have k2 := (h.neg_right hX hY) s t
  have k3 := (h.neg_left hX hY) s t
  have k4 := ((h.neg_left hX hY).neg_right hX.neg hY) s t
  have b : ∀ {A B : Set Ω}, |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ μ.real A ∧
      |μ.real (A ∩ B) - μ.real A * μ.real B| ≤ μ.real B := fun {A B} => by
    have u1 : μ.real (A ∩ B) ≤ μ.real A := measureReal_mono inter_subset_left
    have u2 : μ.real (A ∩ B) ≤ μ.real B := measureReal_mono inter_subset_right
    have u3 : μ.real A * μ.real B ≤ μ.real A := mul_le_of_le_one_right measureReal_nonneg measureReal_le_one
    have u4 : μ.real A * μ.real B ≤ μ.real B := mul_le_of_le_one_left measureReal_nonneg measureReal_le_one
    have u5 : 0 ≤ μ.real (A ∩ B) := measureReal_nonneg
    have u6 : 0 ≤ μ.real A * μ.real B := by positivity
    constructor <;> exact abs_le.2 ⟨by linarith, by linarith⟩
  have hX1 := sA X hX hs
  have hY1 := sA Y hY ht
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
  rw [mul_min, mul_min, ← ENNReal.ofReal_toReal (measure_ne_top μ {ω | ENNReal.ofReal s < ‖X ω‖ₑ}),
    ← ENNReal.ofReal_toReal (measure_ne_top μ {ω | ENNReal.ofReal t < ‖Y ω‖ₑ}), hX1, hY1,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul zero_le_two]
  refine le_min (ENNReal.ofReal_le_ofReal ?_) (le_min (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal ?_))
  · linarith
  · linarith [(b (A := {ω | s < X ω}) (B := {ω | t < Y ω})).1, (b (A := {ω | s < X ω}) (B := {ω | t < -Y ω})).1,
      (b (A := {ω | s < -X ω}) (B := {ω | t < Y ω})).1, (b (A := {ω | s < -X ω}) (B := {ω | t < -Y ω})).1]
  · linarith [(b (A := {ω | s < X ω}) (B := {ω | t < Y ω})).2, (b (A := {ω | s < X ω}) (B := {ω | t < -Y ω})).2,
      (b (A := {ω | s < -X ω}) (B := {ω | t < Y ω})).2, (b (A := {ω | s < -X ω}) (B := {ω | t < -Y ω})).2]

/-- **Rio's covariance inequality** (Rio 2017, Theorem 1.1(a)). -/
theorem TailMixingLE.ofReal_abs_covariance_le {X Y : Ω → ℝ} {a : ℝ} (h : TailMixingLE μ X Y a)
    (hX : Measurable X) (hY : Measurable Y) (hXi : Integrable X μ) (hYi : Integrable Y μ)
    (hXY : Integrable (fun ω => X ω * Y ω) μ) :
    ENNReal.ofReal |∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ| ≤
      2 * ∫⁻ u in Ioo 0 (2 * a), normQuantile μ X u * normQuantile μ Y u := by
  have ha := h.nonneg
  let P : (Ω → ℝ) → Ω → ℝ := fun Z ω => max (Z ω) 0
  let N : (Ω → ℝ) → Ω → ℝ := fun Z ω => max (-Z ω) 0
  have hPm : ∀ {Z}, Measurable Z → Measurable (P Z) := fun hZ => hZ.max measurable_const
  have hNm : ∀ {Z}, Measurable Z → Measurable (N Z) := fun hZ => hZ.neg.max measurable_const
  have hPi : ∀ {Z}, Integrable Z μ → Integrable (P Z) μ := fun hZ => hZ.pos_part
  have hNi : ∀ {Z}, Integrable Z μ → Integrable (N Z) μ := fun hZ => hZ.neg_part
  have hP0 : ∀ {Z ω}, 0 ≤ P Z ω := le_max_right _ _
  have hN0 : ∀ {Z ω}, 0 ≤ N Z ω := le_max_right _ _
  have hdec : ∀ Z ω, Z ω = P Z ω - N Z ω := fun Z ω => (max_zero_sub_max_neg_zero_eq_self (Z ω)).symm
  have hPle : ∀ Z ω, |P Z ω| ≤ |Z ω| := fun Z ω => by
    rw [abs_of_nonneg hP0]; exact max_le (le_abs_self _) (abs_nonneg _)
  have hNle : ∀ Z ω, |N Z ω| ≤ |Z ω| := fun Z ω => by
    rw [abs_of_nonneg hN0]; exact max_le (neg_le_abs _) (abs_nonneg _)
  have hprod : ∀ {U V : Ω → ℝ}, Measurable U → Measurable V → (∀ ω, |U ω| ≤ |X ω|) → (∀ ω, |V ω| ≤ |Y ω|) →
      Integrable (fun ω => U ω * V ω) μ := fun hU hV h1 h2 =>
    hXY.mono (hU.mul hV).aestronglyMeasurable (.of_forall fun ω => by
      simp only [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (h1 ω) (h2 ω) (abs_nonneg _) (abs_nonneg _))
  have i1 := hprod (hPm hX) (hPm hY) (hPle X) (hPle Y)
  have i2 := hprod (hPm hX) (hNm hY) (hPle X) (hNle Y)
  have i3 := hprod (hNm hX) (hPm hY) (hNle X) (hPle Y)
  have i4 := hprod (hNm hX) (hNm hY) (hNle X) (hNle Y)
  let C : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun U V => ∫ ω, U ω * V ω ∂μ - (∫ ω, U ω ∂μ) * ∫ ω, V ω ∂μ
  have e : ∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ =
      C (P X) (P Y) - C (P X) (N Y) - C (N X) (P Y) + C (N X) (N Y) := by
    have e1 : ∫ ω, X ω * Y ω ∂μ = ∫ ω, P X ω * P Y ω ∂μ - ∫ ω, P X ω * N Y ω ∂μ -
        ∫ ω, N X ω * P Y ω ∂μ + ∫ ω, N X ω * N Y ω ∂μ := by
      have i12 : Integrable (fun ω => P X ω * P Y ω - P X ω * N Y ω) μ := i1.sub i2
      have i123 : Integrable (fun ω => P X ω * P Y ω - P X ω * N Y ω - N X ω * P Y ω) μ := i12.sub i3
      rw [← integral_sub i1 i2, ← integral_sub i12 i3, ← integral_add i123 i4]
      refine integral_congr_ae (.of_forall fun ω => ?_)
      beta_reduce
      linear_combination (hdec X ω) * Y ω + (P X ω - N X ω) * hdec Y ω
    have e2 : ∫ ω, X ω ∂μ = ∫ ω, P X ω ∂μ - ∫ ω, N X ω ∂μ := by
      rw [← integral_sub (hPi hXi) (hNi hXi)]; exact integral_congr_ae (.of_forall fun ω => hdec X ω)
    have e3 : ∫ ω, Y ω ∂μ = ∫ ω, P Y ω ∂μ - ∫ ω, N Y ω ∂μ := by
      rw [← integral_sub (hPi hYi) (hNi hYi)]; exact integral_congr_ae (.of_forall fun ω => hdec Y ω)
    simp only [C]
    rw [e1, e2, e3]; ring
  have habs : ENNReal.ofReal |∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ| ≤
      ENNReal.ofReal |C (P X) (P Y)| + ENNReal.ofReal |C (P X) (N Y)| + ENNReal.ofReal |C (N X) (P Y)| +
        ENNReal.ofReal |C (N X) (N Y)| := by
    rw [e, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (by positivity) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans ?_)
    gcongr
    refine (abs_sub _ _).trans ?_
    gcongr
    exact abs_sub _ _
  refine habs.trans ?_
  refine (add_le_add (add_le_add (add_le_add
    (ofReal_abs_covariance_le_of_nonneg (hPm hX) (hPm hY) (fun _ => hP0) (fun _ => hP0) (hPi hXi) (hPi hYi) i1)
    (ofReal_abs_covariance_le_of_nonneg (hPm hX) (hNm hY) (fun _ => hP0) (fun _ => hN0) (hPi hXi) (hNi hYi) i2))
    (ofReal_abs_covariance_le_of_nonneg (hNm hX) (hPm hY) (fun _ => hN0) (fun _ => hP0) (hNi hXi) (hPi hYi) i3))
    (ofReal_abs_covariance_le_of_nonneg (hNm hX) (hNm hY) (fun _ => hN0) (fun _ => hN0) (hNi hXi) (hNi hYi) i4)).trans ?_
  rw [lintegral_tailQuantile_mul_eq]
  exact lintegral_lintegral_add_le (measurable_tailDependence (hPm hX) (hNm hY)) (measurable_tailDependence (hNm hX) (hPm hY))
    (measurable_tailDependence (hNm hX) (hNm hY)) fun s t hs ht => sum_tailDependence_le h hX hY hs ht


end Rio

/-! ### Conditional expectations -/

section CondExp

variable [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Weighted integrals of the norm of a conditional expectation. -/
theorem lintegral_mul_enorm_condExp_le (hm : m ≤ mΩ) {φ : Ω → ℝ≥0∞} (hφ : Measurable[m] φ)
    {Y : Ω → E} (hY : Integrable Y μ) :
    ∫⁻ ω, φ ω * ‖(μ[Y | m]) ω‖ₑ ∂μ ≤ ∫⁻ ω, φ ω * ‖Y ω‖ₑ ∂μ := by
  -- both sides are integrals over the trimmed measure of `φ` against set functions on `m`
  have h1 : ∀ A, MeasurableSet[m] A → ∫⁻ ω in A, ‖(μ[Y | m]) ω‖ₑ ∂μ ≤ ∫⁻ ω in A, ‖Y ω‖ₑ ∂μ := fun A hA => by
    have h2 : ∀ᵐ ω ∂μ, ‖(μ[Y | m]) ω‖ₑ ≤ ENNReal.ofReal ((μ[fun ω => ‖Y ω‖ | m]) ω) := by
      filter_upwards [norm_condExp_le (m := m) (μ := μ) Y] with ω hω
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hω
    refine (lintegral_mono_ae (ae_restrict_of_ae h2)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
      (ae_restrict_of_ae (condExp_nonneg (.of_forall fun ω => norm_nonneg _))), setIntegral_condExp hm hY.norm hA,
      ofReal_integral_eq_lintegral_ofReal hY.norm.integrableOn (.of_forall fun ω => norm_nonneg _)]
    exact lintegral_mono fun ω => (ofReal_norm _).le
  have h3 : ∀ {g : Ω → ℝ≥0∞}, AEMeasurable g μ → ∫⁻ ω, φ ω * g ω ∂μ = ∫⁻ ω, φ ω ∂((μ.withDensity g).trim hm) := by
    intro g hg
    rw [lintegral_trim hm hφ, lintegral_withDensity_eq_lintegral_mul₀ hg (hφ.mono hm le_rfl).aemeasurable]
    simp only [Pi.mul_apply, mul_comm]
  rw [h3 integrable_condExp.aestronglyMeasurable.eNorm, h3 hY.aestronglyMeasurable.eNorm]
  refine lintegral_mono' (Measure.le_iff.2 fun A hA => ?_) le_rfl
  rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, withDensity_apply _ (hm A hA),
    withDensity_apply _ (hm A hA)]
  exact h1 A hA

/-- **Conditional expectations have smaller quantile functions**, in the integrated sense and with
nonincreasing weights. -/
theorem lintegral_normQuantile_condExp_mul_le (hm : m ≤ mΩ) {Y : Ω → E} (hY : Integrable Y μ)
    {w : ℝ → ℝ≥0∞} (hw : Antitone w) (a : ℝ) :
    ∫⁻ u in Ioo 0 a, normQuantile μ (μ[Y | m]) u * w u ≤ ∫⁻ u in Ioo 0 a, normQuantile μ Y u * w u := by
  refine lintegral_mul_le_of_forall_lintegral_le (by fun_prop) (by fun_prop) (fun b => ?_) hw a
  have hF : Measurable[m] fun ω => ‖(μ[Y | m]) ω‖ₑ := stronglyMeasurable_condExp.eNorm
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_lintegral_tailQuantile_eq (μ := μ) (hF.mono hm le_rfl) b
  rw [normQuantile, h4]
  refine (lintegral_mul_enorm_condExp_le hm (h1.comp hF) hY).trans ?_
  have hhm : Measurable fun ω => h ‖(μ[Y | m]) ω‖ₑ := (h1.comp hF).mono hm le_rfl
  have hle : μ.withDensity (fun ω => h ‖(μ[Y | m]) ω‖ₑ) ≤ μ := by
    conv_rhs => rw [← withDensity_one (μ := μ)]
    exact withDensity_mono (.of_forall fun ω => h2 _)
  have : IsFiniteMeasure (μ.withDensity fun ω => h ‖(μ[Y | m]) ω‖ₑ) :=
    isFiniteMeasure_withDensity (h3.trans_lt ENNReal.ofReal_lt_top).ne
  have h5 := lintegral_le_tailQuantile hle (a := b) (by simpa using h3) hY.aestronglyMeasurable.eNorm
  rwa [lintegral_withDensity_eq_lintegral_mul₀ hhm.aemeasurable hY.aestronglyMeasurable.eNorm] at h5

/-- **Rio's inequality for conditional expectations.** No condition on the product `f Y` is needed. -/
theorem LevelMixingLE.lintegral_mul_condExp_sub_le {Y : Ω → ℝ} {a : ℝ} (h : LevelMixingLE μ m Y a) (hm : m ≤ mΩ)
    (hY : Measurable Y) (hYi : Integrable Y μ) {f : Ω → ℝ≥0∞} (hf : Measurable[m] f) :
    ∫⁻ ω, f ω * ‖(μ[Y | m]) ω - ∫ ω, Y ω ∂μ‖ₑ ∂μ ≤
      2 * ∫⁻ u in Ioo 0 (2 * a), tailQuantile μ f u * normQuantile μ Y u := by
  -- it suffices to bound the truncations of `f`
  have hfm := hf.mono hm le_rfl
  have hsup : ∀ ω, f ω * ‖(μ[Y | m]) ω - ∫ ω, Y ω ∂μ‖ₑ =
      ⨆ n : ℕ, min (f ω) n * ‖(μ[Y | m]) ω - ∫ ω, Y ω ∂μ‖ₑ := fun ω => by
    rw [← ENNReal.iSup_mul]
    congr 1
    have h1 : ⨆ n : ℕ, min (f ω) (n : ℝ≥0∞) = min (f ω) (⨆ n : ℕ, (n : ℝ≥0∞)) := (inf_iSup_eq _ _).symm
    rw [h1, ENNReal.iSup_natCast, min_top_right]
  simp_rw [hsup]
  have hem : Measurable fun ω => ‖(μ[Y | m]) ω - ∫ ω, Y ω ∂μ‖ₑ :=
    ((stronglyMeasurable_condExp.mono hm).measurable.sub_const _).eNorm
  have hmon : Monotone fun (n : ℕ) ω => min (f ω) n * ‖(μ[Y | m]) ω - ∫ ω, Y ω ∂μ‖ₑ := fun i j hij ω =>
    mul_le_mul_left (min_le_min_left _ (by exact_mod_cast hij)) _
  rw [lintegral_iSup (f := fun (n : ℕ) ω => min (f ω) n * ‖(μ[Y | m]) ω - ∫ ω, Y ω ∂μ‖ₑ)
    (fun n => (hfm.min measurable_const).mul hem) hmon]
  refine iSup_le fun n => ?_
  -- choose the sign of the conditional expectation
  let e : Ω → ℝ := fun ω => (μ[Y | m]) ω - ∫ ω, Y ω ∂μ
  have he : Measurable[m] e := stronglyMeasurable_condExp.measurable.sub_const _
  let g : Ω → ℝ := fun ω => (min (f ω) n).toReal
  have hg : Measurable[m] g := (hf.min measurable_const).ennreal_toReal
  have hgn : ∀ ω, min (f ω) (n : ℝ≥0∞) = ENNReal.ofReal (g ω) := fun ω =>
    (ENNReal.ofReal_toReal ((min_le_right _ _).trans_lt (ENNReal.natCast_lt_top n)).ne).symm
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => ENNReal.toReal_nonneg
  have hgb : ∀ ω, g ω ≤ n := fun ω => by
    have := ENNReal.toReal_mono (ENNReal.natCast_ne_top n) (min_le_right (f ω) n)
    simpa using this
  let X : Ω → ℝ := fun ω => if 0 ≤ e ω then g ω else -g ω
  have hX : Measurable[m] X := Measurable.ite (measurableSet_le measurable_const he) hg hg.neg
  have hXabs : ∀ ω, |X ω| = g ω := fun ω => by
    simp only [X]; split_ifs <;> simp [abs_of_nonneg (hg0 ω)]
  have hXe : ∀ ω, X ω * e ω = g ω * |e ω| := fun ω => by
    simp only [X]; split_ifs with h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.1 h0)]; ring
  have hXm := hX.mono hm le_rfl
  have hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ n := .of_forall fun ω => by rw [Real.norm_eq_abs, hXabs]; exact hgb ω
  have hXi : Integrable X μ := .of_bound hXm.aestronglyMeasurable n hXb
  have hXY : Integrable (fun ω => X ω * Y ω) μ := hYi.bdd_mul hXm.aestronglyMeasurable hXb
  have hXc : Integrable (fun ω => X ω * (μ[Y | m]) ω) μ := integrable_condExp.bdd_mul hXm.aestronglyMeasurable hXb
  have e1 : ∫ ω, X ω * Y ω ∂μ = ∫ ω, X ω * (μ[Y | m]) ω ∂μ := by
    rw [← integral_condExp hm (f := fun ω => X ω * Y ω)]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hXY hYi)
  have e2 : ∫ ω, X ω * Y ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ = ∫ ω, g ω * |e ω| ∂μ := by
    rw [e1, ← integral_mul_const, ← integral_sub hXc (hXi.mul_const _)]
    exact integral_congr_ae (.of_forall fun ω => by simp only [← mul_sub]; exact hXe ω)
  have key := (h.tailMixingLE hX).ofReal_abs_covariance_le hXm hY hXi hYi hXY
  have hq : ∀ u, normQuantile μ X u ≤ tailQuantile μ f u := fun u =>
    tailQuantile_mono_ae (.of_forall fun ω => by
      simp only [Real.eNorm_eq_ofReal_abs, hXabs, ← hgn]; exact min_le_left _ _) u
  refine le_trans (le_of_eq ?_) (key.trans (by gcongr with u; exact hq u))
  rw [e2, abs_of_nonneg (integral_nonneg fun ω => mul_nonneg (hg0 ω) (abs_nonneg _)),
    ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun ω => mul_nonneg (hg0 ω) (abs_nonneg _))]
  · refine lintegral_congr fun ω => ?_
    rw [hgn, ENNReal.ofReal_mul (hg0 ω), Real.eNorm_eq_ofReal_abs]
  · have : Integrable (fun ω => X ω * e ω) μ := by
      simp only [e, mul_sub]; exact hXc.sub (hXi.mul_const _)
    simpa only [hXe] using this

end CondExp

end StrongMixing
