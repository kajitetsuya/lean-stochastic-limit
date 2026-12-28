/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Calculus of convergence in measure along an arbitrary filter

Small lemmas on `MeasureTheory.TendstoInMeasure` that are used throughout the library. Mathlib's
dominated convergence theorem in measure passes to almost surely convergent subsequences, so it
needs a countably generated filter. The versions here are proved directly and hold for every
filter.

## Main statements

* `TendstoInMeasure.add`, `TendstoInMeasure.sub`, `TendstoInMeasure.finsetSum`: sums.
* `TendstoInMeasure.lipschitz_comp`: composition with a map that is Lipschitz on a set that
  contains the values.
* `tendstoInMeasure_zero_of_le`: domination.
* `tendsto_integral_norm_mul_norm_of_tendstoInMeasure`: dominated convergence for uniformly
  bounded functions against an integrable weight.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

variable {ι Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {l : Filter ι}
  [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- If `‖f n - f' n‖` is eventually controlled by `g n`, and `g n → 0` in measure, then
`f n - f' n → 0` in measure. -/
theorem tendstoInMeasure_of_norm_sub_le {f : ι → Ω → E} {f' : Ω → E} {g : ι → Ω → ℝ}
    (hg : TendstoInMeasure μ g l 0) (h : ∀ᶠ n in l, ∀ᵐ ω ∂μ, ‖f n ω - f' ω‖ ≤ g n ω) :
    TendstoInMeasure μ f l f' := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hg ε hε)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h] with n hn
  refine measure_mono_ae ?_
  filter_upwards [hn] with ω hω (h1 : ε ≤ ‖f n ω - f' ω‖)
  change ε ≤ ‖g n ω - (0 : Ω → ℝ) ω‖
  simpa using (h1.trans hω).trans (le_abs_self _)

/-- Domination: if `‖f n‖ ≤ g n` almost everywhere and `g n → 0` in measure, then `f n → 0` in
measure. -/
theorem tendstoInMeasure_zero_of_le {f : ι → Ω → E} {g : ι → Ω → ℝ}
    (hg : TendstoInMeasure μ g l 0) (h : ∀ᶠ n in l, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ g n ω) :
    TendstoInMeasure μ f l 0 :=
  tendstoInMeasure_of_norm_sub_le hg (by simpa using h)

theorem _root_.MeasureTheory.TendstoInMeasure.norm_sub {f : ι → Ω → E} {f' : Ω → E} (hf : TendstoInMeasure μ f l f') :
    TendstoInMeasure μ (fun n ω => ‖f n ω - f' ω‖) l 0 := by
  rw [tendstoInMeasure_iff_norm] at hf ⊢
  simpa using hf

theorem tendstoInMeasure_const (f : Ω → E) : TendstoInMeasure μ (fun _ : ι => f) l f := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp [not_le.2 hε, tendsto_const_nhds]

theorem _root_.MeasureTheory.TendstoInMeasure.add {f g : ι → Ω → E} {f' g' : Ω → E} (hf : TendstoInMeasure μ f l f')
    (hg : TendstoInMeasure μ g l g') :
    TendstoInMeasure μ (fun n ω => f n ω + g n ω) l (fun ω => f' ω + g' ω) := by
  rw [tendstoInMeasure_iff_norm] at hf hg ⊢
  intro ε hε
  have h := (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra hcon
  push Not at hcon
  have : ‖f n ω + g n ω - (f' ω + g' ω)‖ ≤ ‖f n ω - f' ω‖ + ‖g n ω - g' ω‖ := by
    rw [add_sub_add_comm]; exact norm_add_le _ _
  linarith [hcon.1, hcon.2]

theorem _root_.MeasureTheory.TendstoInMeasure.neg {f : ι → Ω → E} {f' : Ω → E} (hf : TendstoInMeasure μ f l f') :
    TendstoInMeasure μ (fun n ω => -f n ω) l (fun ω => -f' ω) :=
  tendstoInMeasure_of_norm_sub_le hf.norm_sub (Eventually.of_forall fun n => ae_of_all _ fun ω => by
    rw [neg_sub_neg, norm_sub_rev])

theorem _root_.MeasureTheory.TendstoInMeasure.sub {f g : ι → Ω → E} {f' g' : Ω → E} (hf : TendstoInMeasure μ f l f')
    (hg : TendstoInMeasure μ g l g') :
    TendstoInMeasure μ (fun n ω => f n ω - g n ω) l (fun ω => f' ω - g' ω) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem _root_.MeasureTheory.TendstoInMeasure.finsetSum {κ : Type*} (s : Finset κ) {f : κ → ι → Ω → E}
    {f' : κ → Ω → E} (hf : ∀ i ∈ s, TendstoInMeasure μ (f i) l (f' i)) :
    TendstoInMeasure μ (fun n ω => ∑ i ∈ s, f i n ω) l (fun ω => ∑ i ∈ s, f' i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInMeasure_const (μ := μ) (l := l) (fun _ : Ω => (0 : E))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Composition with a map that is Lipschitz on a set containing the values (for almost every
point). -/
theorem _root_.MeasureTheory.TendstoInMeasure.lipschitz_comp {f : ι → Ω → E} {f' : Ω → E}
    (hf : TendstoInMeasure μ f l f') {Φ : E → F} {C : ℝ≥0} {s : Set E} (hΦ : LipschitzOnWith C Φ s)
    (hs : ∀ᶠ n in l, ∀ᵐ ω ∂μ, f n ω ∈ s) (hs' : ∀ᵐ ω ∂μ, f' ω ∈ s) :
    TendstoInMeasure μ (fun n ω => Φ (f n ω)) l (fun ω => Φ (f' ω)) := by
  have h1 : TendstoInMeasure μ (fun n ω => (C : ℝ) * ‖f n ω - f' ω‖) l 0 := by
    have h := hf.norm_sub
    rw [tendstoInMeasure_iff_norm] at h ⊢
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h (ε / (C + 1)) (by positivity)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    simp only [Pi.zero_apply, sub_zero, norm_mul, norm_norm, mem_ofPred_eq, NNReal.norm_eq]
      at hω ⊢
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (f n ω - f' ω)]
  refine tendstoInMeasure_of_norm_sub_le h1 ?_
  filter_upwards [hs] with n hn
  filter_upwards [hn, hs'] with ω h2 h3
  simpa [dist_eq_norm] using hΦ.dist_le_mul _ h2 _ h3

theorem _root_.MeasureTheory.TendstoInMeasure.const_mul {f : ι → Ω → ℝ} {f' : Ω → ℝ} (hf : TendstoInMeasure μ f l f')
    (c : ℝ) : TendstoInMeasure μ (fun n ω => c * f n ω) l (fun ω => c * f' ω) :=
  hf.lipschitz_comp (Φ := fun x => c * x) (C := ‖c‖₊) (s := univ)
    (LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul fun x y => by
      simp [Real.dist_eq, ← mul_sub, abs_mul]))
    (by simp) (by simp)

/-- The norm of a function that is a limit in measure of functions with values in the closed ball
of radius `C` is at most `C`, along any nontrivial filter. -/
theorem ae_norm_le_of_tendstoInMeasure [l.NeBot] {f : ι → Ω → E} {f' : Ω → E} {C : ℝ}
    (hf : TendstoInMeasure μ f l f') (hC : ∀ᶠ n in l, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, ‖f' ω‖ ≤ C := by
  rw [tendstoInMeasure_iff_norm] at hf
  have key : ∀ k : ℕ, ∀ᵐ ω ∂μ, ‖f' ω‖ < C + 1 / ((k : ℝ) + 1) := fun k => by
    rw [ae_iff]
    refine le_antisymm (ge_of_tendsto (hf (1 / ((k : ℝ) + 1)) (by positivity)) ?_) zero_le
    filter_upwards [hC] with n hn
    refine measure_mono_ae ?_
    filter_upwards [hn] with ω h1 (h2 : ¬ ‖f' ω‖ < C + 1 / ((k : ℝ) + 1))
    change 1 / ((k : ℝ) + 1) ≤ ‖f n ω - f' ω‖
    have := norm_sub_norm_le (f' ω) (f n ω)
    rw [norm_sub_rev] at this
    linarith [not_lt.1 h2]
  filter_upwards [ae_all_iff.2 key] with ω hω
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  linarith [hω k]

/-- **Dominated convergence in measure, along any filter**: if `f n → 0` in measure, the `f n` are
uniformly bounded, and `Y` is integrable, then `∫ ‖Y‖ ‖f n‖ → 0`. -/
theorem tendsto_integral_norm_mul_norm_of_tendstoInMeasure {Y : Ω → F} (hY : Integrable Y μ)
    {f : ι → Ω → E} (hfm : ∀ᶠ n in l, AEStronglyMeasurable (f n) μ) {C : ℝ}
    (hC : ∀ᶠ n in l, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ C) (hf : TendstoInMeasure μ f l 0) :
    Tendsto (fun n => ∫ ω, ‖Y ω‖ * ‖f n ω‖ ∂μ) l (𝓝 0) := by
  rw [tendstoInMeasure_iff_norm] at hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I := ∫ ω, ‖Y ω‖ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  set δ := ε / (2 * (I + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hfin : ∫⁻ ω, ‖Y ω‖ₑ ∂μ ≠ ∞ := hY.2.ne
  have h1 := tendsto_setLIntegral_zero hfin (hf δ hδ0)
  have h2 : ∀ᶠ n in l, ∫⁻ ω in {ω | δ ≤ ‖f n ω - (0 : Ω → E) ω‖}, ‖Y ω‖ₑ ∂μ <
      ENNReal.ofReal (ε / (2 * (|C| + 1))) :=
    h1.eventually_lt_const (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [h2, hfm, hC] with n hn hm hCn
  have hYf : Integrable (fun ω => ‖Y ω‖ * ‖f n ω‖) μ := by
    refine hY.norm.mul_bdd (c := C) hm.norm ?_
    filter_upwards [hCn] with ω hω using by simpa using hω
  have hnn : 0 ≤ ∫ ω, ‖Y ω‖ * ‖f n ω‖ ∂μ := integral_nonneg fun _ => by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  set s := {ω | δ ≤ ‖f n ω - (0 : Ω → E) ω‖} with hs
  set t := toMeasurable μ s with ht
  have hsm : NullMeasurableSet s μ := by
    have : AEMeasurable (fun ω => ‖f n ω - (0 : Ω → E) ω‖) μ := by simpa using hm.norm.aemeasurable
    exact this.nullMeasurableSet_preimage measurableSet_Ici
  have h3 : ∫ ω in s, ‖Y ω‖ ∂μ < ε / (2 * (|C| + 1)) := by
    rw [integral_norm_eq_lintegral_eNorm hY.1.restrict]
    exact ENNReal.toReal_lt_of_lt_ofReal hn
  have h4 : ∫ ω, ‖Y ω‖ * ‖f n ω‖ ∂μ ≤ ∫ ω, (δ * ‖Y ω‖ + |C| * s.indicator (fun ω => ‖Y ω‖) ω) ∂μ := by
    refine integral_mono_ae hYf ((hY.norm.const_mul δ).add
      ((hY.norm.indicator₀ hsm).const_mul |C|)) ?_
    filter_upwards [hCn] with ω hω
    change ‖Y ω‖ * ‖f n ω‖ ≤ δ * ‖Y ω‖ + |C| * s.indicator (fun ω => ‖Y ω‖) ω
    have hy := norm_nonneg (Y ω)
    by_cases h : ω ∈ s
    · rw [indicator_of_mem h]
      nlinarith [hω.trans (le_abs_self C), mul_nonneg hδ0.le hy]
    · rw [indicator_of_notMem h]
      have : ‖f n ω‖ < δ := by simpa [hs] using h
      nlinarith
  rw [integral_add (hY.norm.const_mul δ) ((hY.norm.indicator₀ hsm).const_mul |C|),
    integral_const_mul, integral_const_mul, integral_indicator₀ hsm] at h4
  have h5 : δ * I < ε / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 : |C| * ∫ ω in s, ‖Y ω‖ ∂μ ≤ ε / 2 := by
    calc |C| * ∫ ω in s, ‖Y ω‖ ∂μ ≤ (|C| + 1) * (ε / (2 * (|C| + 1))) := by
          gcongr
          linarith
      _ = ε / 2 := by field_simp
  linarith

/-- Uniformly bounded functions that tend to zero in a finite measure have integrals of norms
tending to zero. -/
theorem tendsto_integral_norm_of_tendstoInMeasure [IsFiniteMeasure μ]
    {f : ι → Ω → E} (hfm : ∀ᶠ n in l, AEStronglyMeasurable (f n) μ) {C : ℝ}
    (hC : ∀ᶠ n in l, ∀ᵐ ω ∂μ, ‖f n ω‖ ≤ C) (hf : TendstoInMeasure μ f l 0) :
    Tendsto (fun n => ∫ ω, ‖f n ω‖ ∂μ) l (𝓝 0) := by
  simpa using tendsto_integral_norm_mul_norm_of_tendstoInMeasure
    (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) μ) hfm hC hf

/-- A limit in measure of a.e. nonnegative functions is a.e. nonnegative. -/
theorem ae_nonneg_of_tendstoInMeasure [l.NeBot] {f : ι → Ω → ℝ} {f' : Ω → ℝ}
    (hf : TendstoInMeasure μ f l f') (h0 : ∀ᶠ n in l, ∀ᵐ ω ∂μ, 0 ≤ f n ω) :
    ∀ᵐ ω ∂μ, 0 ≤ f' ω := by
  have h1 : TendstoInMeasure μ (fun n ω => max (-f n ω) 0) l (fun ω => max (-f' ω) 0) :=
    hf.lipschitz_comp (Φ := fun x : ℝ => max (-x) 0) (C := 1) (s := univ)
      (LipschitzWith.lipschitzOnWith ((LipschitzWith.id.neg).max_const 0)) (by simp) (by simp)
  have h2 := ae_norm_le_of_tendstoInMeasure (C := 0) h1 (h0.mono fun n hn => by
    filter_upwards [hn] with ω hω
    simp [hω])
  filter_upwards [h2] with ω hω
  have h3 := norm_le_zero_iff.1 hω
  have h4 := le_max_left (-f' ω) 0
  linarith

end MartingaleLimit
