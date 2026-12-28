/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.ScalarCLT
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Martingale.Basic

/-!
# Exponential inequalities for martingales, uniform in time

Following Howard, Ramdas, McAuliffe, and Sekhon (2020), a process `S` is **sub-`ψ`** with variance
process `V` if, for each `r` in a set `R` of arguments, `exp (r S - ψ r V)` is dominated by a
nonnegative supermartingale that starts at mean at most one. Ville's inequality then gives bounds
that hold for all times simultaneously. This one argument contains the inequalities of Freedman
and Bernstein, and self-normalized inequalities that need no bound on the increments.

## Main statements

* `measureReal_exists_ge_le_of_supermartingale`: **Ville's inequality**.
* `supermartingale_exp`: exponential supermartingales from conditional moment bounds, where the
  variance process may have an adapted part and a predictable part.
* `IsSubPsi`, `IsSubPsi.measureReal_exists_line_le`, `IsSubPsi.measureReal_exists_ge_le`: line-crossing
  and tail bounds.
* `isSubPsi_bernstein`, `measureReal_exists_ge_le_freedman`: **Freedman's inequality** with one-sided
  bounded increments.
* `supermartingale_exp_selfNormalized`, `isSubPsi_selfNormalized`,
  `measureReal_exists_ge_le_selfNormalized`: for every square-integrable
  martingale, `([S] + 2⟨S⟩) / 3` is a sub-Gaussian variance process (Delyon (2009)).

## References

* Howard, Ramdas, McAuliffe, and Sekhon (2020), *Probab. Surv.* 17, 257–317.
* Freedman (1975), *Ann. Probab.* 3, 100–118.
* Delyon (2009), *Electron. J. Probab.* 14, 912–927.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

section Scalar

/-- `2 · 3ᵏ ≤ (k + 2)!`. -/
theorem two_mul_three_pow_le_factorial (k : ℕ) : 2 * 3 ^ k ≤ (k + 2).factorial := by
  induction k with
  | zero => simp [Nat.factorial]
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by ring, Nat.factorial_succ, pow_succ]
    nlinarith

/-- Bernstein's bound for the exponential, one-sided: `e^y ≤ 1 + y + y² / (2 (1 - u / 3))` for
`y ≤ u` and `0 ≤ u < 3`. -/
theorem exp_le_one_add_add_of_le {y u : ℝ} (hy : y ≤ u) (hu0 : 0 ≤ u) (hu : u < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - u / 3)) := by
  have hden : 0 < 1 - u / 3 := by linarith
  rcases le_total y 0 with h | h
  · have h1 := (abs_le.1 (abs_exp_neg_sub_one_add_le (x := -y) (by linarith))).2
    rw [neg_neg] at h1
    have h2 : y ^ 2 / 2 ≤ y ^ 2 / (2 * (1 - u / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
    have h3 : (-y) ^ 2 = y ^ 2 := neg_sq y
    rw [h3] at h1
    linarith
  · have hy3 : y / 3 < 1 := by linarith
    have hS : HasSum (fun k : ℕ => y ^ (k + 2) / ((k + 2).factorial : ℝ))
        (Real.exp y - 1 - y) := by
      have h1 := (hasSum_nat_add_iff' 2).2 (by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp y :
          HasSum (fun n : ℕ => y ^ n / (n.factorial : ℝ)) (Real.exp y))
      convert h1 using 1
      simp [Finset.sum_range_succ]
      ring
    have hG := (hasSum_geometric_of_lt_one (div_nonneg h (by norm_num)) hy3).mul_left (y ^ 2 / 2)
    have hle : Real.exp y - 1 - y ≤ y ^ 2 / 2 * (1 - y / 3)⁻¹ := by
      refine hasSum_le (fun k => ?_) hS hG
      have hf : (2 : ℝ) * 3 ^ k ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast two_mul_three_pow_le_factorial k
      rw [div_pow, pow_add, show y ^ 2 / 2 * (y ^ k / 3 ^ k) = y ^ k * y ^ 2 / (2 * 3 ^ k) by
        field_simp]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    have h2 : y ^ 2 / 2 * (1 - y / 3)⁻¹ ≤ y ^ 2 / (2 * (1 - u / 3)) := by
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
    linarith

/-- Delyon's inequality: `exp (x - x² / 6) ≤ 1 + x + x² / 3` for every real `x`. -/
theorem exp_sub_sq_div_six_le (x : ℝ) : Real.exp (x - x ^ 2 / 6) ≤ 1 + x + x ^ 2 / 3 := by
  set h : ℝ → ℝ := fun x => (1 + x + x ^ 2 / 3) * Real.exp (-(x - x ^ 2 / 6)) with hh
  have hder : ∀ x, HasDerivAt h (x ^ 3 / 9 * Real.exp (-(x - x ^ 2 / 6))) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x + x ^ 2 / 3) (1 + 2 * x / 3) x := by
      have := ((hasDerivAt_id' x).const_add 1).add (((hasDerivAt_id' x).pow 2).div_const 3)
      convert this using 1
      simp
    have h2 : HasDerivAt (fun x : ℝ => -(x - x ^ 2 / 6)) (-(1 - 2 * x / 6)) x := by
      have := ((hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 6)).neg
      convert this using 1
      simp
    convert h1.mul h2.exp using 1
    ring
  have hcont : Continuous h := by fun_prop
  have h0 : h 0 = 1 := by simp [hh]
  have key : 1 ≤ h x := by
    rw [← h0]
    rcases le_total 0 x with hx | hx
    · refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
        (fun y _ => (hder y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        self_mem_Ici hx hx
      rw [interior_Ici, mem_Ioi] at hy
      rw [(hder y).deriv]
      positivity
    · refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
        (fun y _ => (hder y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        hx self_mem_Iic hx
      rw [interior_Iic, mem_Iio] at hy
      rw [(hder y).deriv]
      have : y ^ 3 ≤ 0 := by nlinarith [sq_nonneg y, mul_nonneg (sq_nonneg y) (neg_nonneg.2 hy.le)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  simp only [hh, Real.exp_neg] at key
  rwa [← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), one_mul] at key

end Scalar

section Ville

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- The finite-horizon form of Ville's inequality, with the mass that remains below the level. -/
private theorem ville_aux {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ) (ε : ℝ) (N : ℕ) :
    ε * μ.real {ω | ∃ n ≤ N, ε ≤ M n ω} + ∫ ω in {ω | ∃ n ≤ N, ε ≤ M n ω}ᶜ, M N ω ∂μ ≤
      ∫ ω, M 0 ω ∂μ := by
  have hlev : ∀ n, MeasurableSet[ℱ n] {ω | ε ≤ M n ω} := fun n =>
    (hM.stronglyAdapted n).measurable measurableSet_Ici
  have hD : ∀ N, MeasurableSet[ℱ N] {ω | ∃ n ≤ N, ε ≤ M n ω} := fun N => by
    have : {ω | ∃ n ≤ N, ε ≤ M n ω} = ⋃ n ∈ Finset.range (N + 1), {ω | ε ≤ M n ω} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biUnion _ fun n hn =>
      ℱ.mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) _ (hlev n)
  have hbound : ∀ n (s : Set Ω), MeasurableSet s → s ⊆ {ω | ε ≤ M n ω} →
      ε * μ.real s ≤ ∫ ω in s, M n ω ∂μ := fun n s hs hsub => by
    have h1 : ∫ _ in s, ε ∂μ ≤ ∫ ω in s, M n ω ∂μ :=
      setIntegral_mono_on (integrable_const _).integrableOn (hM.integrable n).integrableOn hs
        fun ω hω => hsub hω
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h1
  induction N with
  | zero =>
    have e : {ω | ∃ n ≤ 0, ε ≤ M n ω} = {ω | ε ≤ M 0 ω} := by ext ω; simp
    rw [e, ← integral_add_compl (ℱ.le 0 _ (hlev 0)) (hM.integrable 0)]
    gcongr
    exact hbound 0 _ (ℱ.le 0 _ (hlev 0)) subset_rfl
  | succ N ih =>
    refine le_trans ?_ ih
    set D := {ω | ∃ n ≤ N, ε ≤ M n ω} with hDdef
    set A := Dᶜ ∩ {ω | ε ≤ M (N + 1) ω} with hA
    have hDm : MeasurableSet D := ℱ.le N _ (hD N)
    have hLm : MeasurableSet {ω | ε ≤ M (N + 1) ω} := ℱ.le _ _ (hlev (N + 1))
    have hAm : MeasurableSet A := hDm.compl.inter hLm
    have e : {ω | ∃ n ≤ N + 1, ε ≤ M n ω} = D ∪ A := by
      ext ω
      simp only [hA, hDdef, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
        Nat.le_succ_iff]
      constructor
      · rintro ⟨n, hn | rfl, h⟩
        · exact Or.inl ⟨n, hn, h⟩
        · by_cases h' : ∃ n ≤ N, ε ≤ M n ω
          · exact Or.inl h'
          · exact Or.inr ⟨h', h⟩
      · rintro (⟨n, hn, h⟩ | ⟨-, h⟩)
        · exact ⟨n, Or.inl hn, h⟩
        · exact ⟨N + 1, Or.inr rfl, h⟩
    have hdisj : Disjoint D A := disjoint_left.2 fun ω h1 h2 => h2.1 h1
    have e2 : (D ∪ A)ᶜ = Dᶜ \ A := by
      ext ω; simp only [mem_compl_iff, mem_union, not_or, Set.mem_sdiff]
    have h1 : ∫ ω in Dᶜ, M (N + 1) ω ∂μ ≤ ∫ ω in Dᶜ, M N ω ∂μ :=
      hM.setIntegral_le (Nat.le_succ N) (hD N).compl
    have h2 : ∫ ω in A, M (N + 1) ω ∂μ + ∫ ω in Dᶜ \ A, M (N + 1) ω ∂μ =
        ∫ ω in Dᶜ, M (N + 1) ω ∂μ := by
      rw [← setIntegral_union disjoint_sdiff_right (hDm.compl.diff hAm)
        (hM.integrable _).integrableOn (hM.integrable _).integrableOn,
        union_sdiff_cancel (inter_subset_left : A ⊆ Dᶜ)]
    have h3 := hbound (N + 1) A hAm inter_subset_right
    rw [e, e2, measureReal_union hdisj hAm, mul_add]
    linarith

/-- **Ville's inequality**: a nonnegative supermartingale ever reaches `ε > 0` with probability at
most `E[M 0] / ε`. -/
theorem measureReal_exists_ge_le_of_supermartingale {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ)
    (h0 : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ M n ω) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ∃ n, ε ≤ M n ω} ≤ (∫ ω, M 0 ω ∂μ) / ε := by
  have hN : ∀ N, μ.real {ω | ∃ n ≤ N, ε ≤ M n ω} ≤ (∫ ω, M 0 ω ∂μ) / ε := fun N => by
    rw [le_div_iff₀ hε, mul_comm]
    have h1 := ville_aux hM ε N
    have h2 : 0 ≤ ∫ ω in {ω | ∃ n ≤ N, ε ≤ M n ω}ᶜ, M N ω ∂μ :=
      integral_nonneg_of_ae (ae_restrict_of_ae (h0 N))
    linarith
  have hmono : Monotone fun N => {ω | ∃ n ≤ N, ε ≤ M n ω} := fun a b hab ω ⟨n, hn, h⟩ =>
    ⟨n, hn.trans hab, h⟩
  have hU : ⋃ N, {ω | ∃ n ≤ N, ε ≤ M n ω} = {ω | ∃ n, ε ≤ M n ω} := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨_, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n, n, le_rfl, h⟩⟩
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [hU] at h1
  exact le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h1)
    (Eventually.of_forall hN)

end Ville

section Exponential

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

omit [IsProbabilityMeasure μ] in
/-- If `g ≥ 0` is `m`-measurable, `f ≥ 0` is integrable, and `g E[f | m]` is bounded by an
integrable function, then `g f` is integrable. -/
theorem integrable_mul_of_mul_condExp_le [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g h : Ω → ℝ} (hg : StronglyMeasurable[m] g) (hg0 : ∀ ω, 0 ≤ g ω) (hf : Integrable f μ)
    (hf0 : ∀ ω, 0 ≤ f ω) (hh : Integrable h μ)
    (hle : ∀ᵐ ω ∂μ, g ω * (μ[f | m]) ω ≤ h ω) : Integrable (fun ω => g ω * f ω) μ := by
  have hgm : StronglyMeasurable[mΩ] g := hg.mono hm
  have hfe : ∀ᵐ ω ∂μ, 0 ≤ (μ[f | m]) ω := condExp_nonneg (ae_of_all _ hf0)
  have hN : ∀ N : ℕ, ∫⁻ ω, ENNReal.ofReal (min (g ω) N * f ω) ∂μ ≤
      ENNReal.ofReal (∫ ω, h ω ∂μ) := fun N => by
    have hmin : StronglyMeasurable[m] fun ω => min (g ω) (N : ℝ) :=
      (hg.measurable.min measurable_const).stronglyMeasurable
    have hb : ∀ ω, ‖min (g ω) (N : ℝ)‖ ≤ N := fun ω => by
      rw [Real.norm_of_nonneg (le_min (hg0 ω) N.cast_nonneg)]; exact min_le_right _ _
    have i1 : Integrable (fun ω => min (g ω) (N : ℝ) * f ω) μ :=
      hf.bdd_mul (hmin.mono hm).aestronglyMeasurable (ae_of_all _ hb)
    have i2 : Integrable (fun ω => min (g ω) (N : ℝ) * (μ[f | m]) ω) μ :=
      integrable_condExp.bdd_mul (hmin.mono hm).aestronglyMeasurable (ae_of_all _ hb)
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun ω =>
      mul_nonneg (le_min (hg0 ω) N.cast_nonneg) (hf0 ω))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : μ[fun ω => min (g ω) (N : ℝ) * f ω | m] =ᵐ[μ]
        fun ω => min (g ω) (N : ℝ) * (μ[f | m]) ω :=
      condExp_mul_of_stronglyMeasurable_left hmin i1 hf
    rw [← integral_condExp hm (f := fun ω => min (g ω) (N : ℝ) * f ω), integral_congr_ae h3]
    refine integral_mono_ae i2 hh ?_
    filter_upwards [hle, hfe] with ω h1 h2
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) h2).trans h1
  refine ⟨hgm.aestronglyMeasurable.mul hf.1, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => mul_nonneg (hg0 ω) (hf0 ω))]
  have hlim : ∀ ω, Tendsto (fun N : ℕ => ENNReal.ofReal (min (g ω) N * f ω)) atTop
      (𝓝 (ENNReal.ofReal (g ω * f ω))) := fun ω => by
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (g ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN'
    rw [min_eq_left (hN₀.trans (Nat.cast_le.2 hN'))]
  calc ∫⁻ ω, ENNReal.ofReal (g ω * f ω) ∂μ
      = ∫⁻ ω, liminf (fun N : ℕ => ENNReal.ofReal (min (g ω) N * f ω)) atTop ∂μ :=
        lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (min (g ω) N * f ω) ∂μ) atTop :=
        lintegral_liminf_le' fun N => ((hgm.measurable.min measurable_const).aemeasurable.mul
          hf.1.aemeasurable).ennreal_ofReal
    _ ≤ ENNReal.ofReal (∫ ω, h ω ∂μ) :=
        liminf_le_of_le (by isBoundedDefault) fun b hb =>
          let ⟨N, hN'⟩ := hb.exists; hN'.trans (hN N)
    _ < ∞ := ENNReal.ofReal_lt_top

/-- **Exponential supermartingales.** Let `Y j` be adapted, with `exp (Y j)` integrable and
`E[exp (Y j) | ℱ j] ≤ exp (P j)` for a predictable `P j`. Then `exp (∑_{j < n} (Y j - P j))` is a
supermartingale. -/
theorem supermartingale_exp {Y P : ℕ → Ω → ℝ} (hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Y j))
    (hPm : ∀ j, StronglyMeasurable[ℱ j] (P j)) (hYi : ∀ j, Integrable (fun ω => Real.exp (Y j ω)) μ)
    (hYP : ∀ j, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (Y j ω) | ℱ j]) ω ≤ Real.exp (P j ω)) :
    Supermartingale (fun n ω => Real.exp (∑ j ∈ Finset.range n, (Y j ω - P j ω))) ℱ μ := by
  set M : ℕ → Ω → ℝ := fun n ω => Real.exp (∑ j ∈ Finset.range n, (Y j ω - P j ω)) with hM
  have hadp : StronglyAdapted ℱ M := fun n => Real.continuous_exp.comp_stronglyMeasurable
    (stronglyMeasurable_partialSum (X := fun j ω => Y j ω - P j ω)
      (fun j => (hYm j).sub ((hPm j).mono (ℱ.mono (Nat.le_succ j)))) n)
  set g : ℕ → Ω → ℝ := fun n ω => M n ω * Real.exp (-P n ω) with hg
  have hgm : ∀ n, StronglyMeasurable[ℱ n] (g n) := fun n =>
    (hadp n).mul (Real.continuous_exp.comp_stronglyMeasurable (hPm n).neg)
  have hstep : ∀ n ω, M (n + 1) ω = g n ω * Real.exp (Y n ω) := fun n ω => by
    simp only [hM, hg, ← Real.exp_add, Finset.sum_range_succ]
    congr 1
    ring
  have hgle : ∀ n, ∀ᵐ ω ∂μ, g n ω * (μ[fun ω => Real.exp (Y n ω) | ℱ n]) ω ≤ M n ω := fun n => by
    filter_upwards [hYP n] with ω hω
    calc g n ω * (μ[fun ω => Real.exp (Y n ω) | ℱ n]) ω ≤ g n ω * Real.exp (P n ω) := by
          have : 0 ≤ g n ω := by positivity
          gcongr
      _ = M n ω := by rw [hg]; simp only; rw [mul_assoc, ← Real.exp_add, neg_add_cancel,
          Real.exp_zero, mul_one]
  have hint : ∀ n, Integrable (M n) μ := fun n => by
    induction n with
    | zero => simp [hM]
    | succ n ih =>
      have := integrable_mul_of_mul_condExp_le (ℱ.le n) (hgm n) (fun ω => by positivity) (hYi n)
        (fun ω => (Real.exp_pos _).le) ih (hgle n)
      exact this.congr (ae_of_all _ fun ω => (hstep n ω).symm)
  refine supermartingale_nat hadp hint fun n => ?_
  have e : M (n + 1) = fun ω => g n ω * Real.exp (Y n ω) := funext (hstep n)
  have hi : Integrable (fun ω => g n ω * Real.exp (Y n ω)) μ := e ▸ hint (n + 1)
  rw [e]
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hgm n) hi (hYi n), hgle n] with ω h1 h2
  exact (le_of_eq h1).trans h2

/-- A process `S` is **sub-`ψ`** with variance process `V` for the arguments `r ∈ R`, if
`exp (r S - ψ r V)` is dominated by a nonnegative supermartingale whose initial mean is at most
one. -/
def IsSubPsi (S V : ℕ → Ω → ℝ) (ψ : ℝ → ℝ) (R : Set ℝ) (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) :
    Prop :=
  ∀ r ∈ R, ∃ L : ℕ → Ω → ℝ, Supermartingale L ℱ μ ∧ (∀ n, ∀ᵐ ω ∂μ, 0 ≤ L n ω) ∧
    ∫ ω, L 0 ω ∂μ ≤ 1 ∧ ∀ n, ∀ᵐ ω ∂μ, Real.exp (r * S n ω - ψ r * V n ω) ≤ L n ω

variable {S V : ℕ → Ω → ℝ} {ψ : ℝ → ℝ} {R : Set ℝ}

omit [IsProbabilityMeasure μ] in
/-- **Line crossing**: with probability at least `1 - exp (-x)`, `r S < x + ψ r V` at all times. -/
theorem IsSubPsi.measureReal_exists_line_le [IsFiniteMeasure μ] (h : IsSubPsi S V ψ R ℱ μ) {r : ℝ}
    (hr : r ∈ R) (x : ℝ) :
    μ.real {ω | ∃ n, x + ψ r * V n ω ≤ r * S n ω} ≤ Real.exp (-x) := by
  obtain ⟨L, hL, hL0, hL1, hle⟩ := h r hr
  have h1 := measureReal_exists_ge_le_of_supermartingale hL hL0 (Real.exp_pos x)
  have h2 : μ.real {ω | ∃ n, x + ψ r * V n ω ≤ r * S n ω} ≤
      μ.real {ω | ∃ n, Real.exp x ≤ L n ω} := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_all_iff.2 hle] with ω h3 ⟨n, h4⟩
    exact ⟨n, (Real.exp_le_exp.2 (by linarith)).trans (h3 n)⟩
  refine h2.trans (h1.trans ?_)
  rw [Real.exp_neg, ← one_div]
  gcongr

omit [IsProbabilityMeasure μ] in
/-- The Chernoff bound, uniform in time: `S` reaches `x` while `V ≤ v` with probability at most
`exp (ψ r v - r x)`. -/
theorem IsSubPsi.measureReal_exists_ge_le [IsFiniteMeasure μ] (h : IsSubPsi S V ψ R ℱ μ) {r : ℝ}
    (hr : r ∈ R) (hr0 : 0 ≤ r) (hψ : 0 ≤ ψ r) (x v : ℝ) :
    μ.real {ω | ∃ n, x ≤ S n ω ∧ V n ω ≤ v} ≤ Real.exp (ψ r * v - r * x) := by
  refine (measureReal_mono ?_).trans ((h.measureReal_exists_line_le hr (r * x - ψ r * v)).trans
    (le_of_eq (by congr 1; ring)))
  rintro ω ⟨n, h1, h2⟩
  refine ⟨n, ?_⟩
  have := mul_le_mul_of_nonneg_left h1 hr0
  have := mul_le_mul_of_nonneg_left h2 hψ
  linarith

omit [IsProbabilityMeasure μ] in
/-- **Sub-Gaussian tails, uniform in time.** -/
theorem IsSubPsi.measureReal_exists_ge_le_gaussian [IsFiniteMeasure μ]
    (h : IsSubPsi S V (fun r => r ^ 2 / 2) R ℱ μ) (hR : Ici 0 ⊆ R) {x v : ℝ} (hx : 0 ≤ x)
    (hv : 0 < v) :
    μ.real {ω | ∃ n, x ≤ S n ω ∧ V n ω ≤ v} ≤ Real.exp (-(x ^ 2 / (2 * v))) := by
  have hr : 0 ≤ x / v := by positivity
  refine (h.measureReal_exists_ge_le (hR hr) hr (by positivity) x v).trans (le_of_eq ?_)
  congr 1
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
/-- **Bernstein tails, uniform in time**, for `ψ r = r² / (2 (1 - c r / 3))` on `[0, 3 / c)`. -/
theorem IsSubPsi.measureReal_exists_ge_le_bernstein [IsFiniteMeasure μ] {c : ℝ}
    (h : IsSubPsi S V (fun r => r ^ 2 / (2 * (1 - c * r / 3))) {r | 0 ≤ r ∧ c * r < 3} ℱ μ)
    (hc : 0 ≤ c) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real {ω | ∃ n, x ≤ S n ω ∧ V n ω ≤ v} ≤
      Real.exp (-(x ^ 2 / (2 * (v + c * x / 3)))) := by
  have hw : 0 < v + c * x / 3 := by positivity
  set r : ℝ := x / (v + c * x / 3) with hr
  have hr0 : 0 ≤ r := by positivity
  have e1 : 1 - c * r / 3 = v / (v + c * x / 3) := by
    rw [hr]; field_simp; ring
  have h1 : 0 < 1 - c * r / 3 := by rw [e1]; positivity
  refine (h.measureReal_exists_ge_le (r := r) ⟨hr0, by linarith⟩ hr0 (by positivity) x v).trans
    (le_of_eq ?_)
  congr 1
  simp only [e1]
  rw [hr]
  field_simp
  ring

/-- The increments of a sub-`ψ` process: if `E[exp (r X j - ψ r O j) | ℱ j] ≤ exp (ψ r P j)` with
`O` adapted and `P` predictable, then `∑ X` is sub-`ψ` with variance process `∑ (O + P)`. -/
theorem isSubPsi_of_condExp_exp_le {X O P : ℕ → Ω → ℝ}
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hOm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (O j)) (hPm : ∀ j, StronglyMeasurable[ℱ j] (P j))
    (hi : ∀ r ∈ R, ∀ j, Integrable (fun ω => Real.exp (r * X j ω - ψ r * O j ω)) μ)
    (h : ∀ r ∈ R, ∀ j, ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (r * X j ω - ψ r * O j ω) | ℱ j]) ω ≤
      Real.exp (ψ r * P j ω)) :
    IsSubPsi (fun n ω => ∑ j ∈ Finset.range n, X j ω)
      (fun n ω => ∑ j ∈ Finset.range n, (O j ω + P j ω)) ψ R ℱ μ := by
  intro r hr
  refine ⟨_, supermartingale_exp (Y := fun j ω => r * X j ω - ψ r * O j ω)
    (P := fun j ω => ψ r * P j ω) (fun j => ((hXm j).const_mul r).sub ((hOm j).const_mul _))
    (fun j => (hPm j).const_mul _) (hi r hr) (h r hr), fun n => ae_of_all _ fun ω =>
      (Real.exp_pos _).le, by simp, fun n => ae_of_all _ fun ω => le_of_eq ?_⟩
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

variable {X : ℕ → Ω → ℝ}

/-- A second-order bound for the conditional expectation: if `G ≤ 1 + r X + b X²` pointwise and
`E[X | ℱ] = 0`, then `E[G | ℱ] ≤ exp (b E[X² | ℱ])`. -/
private theorem condExp_le_exp_of_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {W G : Ω → ℝ}
    (hW : MemLp W 2 μ) (hW0 : μ[W | m] =ᵐ[μ] 0) (hG : Integrable G μ) {r b : ℝ}
    (h : ∀ ω, G ω ≤ 1 + r * W ω + b * W ω ^ 2) :
    ∀ᵐ ω ∂μ, (μ[G | m]) ω ≤ Real.exp (b * (μ[fun ω => W ω ^ 2 | m]) ω) := by
  have i1 : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  have i2 : Integrable (r • W) μ := (hW.integrable one_le_two).smul r
  have i3 : Integrable (b • fun ω => W ω ^ 2) μ := hW.integrable_sq.smul b
  have h1 := condExp_mono (m := m) hG ((i1.add i2).add i3) (ae_of_all _ h)
  have h2 := condExp_add (i1.add i2) i3 m
  have h3 := condExp_add i1 i2 m
  rw [condExp_const hm] at h3
  filter_upwards [h1, h2, h3, condExp_smul (μ := μ) (m := m) r W,
    condExp_smul (μ := μ) (m := m) b fun ω => W ω ^ 2, hW0] with ω h1 h2 h3 h4 h5 h6
  rw [h2, Pi.add_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, Pi.zero_apply,
    smul_zero, add_zero, smul_eq_mul] at h1
  refine h1.trans ?_
  linarith [Real.add_one_le_exp (b * (μ[fun ω => W ω ^ 2 | m]) ω)]

/-- **Bernstein's condition for bounded increments**: square-integrable martingale differences with
`X j ≤ c` are sub-`ψ` with `ψ r = r² / (2 (1 - c r / 3))` and the conditional variance. -/
theorem isSubPsi_bernstein (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {c : ℝ} (hc : 0 ≤ c)
    (hXc : ∀ j ω, X j ω ≤ c) :
    IsSubPsi (fun n ω => ∑ j ∈ Finset.range n, X j ω) (compensator (fun j ω => X j ω ^ 2) ℱ μ)
      (fun r => r ^ 2 / (2 * (1 - c * r / 3))) {r | 0 ≤ r ∧ c * r < 3} ℱ μ := by
  have key := isSubPsi_of_condExp_exp_le (μ := μ) (ℱ := ℱ) (O := fun _ _ => 0)
    (P := fun j => μ[fun ω => X j ω ^ 2 | ℱ j]) (ψ := fun r => r ^ 2 / (2 * (1 - c * r / 3)))
    (R := {r | 0 ≤ r ∧ c * r < 3}) hXm
    (fun j => stronglyMeasurable_const) (fun j => stronglyMeasurable_condExp) ?_ ?_
  · simp only [zero_add] at key
    exact key
  · rintro r ⟨hr0, hr⟩ j
    simp only [mul_zero, sub_zero]
    refine Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
      (((hXm j).mono (ℱ.le _)).const_mul r)).aestronglyMeasurable (Real.exp (r * c))
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hXc j ω) hr0)
  · rintro r ⟨hr0, hr⟩ j
    simp only [mul_zero, sub_zero]
    refine condExp_le_exp_of_le (ℱ.le j) (r := r) (hX j) (hmd j) ?_ fun ω => ?_
    · refine Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
        (((hXm j).mono (ℱ.le _)).const_mul r)).aestronglyMeasurable (Real.exp (r * c))
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hXc j ω) hr0)
    · have h1 := exp_le_one_add_add_of_le (y := r * X j ω) (u := c * r)
        (by rw [mul_comm c r]; exact mul_le_mul_of_nonneg_left (hXc j ω) hr0) (by positivity) hr
      refine h1.trans (le_of_eq ?_)
      ring

/-- **Freedman's inequality** (1975), uniform in time and with increments bounded above only:
`P(∃ n, ∑_{j<n} X j ≥ x and ∑_{j<n} E[X j ² | ℱ j] ≤ v) ≤ exp (-x² / (2 (v + c x / 3)))`. -/
theorem measureReal_exists_ge_le_freedman (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {c : ℝ} (hc : 0 ≤ c)
    (hXc : ∀ j ω, X j ω ≤ c) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    μ.real {ω | ∃ n, x ≤ ∑ j ∈ Finset.range n, X j ω ∧
        compensator (fun j ω => X j ω ^ 2) ℱ μ n ω ≤ v} ≤
      Real.exp (-(x ^ 2 / (2 * (v + c * x / 3)))) :=
  (isSubPsi_bernstein hXm hX hmd hc hXc).measureReal_exists_ge_le_bernstein hc hx hv

/-- **The self-normalized exponential supermartingale** (Delyon (2009)). For every
square-integrable martingale `S = ∑ X` and every real `r`, `exp (r S - r² V / 2)` is a
supermartingale, where `V = (∑ X² + 2 ∑ E[X² | ℱ]) / 3`. -/
theorem supermartingale_exp_selfNormalized (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) (r : ℝ) :
    Supermartingale (fun n ω => Real.exp (r * ∑ j ∈ Finset.range n, X j ω -
      r ^ 2 / 2 * ((∑ j ∈ Finset.range n, X j ω ^ 2 +
        2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3))) ℱ μ := by
  set Φ : ℝ → ℝ := fun x => r * x - (r * x) ^ 2 / 6 with hΦ
  have hΦc : Continuous Φ := by fun_prop
  have hYm : ∀ j, StronglyMeasurable[ℱ (j + 1)] fun ω => Φ (X j ω) := fun j =>
    hΦc.comp_stronglyMeasurable (hXm j)
  have hi : ∀ j, Integrable (fun ω => Real.exp (Φ (X j ω))) μ := fun j => by
    refine Integrable.of_bound (Real.continuous_exp.comp_stronglyMeasurable
      ((hYm j).mono (ℱ.le _))).aestronglyMeasurable (Real.exp (3 / 2)) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    simp only [hΦ]
    nlinarith [sq_nonneg (r * X j ω - 3)]
  have key := supermartingale_exp (μ := μ) (ℱ := ℱ) (Y := fun j ω => Φ (X j ω))
    (P := fun j ω => r ^ 2 / 3 * (μ[fun ω => X j ω ^ 2 | ℱ j]) ω) hYm
    (fun j => stronglyMeasurable_condExp.const_mul _) hi fun j =>
      condExp_le_exp_of_le (ℱ.le j) (r := r) (hX j) (hmd j) (hi j) fun ω =>
        (exp_sub_sq_div_six_le (r * X j ω)).trans (le_of_eq (by ring))
  have e : (fun (n : ℕ) (ω : Ω) => Real.exp (r * ∑ j ∈ Finset.range n, X j ω -
      r ^ 2 / 2 * ((∑ j ∈ Finset.range n, X j ω ^ 2 +
        2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3))) =
      fun n ω => Real.exp (∑ j ∈ Finset.range n, (Φ (X j ω) -
        r ^ 2 / 3 * (μ[fun ω => X j ω ^ 2 | ℱ j]) ω)) := by
    funext n ω
    congr 1
    simp only [hΦ, compensator, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      mul_pow]
    ring
  rw [e]
  exact key

/-- **Self-normalization without boundedness**: for every square-integrable martingale, `∑ X` is
sub-Gaussian with variance process `(∑ X² + 2 ∑ E[X² | ℱ]) / 3`. -/
theorem isSubPsi_selfNormalized (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) :
    IsSubPsi (fun n ω => ∑ j ∈ Finset.range n, X j ω)
      (fun n ω => (∑ j ∈ Finset.range n, X j ω ^ 2 +
        2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3)
      (fun r => r ^ 2 / 2) univ ℱ μ := fun r _ =>
  ⟨_, supermartingale_exp_selfNormalized hXm hX hmd r, fun _ => ae_of_all _ fun _ =>
    (Real.exp_pos _).le, by simp [compensator], fun _ => ae_of_all _ fun _ => le_rfl⟩

/-- **A self-normalized Gaussian tail bound for every square-integrable martingale**, uniform in
time: `P(∃ n, S n ≥ x and ([S] n + 2⟨S⟩ n) / 3 ≤ v) ≤ exp (-x² / (2 v))`. -/
theorem measureReal_exists_ge_le_selfNormalized
    (hXm : ∀ j, StronglyMeasurable[ℱ (j + 1)] (X j))
    (hX : ∀ j, MemLp (X j) 2 μ) (hmd : ∀ j, μ[X j | ℱ j] =ᵐ[μ] 0) {x v : ℝ} (hx : 0 ≤ x)
    (hv : 0 < v) :
    μ.real {ω | ∃ n, x ≤ ∑ j ∈ Finset.range n, X j ω ∧ (∑ j ∈ Finset.range n, X j ω ^ 2 +
        2 * compensator (fun j ω => X j ω ^ 2) ℱ μ n ω) / 3 ≤ v} ≤
      Real.exp (-(x ^ 2 / (2 * v))) :=
  (isSubPsi_selfNormalized hXm hX hmd).measureReal_exists_ge_le_gaussian (subset_univ _) hx hv

end Exponential

end MartingaleLimit
