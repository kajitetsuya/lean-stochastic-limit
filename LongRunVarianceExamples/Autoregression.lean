/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import LongRunVariance

/-!
# The Newey-West estimator for an autoregression

`neweyWest_ar`: the Bartlett kernel estimator with sample demeaning and a data-dependent bandwidth is consistent for
a stationary first-order autoregression with bounded independent innovations. It checks all the hypotheses of
`IsRegularLagWindow.tendstoInProb_nearEpoch`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped InnerProductSpace ENNReal

namespace LongRunVarianceExamples
open LongRunVariance

section
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ}
  {ρ : ℝ}

/-- The stationary first-order autoregression with innovations `ε`. -/
noncomputable def ar (ρ : ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ := ∑' j : ℕ, ρ ^ j * ε (t - j) ω

theorem summable_ar (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hb : ∀ t ω, |ε t ω| ≤ 1) (t : ℤ) (ω : Ω) :
    Summable fun j : ℕ => ρ ^ j * ε (t - j) ω :=
  .of_norm_bounded (summable_geometric_of_lt_one h0 h1) fun j => by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h0 j)]
    exact mul_le_of_le_one_right (pow_nonneg h0 j) (hb _ _)

/-- It satisfies `X t = ρ X (t - 1) + ε t`. -/
theorem ar_eq (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hb : ∀ t ω, |ε t ω| ≤ 1) (t : ℤ) (ω : Ω) :
    ar ρ ε t ω = ρ * ar ρ ε (t - 1) ω + ε t ω := by
  rw [ar, (summable_ar h0 h1 hb t ω).tsum_eq_zero_add, ar, ← tsum_mul_left, add_comm]
  congr 1
  · refine tsum_congr fun j => ?_
    rw [pow_succ']; push_cast; rw [show t - ((j : ℤ) + 1) = t - 1 - j by ring]; ring
  · simp

theorem abs_ar_sub_le (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hb : ∀ t ω, |ε t ω| ≤ 1) (t : ℤ) (ω : Ω) (m : ℕ) :
    |ar ρ ε t ω - ∑ j ∈ Finset.range m, ρ ^ j * ε (t - j) ω| ≤ ρ ^ m * (1 - ρ)⁻¹ := by
  have hs := summable_ar h0 h1 hb t ω
  rw [ar, ← hs.sum_add_tsum_nat_add m, add_sub_cancel_left, ← tsum_geometric_of_lt_one h0 h1,
    ← tsum_mul_left, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left _).hasSum fun j => ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h0 _), ← pow_add, add_comm m j]
  exact mul_le_of_le_one_right (pow_nonneg h0 _) (hb _ _)

theorem abs_ar_le (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hb : ∀ t ω, |ε t ω| ≤ 1) (t : ℤ) (ω : Ω) :
    |ar ρ ε t ω| ≤ (1 - ρ)⁻¹ := by simpa using abs_ar_sub_le h0 h1 hb t ω 0

theorem measurable_ar (hm : ∀ t, Measurable (ε t)) (t : ℤ) : Measurable (ar ρ ε t) :=
  Measurable.tsum fun _ => (hm _).const_mul _

theorem integral_ar (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hm : ∀ t, Measurable (ε t)) (hb : ∀ t ω, |ε t ω| ≤ 1)
    (hz : ∀ t, ∫ ω, ε t ω ∂P = 0) (t : ℤ) : ∫ ω, ar ρ ε t ω ∂P = 0 := by
  have hi : ∀ t, Integrable (ε t) P := fun t =>
    .of_bound (hm t).aestronglyMeasurable 1 (.of_forall fun ω => hb t ω)
  unfold ar
  rw [← integral_tsum_of_summable_integral_norm (fun j => (hi _).const_mul _)]
  · simp [integral_const_mul, hz]
  · refine (summable_geometric_of_lt_one h0 h1).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    calc _ ≤ ∫ _, ρ ^ j ∂P := by
          refine integral_mono ((hi _).const_mul _).norm (integrable_const _) fun ω => ?_
          beta_reduce
          rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h0 j)]
          exact mul_le_of_le_one_right (pow_nonneg h0 j) (hb _ _)
      _ = ρ ^ j := by simp

/-- The σ-algebras of the innovations. -/
@[instance_reducible]
def base (ε : ℤ → Ω → ℝ) (s : ℤ) : MeasurableSpace Ω := MeasurableSpace.comap (ε s) inferInstance

theorem mixing (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P) (t : ℤ) (m : ℕ) :
    StrongMixing.AlphaMixingLE P (pastSigmaAlgebra (base ε) t) (futureSigmaAlgebra (base ε) (t + m)) (if m = 0 then 1 else 0) := by
  intro A B hA hB
  have hle : ∀ s, base ε s ≤ mΩ := fun s => (hm s).comap_le
  split_ifs with h
  · have a1 := measureReal_nonneg (μ := P) (s := A ∩ B)
    have a2 : P.real (A ∩ B) ≤ 1 := measureReal_le_one
    have a3 : 0 ≤ P.real A * P.real B := by positivity
    have a4 : P.real A * P.real B ≤ 1 := by
      nlinarith [measureReal_le_one (μ := P) (s := A), measureReal_le_one (μ := P) (s := B),
        measureReal_nonneg (μ := P) (s := A), measureReal_nonneg (μ := P) (s := B)]
    rw [abs_le]; constructor <;> linarith
  · have hd : Disjoint (Set.Iic t) (Set.Ici (t + m)) := by
      rw [Set.disjoint_left]; intro s h1 h2
      rw [Set.mem_Iic] at h1; rw [Set.mem_Ici] at h2; omega
    have := (Indep_iff _ _ P).1 (indep_iSup_of_disjoint hle hi hd) A B hA hB
    rw [Measure.real, this, ENNReal.toReal_mul]
    simp [Measure.real]

/-- The conditional expectation is the best approximation in `L²`. -/
theorem integral_sub_condExp_le {W : MeasurableSpace Ω} (hW : W ≤ mΩ) {X Y : Ω → ℝ} (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (hYW : StronglyMeasurable[W] Y) :
    ∫ ω, ‖X ω - P[X | W] ω‖ ^ 2 ∂P ≤ ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P := by
  have hce : P[X - Y | W] =ᵐ[P] P[X | W] - Y := by
    have := condExp_sub (hX.integrable one_le_two) (hY.integrable one_le_two) W
    rwa [condExp_of_stronglyMeasurable hW hYW (hY.integrable one_le_two)] at this
  calc _ = ∫ ω, ‖(X - Y) ω - P[X - Y | W] ω‖ ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hce] with ω h
        rw [h]; simp
    _ ≤ _ := by
        rw [integral_norm_sub_condExp_sq hW (hX.sub hY)]
        have := integral_nonneg (μ := P) fun ω => sq_nonneg ‖(P[X - Y | W]) ω‖
        simp only [Pi.sub_apply]; linarith

/-- **The Newey-West estimator with sample demeaning is consistent for an autoregression**, for every
bandwidth `γ n → ∞` with `γ n = o(n)`, multiplied by any data-dependent factor in `[1/2, 2]`, which need
not converge. All hypotheses of `IsRegularLagWindow.tendstoInProb_nearEpoch` are checked. -/
theorem neweyWest_ar (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hm : ∀ t, Measurable (ε t)) (hi : iIndepFun ε P)
    (hb : ∀ t ω, |ε t ω| ≤ 1) (hz : ∀ t, ∫ ω, ε t ω ∂P = 0) {γ : ℕ → ℝ} (hγ : Tendsto γ atTop atTop)
    (hγn : Tendsto (fun n => γ n / n) atTop (𝓝 0)) {a : ℕ → Ω → ℝ} (ha : ∀ n ω, a n ω ∈ Set.Icc 2⁻¹ 2) :
    TendstoInProb (fun _ : ℕ => P) (fun n ω =>
      kernelEstimator (fun x => max (1 - |x|) 0) (Finset.Ico 0 (n : ℤ)) (innerSL ℝ) (γ n * a n ω)
        (fun t => (√(n : ℝ))⁻¹ * ar ρ ε t ω -
          ((Finset.Ico 0 (n : ℤ)).card : ℝ)⁻¹ • ∑ s ∈ Finset.Ico 0 (n : ℤ), (√(n : ℝ))⁻¹ * ar ρ ε s ω) -
      ∫ ω, (∑ t ∈ Finset.Ico 0 (n : ℤ), (√(n : ℝ))⁻¹ * ar ρ ε t ω) ^ 2 ∂P) atTop := by
  obtain ⟨L, hL⟩ : ∃ L, L = (1 - ρ)⁻¹ := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ inv_pos.2 (by linarith)
  have hle : ∀ s, base ε s ≤ mΩ := fun s => (hm s).comap_le
  set X : ℕ → ℤ → Ω → ℝ := fun n t ω => (√(n : ℝ))⁻¹ * ar ρ ε t ω with hXdef
  have hXm : ∀ n t, Measurable (X n t) := fun n t => (measurable_ar hm t).const_mul _
  have hXb : ∀ n t ω, ‖X n t ω‖ ≤ L * (√(n : ℝ))⁻¹ := fun n t ω => by
    rw [norm_mul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hL ▸ abs_ar_le h0 h1 hb t ω) (by positivity)
  have hXp : ∀ n t (q : ℝ≥0∞), MemLp (X n t) q P := fun n t q =>
    .of_bound (hXm n t).aestronglyMeasurable _ (.of_forall (hXb n t))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ m : ℕ, (m : ℝ) * ρ ^ m ≤ C := by
    obtain ⟨C, hC⟩ := (tendsto_self_mul_const_pow_of_lt_one h0 h1).bddAbove_range
    exact ⟨C, fun m => hC ⟨m, rfl⟩⟩
  have hc : ∀ (n : ℕ) (_ : ℤ), 0 ≤ L * (√(n : ℝ))⁻¹ := fun _ _ => by positivity
  have hsq : ∀ n : ℕ, (L * (√(n : ℝ))⁻¹) ^ 2 = L ^ 2 * (n : ℝ)⁻¹ := fun n => by
    rw [mul_pow, inv_pow (√_), Real.sq_sqrt (Nat.cast_nonneg n)]
  have hS : ∀ n : ℕ, ∑ t ∈ Finset.Ico 0 (n : ℤ), (L * (√(n : ℝ))⁻¹) ^ 2 ≤ L ^ 2 := fun n => by
    rw [Finset.sum_const, hsq, Int.card_Ico, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp; positivity
    · simp; field_simp; rfl
  have hmix : ∀ (n : ℕ) t (m : ℕ), StrongMixing.AlphaMixingLE P (pastSigmaAlgebra (base ε) t)
      (futureSigmaAlgebra (base ε) (t + m)) (if m = 0 then 1 else 0) := fun _ => mixing hm hi
  have hα : ∀ m : ℕ, (if m = 0 then 1 else 0 : ℝ) ≤
      1 * ((m : ℝ) + 1) ^ (-((1 + 2 * (1 / 2 : ℝ)) / (1 - 2 / 4))) := fun m => by
    split_ifs with h
    · simp [h]
    · positivity
  have hmom : ∀ n : ℕ, ∀ t ∈ Finset.Ico 0 (n : ℤ), ∫ ω, ‖X n t ω‖ ^ (4 : ℝ) ∂P ≤ (L * (√(n : ℝ))⁻¹) ^ (4 : ℝ) :=
    fun n t _ => by
      have h := integral_mono_of_nonneg (μ := P) (.of_forall fun ω => by positivity)
        (integrable_const ((L * (√(n : ℝ))⁻¹) ^ (4 : ℝ)))
        (.of_forall fun ω => Real.rpow_le_rpow (norm_nonneg _) (hXb n t ω) (by norm_num))
      simpa using h
  have hmean : ∀ n : ℕ, ∀ t ∈ Finset.Ico 0 (n : ℤ), ∫ ω, X n t ω ∂P = 0 := fun n t _ => by
    simp only [hXdef, integral_const_mul, integral_ar h0 h1 hm hb hz, mul_zero]
  have hNED : ∀ n : ℕ, ∀ t ∈ Finset.Ico 0 (n : ℤ), ∀ m : ℕ,
      ∫ ω, ‖X n t ω - P[X n t | windowSigmaAlgebra (base ε) (t - m) (t + m)] ω‖ ^ 2 ∂P ≤
        (L * (√(n : ℝ))⁻¹ * (C * ((m : ℝ) + 1) ^ (-(1 / 2 + 1 / 2 : ℝ)))) ^ 2 := fun n t _ m => by
    set W := windowSigmaAlgebra (base ε) (t - m) (t + m)
    have hW : W ≤ mΩ := windowSigmaAlgebra_le hle _ _
    set Y : Ω → ℝ := fun ω => (√(n : ℝ))⁻¹ * ∑ j ∈ Finset.range (m + 1), ρ ^ j * ε (t - j) ω
    have hYW : StronglyMeasurable[W] Y := by
      refine Measurable.stronglyMeasurable (Measurable.const_mul (Finset.measurable_fun_sum _ fun j hj => ?_) _)
      have hj' := Finset.mem_range.1 hj
      have : base ε (t - j) ≤ W := le_iSup₂_of_le (t - (j : ℤ)) (by rw [Set.mem_Icc]; omega) le_rfl
      exact ((comap_measurable (ε (t - j))).mono this le_rfl).const_mul _
    have hd : ∀ ω, ‖X n t ω - Y ω‖ ≤ L * (√(n : ℝ))⁻¹ * ρ ^ (m + 1) := fun ω => by
      simp only [hXdef, Y]
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by positivity)]
      calc _ ≤ (√(n : ℝ))⁻¹ * (ρ ^ (m + 1) * L) :=
            mul_le_mul_of_nonneg_left (hL ▸ abs_ar_sub_le h0 h1 hb t ω _) (by positivity)
        _ = _ := by ring
    have hY2 : MemLp Y 2 P := .of_bound (hYW.mono hW).aestronglyMeasurable
      (L * (√(n : ℝ))⁻¹ + L * (√(n : ℝ))⁻¹ * ρ ^ (m + 1)) (.of_forall fun ω => by
        have := norm_sub_le (X n t ω) (X n t ω - Y ω)
        rw [sub_sub_cancel] at this
        linarith [hXb n t ω, hd ω])
    calc _ ≤ ∫ ω, ‖X n t ω - Y ω‖ ^ 2 ∂P := integral_sub_condExp_le hW (hXp n t 2) hY2 hYW
      _ ≤ ∫ _, (L * (√(n : ℝ))⁻¹ * ρ ^ (m + 1)) ^ 2 ∂P :=
          integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _) (integrable_const _)
            (.of_forall fun ω => pow_le_pow_left₀ (norm_nonneg _) (hd ω) 2)
      _ ≤ _ := by
          rw [integral_const, probReal_univ, one_smul]
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
          have h2 := hC (m + 1)
          rw [show -(1 / 2 + 1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv,
            le_div_iff₀ (by positivity)]
          push_cast at h2; linarith
  have hcard : ∀ n : ℕ, ((Finset.Ico 0 (n : ℤ)).card : ℝ) = n := fun n => by simp
  obtain ⟨A, -, hSR⟩ := exists_shortRange_of_nearEpoch (l := atTop) (I := fun n : ℕ => Finset.Ico 0 (n : ℤ))
    (μ := fun _ => P) (fun _ => hle) hmix (by norm_num : (2 : ℝ) < 4) (by norm_num) one_pos hα hc hS
    (fun n t _ => hXp n t _) hmom hmean hNED
  have hR := boundedInProb_demean hSR.shortRange
  have key := isRegularLagWindow_bartlett.tendstoInProb_nearEpoch (l := atTop)
    (I := fun n : ℕ => Finset.Ico 0 (n : ℤ)) (μ := fun _ => P) (fun _ => hle) hmix
    (by norm_num : (2 : ℝ) < 4) (by norm_num) one_pos hα hc hS (fun n t _ => hXp n t _) hmom hmean hNED
    (r := fun n => L ^ 2 * (n : ℝ)⁻¹) (.of_forall fun n t _ => (hsq n).le)
    (by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L ^ 2)) hγ
    (by
      have := hγn.const_mul (L ^ 2)
      rw [mul_zero] at this
      exact this.congr fun n => by rw [div_eq_mul_inv]; ring)
    (N := fun n => ((Finset.Ico 0 (n : ℤ)).card : ℝ)) (.of_forall fun n => le_rfl)
    (by simpa only [hcard] using hγn) hR (ρ := a)
    (fun δ _ => ⟨2⁻¹, by norm_num, .of_forall fun n => by simp [ha n]⟩) (innerSL ℝ)
  refine key.mono (.of_forall fun n => .of_forall fun ω => le_of_eq ?_)
  rw [rowSumCovariance_eq_integral _ fun t _ => hXp n t 2]
  congr 2
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have e : ∀ s : ℝ, innerSL ℝ s s = s ^ 2 := fun s => by simp [sq]
  exact (e _).symm

end

end LongRunVarianceExamples
