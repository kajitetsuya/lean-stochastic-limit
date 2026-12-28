/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.FiniteMoments
import InfinitelyDivisible.SpecialLimits

/-!
# Limit theorems with converging variances

For a null array of centered vectors with finite second moments, the row sums converge in law to an
infinitely divisible law with finite second moments, together with their covariances, if and only if
the measures `∑ ⟪x, t⟫² μ n j (dx)` converge weakly for every direction `t`
(`tendsto_prod_charFun_and_variance_iff`). The limit measure has the mass `C t t` at zero and is
`⟪x, t⟫² ν(dx)` elsewhere, as in Kolmogorov's formula. See Gnedenko and Kolmogorov (1968), §21,
Theorem 2, for the line.
-/

open Complex (I exp)
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace InfinitelyDivisible

variable {ι J : Type*} {l : Filter ι} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Preparations -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem integrable_mul_norm_sq {κ : Measure E} (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ) {f : E → ℝ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable (fun x => f x * ‖x‖ ^ 2) κ :=
  h2.bdd_mul hf.aestronglyMeasurable (ae_of_all _ hM)

theorem integrable_mul_inner_sq {κ : Measure E} (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ) {f : E → ℝ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) (t : E) :
    Integrable (fun x => f x * ⟪x, t⟫ ^ 2) κ :=
  (integrable_inner_sq h2 t).bdd_mul hf.aestronglyMeasurable (ae_of_all _ hM)

/-- Weak convergence of `⟪x, t⟫² κ n (dx)` to `C t t δ₀ + ⟪x, t⟫² ν(dx)` in every direction. -/
def TendstoSecondMoment (κ : ι → Measure E) (l : Filter ι) (C : E →L[ℝ] E →L[ℝ] ℝ) (ν : Measure E) :
    Prop :=
  ∀ t, ∀ f : E → ℝ, Continuous f → (∃ M, ∀ x, |f x| ≤ M) →
    Tendsto (fun n => ∫ x, f x * ⟪x, t⟫ ^ 2 ∂(κ n)) l (𝓝 (f 0 * C t t + ∫ x, f x * ⟪x, t⟫ ^ 2 ∂ν))

section General

variable {κ : ι → Measure E} {ν : Measure E} {C : E →L[ℝ] E →L[ℝ] ℝ}

theorem integral_mul_norm_sq {κ : Measure E} (h2 : Integrable (fun x : E => ‖x‖ ^ 2) κ) {f : E → ℝ}
    (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : ∫ x, f x * ‖x‖ ^ 2 ∂κ =
      ∑ i, ∫ x, f x * ⟪x, stdOrthonormalBasis ℝ E i⟫ ^ 2 ∂κ := by
  rw [← integral_finsetSum _ fun i _ => integrable_mul_inner_sq h2 hf hM _]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [← Finset.mul_sum, (stdOrthonormalBasis ℝ E).sum_sq_inner_left]

theorem TendstoSecondMoment.norm_sq (h : TendstoSecondMoment κ l C ν)
    (hκ : ∀ n, Integrable (fun x : E => ‖x‖ ^ 2) (κ n)) (hν : Integrable (fun x : E => ‖x‖ ^ 2) ν)
    {f : E → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    Tendsto (fun n => ∫ x, f x * ‖x‖ ^ 2 ∂(κ n)) l
      (𝓝 (f 0 * ∑ i, C (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) +
        ∫ x, f x * ‖x‖ ^ 2 ∂ν)) := by
  rw [integral_mul_norm_sq hν hf hM, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [integral_mul_norm_sq (hκ _) hf hM]
  exact tendsto_finsetSum _ fun i _ => h _ f hf ⟨M, hM⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem max_pos_of_pos {ε : ℝ} (hε : 0 < ε) (x : E) : 0 < max ε ‖x‖ := lt_max_of_lt_left hε

theorem TendstoSecondMoment.tendstoAwayFromZero (h : TendstoSecondMoment κ l C ν)
    (hκ : ∀ n, Integrable (fun x : E => ‖x‖ ^ 2) (κ n)) (hν : Integrable (fun x : E => ‖x‖ ^ 2) ν) :
    TendstoAwayFromZero κ l ν := by
  rintro f hf ⟨M, hM⟩ ⟨ε, hε, h0⟩
  have hc : Continuous fun x => f x / max ε ‖x‖ ^ 2 :=
    hf.div (by fun_prop) fun x => (pow_pos (max_pos_of_pos hε x) 2).ne'
  have hb : ∀ x, |f x / max ε ‖x‖ ^ 2| ≤ M / ε ^ 2 := fun x => by
    rw [abs_div, abs_of_pos (pow_pos (max_pos_of_pos hε x) 2)]
    have := (abs_nonneg _).trans (hM x)
    gcongr
    · exact hM x
    · exact le_max_left _ _
  have he : ∀ x, f x / max ε ‖x‖ ^ 2 * ‖x‖ ^ 2 = f x := fun x => by
    rcases lt_or_ge ‖x‖ ε with hx | hx
    · rw [h0 x hx]; simp
    · have : 0 < ‖x‖ := hε.trans_le hx
      rw [max_eq_right hx]; field_simp
  have h1 := h.norm_sq hκ hν hc hb
  simp only [he, h0 0 (by simpa using hε), zero_div, zero_mul, zero_add] at h1
  exact h1

/-- Weak convergence of the second-moment measures from their convergence away from zero and the
convergence of their total masses. -/
theorem tendstoSecondMoment_of_away (haway : TendstoAwayFromZero κ l ν)
    (hκ : ∀ n, Integrable (fun x : E => ‖x‖ ^ 2) (κ n)) (hν : Integrable (fun x : E => ‖x‖ ^ 2) ν)
    (htr : ∀ t, Tendsto (fun n => ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂(κ n)) l
      (𝓝 (C t t + ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂ν)))
    (htot : ∀ t, Tendsto (fun n => ∫ x, ⟪x, t⟫ ^ 2 ∂(κ n)) l (𝓝 (C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν))) :
    TendstoSecondMoment κ l C ν := by
  intro t f hf ⟨M₀, hM₀⟩
  have hin : ∀ x : E, |⟪x, t⟫| ≤ ‖x‖ * ‖t‖ := fun x => abs_real_inner_le_norm x t
  have hsq : ∀ x : E, ⟪x, t⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖t‖ ^ 2 := fun x => by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hin x) 2
  have hr1 : ∀ (R : ℝ) (x : E), |ramp R (R + 1) x| ≤ 1 := fun R x => by
    rw [abs_of_nonneg (ramp_nonneg _ _ _)]; exact ramp_le_one _ _ x
  have htrs : ∀ x : E, ⟪radialClip x, t⟫ ^ 2 ≤ ‖t‖ ^ 2 := fun x => by
    refine (by rw [← sq_abs, ← mul_pow]
               exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ t) 2 :
      ⟪radialClip x, t⟫ ^ 2 ≤ ‖radialClip x‖ ^ 2 * ‖t‖ ^ 2).trans ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_radialClip_le_one x))
  have htrs' : ∀ x : E, ⟪radialClip x, t⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖t‖ ^ 2 := fun x => by
    rw [← sq_abs, ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ t).trans ?_) 2
    gcongr; exact norm_radialClip_le x
  have itr : ∀ {κ : Measure E}, Integrable (fun x : E => ‖x‖ ^ 2) κ →
      Integrable (fun x : E => ⟪radialClip x, t⟫ ^ 2) κ := fun h =>
    (h.mul_const (‖t‖ ^ 2)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact htrs' x)
  -- the far part of the second moment
  have hfar : ∀ R, 1 ≤ R → Tendsto (fun n => ∫ x, ramp R (R + 1) x * ⟪x, t⟫ ^ 2 ∂(κ n)) l
      (𝓝 (∫ x, ramp R (R + 1) x * ⟪x, t⟫ ^ 2 ∂ν)) := by
    intro R hR
    -- the near part, corrected by the truncated second moment, vanishes near zero
    have hv : ∀ x : E, ‖x‖ ≤ 1 → ⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2 - ramp R (R + 1) x * ⟪x, t⟫ ^ 2 = 0 :=
      fun x hx => by
        rw [radialClip_of_norm_le hx, ramp_eq_zero (by linarith) (hx.trans hR)]; ring
    have h1 := haway (fun x => ⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2 - ramp R (R + 1) x * ⟪x, t⟫ ^ 2)
      (by have := continuous_ramp (E := E) R (R + 1); fun_prop)
      ⟨(R + 1) ^ 2 * ‖t‖ ^ 2 + ‖t‖ ^ 2, fun x => by
        have h2 : |(1 - ramp R (R + 1) x) * ⟪x, t⟫ ^ 2| ≤ (R + 1) ^ 2 * ‖t‖ ^ 2 := by
          rcases le_or_gt (R + 1) ‖x‖ with hx | hx
          · rw [ramp_eq_one (by linarith) hx]; simp; positivity
          · have h3 := ramp_nonneg R (R + 1) x
            have h4 := ramp_le_one R (R + 1) x
            rw [abs_of_nonneg (mul_nonneg (by linarith) (sq_nonneg _))]
            calc _ ≤ 1 * ⟪x, t⟫ ^ 2 := by gcongr; linarith
              _ ≤ ‖x‖ ^ 2 * ‖t‖ ^ 2 := by rw [one_mul]; exact hsq x
              _ ≤ _ := by gcongr
        have h5 : |⟪radialClip x, t⟫ ^ 2| ≤ ‖t‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg _)]; exact htrs x
        rw [show ⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2 - ramp R (R + 1) x * ⟪x, t⟫ ^ 2 =
          (1 - ramp R (R + 1) x) * ⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2 by ring]
        exact (abs_sub _ _).trans (add_le_add h2 h5)⟩
      ⟨1, one_pos, fun x hx => hv x hx.le⟩
    have e : ∀ {κ : Measure E}, Integrable (fun x : E => ‖x‖ ^ 2) κ →
        ∫ x, (⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2 - ramp R (R + 1) x * ⟪x, t⟫ ^ 2) ∂κ =
          ∫ x, ⟪x, t⟫ ^ 2 ∂κ - ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂κ - ∫ x, ramp R (R + 1) x * ⟪x, t⟫ ^ 2 ∂κ :=
      fun {κ} h => by
        have i1 := integrable_inner_sq h t
        have i2 := itr h
        have i3 := integrable_mul_inner_sq h (continuous_ramp R (R + 1)) (hr1 R) t
        have i4 : Integrable (fun x : E => ⟪x, t⟫ ^ 2 - ⟪radialClip x, t⟫ ^ 2) κ := i1.sub i2
        rw [integral_sub i4 i3, integral_sub i1 i2]
    simp only [e (hκ _), e hν] at h1
    have h2 := ((htot t).sub (htr t)).sub h1
    convert! h2 using 2 <;> ring
  -- remove the value at zero
  suffices H : ∀ g : E → ℝ, Continuous g → (∃ M, ∀ x, |g x| ≤ M) → g 0 = 0 →
      Tendsto (fun n => ∫ x, g x * ⟪x, t⟫ ^ 2 ∂(κ n)) l (𝓝 (∫ x, g x * ⟪x, t⟫ ^ 2 ∂ν)) by
    have h1 := H (fun x => f x - f 0) (by fun_prop) ⟨M₀ + M₀, fun x =>
      (abs_sub _ _).trans (add_le_add (hM₀ x) (hM₀ 0))⟩ (sub_self _)
    have e : ∀ {κ : Measure E}, Integrable (fun x : E => ‖x‖ ^ 2) κ →
        ∫ x, (f x - f 0) * ⟪x, t⟫ ^ 2 ∂κ = ∫ x, f x * ⟪x, t⟫ ^ 2 ∂κ - f 0 * ∫ x, ⟪x, t⟫ ^ 2 ∂κ :=
      fun {κ} h => by
        simp only [sub_mul]
        rw [integral_sub (integrable_mul_inner_sq h hf hM₀ t) ((integrable_inner_sq h t).const_mul _),
          integral_const_mul]
    simp only [e (hκ _), e hν] at h1
    have h2 := h1.add ((htot t).const_mul (f 0))
    convert! h2 using 2 <;> ring
  intro g hg ⟨M, hM⟩ hg0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set V := ∫ x, ⟪x, t⟫ ^ 2 ∂ν
  have hV : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose the radius of the far part
  obtain ⟨R, hR1, hR⟩ : ∃ R, 1 ≤ R ∧
      ∫ x, ramp R (R + 1) x * ⟪x, t⟫ ^ 2 ∂ν < ε / (8 * (M + 1)) := by
    have h1 : Tendsto (fun n : ℕ => ∫ x, ramp (n : ℝ) (n + 1) x * ⟪x, t⟫ ^ 2 ∂ν) atTop
        (𝓝 (∫ _ : E, (0 : ℝ) ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ⟪x, t⟫ ^ 2)
        (fun n => (integrable_mul_inner_sq hν (continuous_ramp _ _) (hr1 n) t).1)
        (integrable_inner_sq hν t) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) (hr1 n x)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
        rw [ramp_eq_zero (by linarith) hn, zero_mul]
    rw [integral_zero] at h1
    obtain ⟨n, h2, h3⟩ := ((h1.eventually_lt_const (show 0 < ε / (8 * (M + 1)) by positivity)).and
      (eventually_ge_atTop 1)).exists
    exact ⟨n, by exact_mod_cast h3, h2⟩
  -- cut off small values of `g`
  obtain ⟨c, hcV⟩ : ∃ c, c = C t t + V := ⟨_, rfl⟩
  set η := ε / (8 * (|c| + V + 1)) with hη_def
  have hη : 0 < η := by positivity
  set k : E → ℝ := fun x => g x - max (-η) (min η (g x)) with hk_def
  have hk : Continuous k := by fun_prop
  have hkM : ∀ x, |k x| ≤ M := fun x => by
    have h1 := abs_le.1 (hM x)
    rw [abs_le]; simp only [hk_def]
    rcases le_total η (g x) with h2 | h2 <;> rcases le_total (-η) (g x) with h3 | h3 <;>
      simp only [min_eq_left h2, min_eq_right h2, max_eq_right h3, max_eq_left h3,
        max_eq_right (show -η ≤ η by linarith)] <;> constructor <;> linarith
  have hkg : ∀ x, |g x - k x| ≤ η := fun x => by
    simp only [hk_def, sub_sub_cancel]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨δ, hδ, hkδ⟩ : ∃ δ > 0, ∀ x, ‖x‖ < δ → k x = 0 := by
    obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 hg 0 η hη
    refine ⟨δ, hδ, fun x hx => ?_⟩
    have h2 := h1 x (by simpa using hx)
    rw [hg0, Real.dist_eq, sub_zero] at h2
    have h3 := abs_lt.1 h2
    simp only [hk_def]
    rw [min_eq_right h3.2.le, max_eq_right h3.1.le, sub_self]
  have hmid := haway (fun x => k x * (1 - ramp R (R + 1) x) * ⟪x, t⟫ ^ 2)
    (by have := continuous_ramp (E := E) R (R + 1); fun_prop)
    ⟨M * ((R + 1) ^ 2 * ‖t‖ ^ 2), fun x => by
      rcases le_or_gt (R + 1) ‖x‖ with hx | hx
      · rw [ramp_eq_one (by linarith) hx]; simp; positivity
      · have h3 := ramp_nonneg R (R + 1) x
        have h4 := ramp_le_one R (R + 1) x
        rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - ramp R (R + 1) x by linarith),
          abs_of_nonneg (sq_nonneg ⟪x, t⟫), mul_assoc]
        refine mul_le_mul (hkM x) ?_ (mul_nonneg (by linarith) (sq_nonneg _)) hM0
        calc _ ≤ 1 * ⟪x, t⟫ ^ 2 := by gcongr; linarith
          _ ≤ ‖x‖ ^ 2 * ‖t‖ ^ 2 := by rw [one_mul]; exact hsq x
          _ ≤ _ := by gcongr⟩
    ⟨δ, hδ, fun x hx => by rw [hkδ x hx]; ring⟩
  -- the error of the cutoffs
  have herr : ∀ {κ : Measure E}, Integrable (fun x : E => ‖x‖ ^ 2) κ →
      |∫ x, g x * ⟪x, t⟫ ^ 2 ∂κ - ∫ x, k x * (1 - ramp R (R + 1) x) * ⟪x, t⟫ ^ 2 ∂κ| ≤
        η * ∫ x, ⟪x, t⟫ ^ 2 ∂κ + M * ∫ x, ramp R (R + 1) x * ⟪x, t⟫ ^ 2 ∂κ := fun {κ} h => by
    have i1 := integrable_mul_inner_sq h hg hM t
    have i2 : Integrable (fun x => k x * (1 - ramp R (R + 1) x) * ⟪x, t⟫ ^ 2) κ :=
      integrable_mul_inner_sq h (by have := continuous_ramp (E := E) R (R + 1); fun_prop) (M := M)
        (fun x => by
          have h3 := ramp_nonneg R (R + 1) x
          have h4 := ramp_le_one R (R + 1) x
          rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - ramp R (R + 1) x by linarith)]
          exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans (hkM x)) t
    have i3 := (integrable_inner_sq h t).const_mul η
    have i4 := (integrable_mul_inner_sq h (continuous_ramp R (R + 1)) (hr1 R) t).const_mul M
    rw [← integral_sub i1 i2, ← integral_const_mul, ← integral_const_mul, ← integral_add i3 i4]
    have i5 : Integrable (fun x => η * ⟪x, t⟫ ^ 2 + M * (ramp R (R + 1) x * ⟪x, t⟫ ^ 2)) κ := i3.add i4
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le i5 (ae_of_all _ fun x => ?_)
    have h3 := ramp_nonneg R (R + 1) x
    have h5 : |g x - k x * (1 - ramp R (R + 1) x)| ≤ η + M * ramp R (R + 1) x := by
      rw [show g x - k x * (1 - ramp R (R + 1) x) = (g x - k x) + k x * ramp R (R + 1) x by ring]
      refine (abs_add_le _ _).trans (add_le_add (hkg x) ?_)
      rw [abs_mul, abs_of_nonneg h3]
      gcongr; exact hkM x
    rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    calc _ ≤ (η + M * ramp R (R + 1) x) * ⟪x, t⟫ ^ 2 := by gcongr
      _ = _ := by ring
  have htot' := htot t
  rw [show C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν = c from hcV.symm] at htot'
  filter_upwards [Metric.tendsto_nhds.1 hmid (ε / 4) (by positivity),
    htot'.eventually_lt_const (show c < |c| + 1 by linarith [le_abs_self c]),
    (hfar R hR1).eventually_lt_const hR] with n h1 h2 h3
  rw [Real.dist_eq] at h1 ⊢
  have h4 := herr (hκ n)
  have h5 := herr hν
  have hMe : M * (ε / (8 * (M + 1))) ≤ ε / 8 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hc1 : η * (|c| + 1) + η * V = ε / 8 := by rw [hη_def]; field_simp; ring
  have h6 : η * ∫ x, ⟪x, t⟫ ^ 2 ∂(κ n) ≤ η * (|c| + 1) := by gcongr
  have h7 : M * ∫ x, ramp R (R + 1) x * ⟪x, t⟫ ^ 2 ∂(κ n) ≤ ε / 8 := le_trans (by gcongr) hMe
  have h8 : M * ∫ x, ramp R (R + 1) x * ⟪x, t⟫ ^ 2 ∂ν ≤ ε / 8 := le_trans (by gcongr) hMe
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h4 h5
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2]

end General

/-! ### Arrays -/

section Arrays

variable {μ : ι → J → Measure E} [∀ n j, IsProbabilityMeasure (μ n j)] {s : ι → Finset J}
  {Q : Measure E} {b : E} {C : E →L[ℝ] E →L[ℝ] ℝ} {ν : Measure E}

/-- For a null array of centered vectors whose second moments have bounded sums, the truncated means
are negligible. -/
theorem tendsto_sum_norm_clippedMean_sq (hnull : IsNullArray μ s l)
    (h2 : ∀ n, ∀ j ∈ s n, Integrable (fun x : E => ‖x‖ ^ 2) (μ n j))
    (h0 : ∀ n, ∀ j ∈ s n, ∫ x, x ∂(μ n j) = 0) {B : ℝ}
    (hB : ∀ᶠ n in l, ∑ j ∈ s n, ∫ x, ‖x‖ ^ 2 ∂(μ n j) ≤ B) :
    Tendsto (fun n => ∑ j ∈ s n, ‖clippedMean (μ n j)‖ ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hB, hnull.norm_clippedMean_le (ε / (2 * (|B| + 1))) (by positivity)] with n h3 h4
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun j _ => by positivity)]
  have h5 : ∀ j ∈ s n, ‖clippedMean (μ n j)‖ ≤ ∫ x, ‖x‖ ^ 2 ∂(μ n j) := fun j hj =>
    (norm_clippedMean_le_lindebergTerm (h2 n j hj) (integrable_of_integrable_sq (h2 n j hj))
      (h0 n j hj)).trans (setIntegral_le_integral (h2 n j hj) (ae_of_all _ fun x => by positivity))
  calc _ ≤ ∑ j ∈ s n, ε / (2 * (|B| + 1)) * ∫ x, ‖x‖ ^ 2 ∂(μ n j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [pow_two]
        exact mul_le_mul (h4 j hj) (h5 j hj) (norm_nonneg _) (by positivity)
    _ ≤ ε / (2 * (|B| + 1)) * |B| := by
        rw [← Finset.mul_sum]; gcongr; exact h3.trans (le_abs_self B)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg B]

/-- Truncated variances and truncated second moments have the same limits. -/
theorem sum_clippedVarianceAlong_eq (n : ι) (t : E) : ∑ j ∈ s n, Var[fun x => ⟪radialClip x, t⟫; μ n j] =
    ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂(∑ j ∈ s n, μ n j) - ∑ j ∈ s n, ⟪clippedMean (μ n j), t⟫ ^ 2 := by
  have hb : ∀ x : E, ‖⟪radialClip x, t⟫ ^ 2‖ ≤ ‖t‖ ^ 2 := fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ t).trans ?_) 2
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_radialClip_le_one x)
  rw [integral_rowSum (μ n) (s n) (by fun_prop) hb, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [variance_eq_sub (memLp_inner_radialClip _ _), inner_clippedMean]
  rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] [∀ n j, IsProbabilityMeasure (μ n j)] in
theorem tendsto_sum_inner_clippedMean_sq
    (h : Tendsto (fun n => ∑ j ∈ s n, ‖clippedMean (μ n j)‖ ^ 2) l (𝓝 0)) (t : E) :
    Tendsto (fun n => ∑ j ∈ s n, ⟪clippedMean (μ n j), t⟫ ^ 2) l (𝓝 0) := by
  refine squeeze_zero (fun n => Finset.sum_nonneg fun j _ => sq_nonneg _)
    (g := fun n => (∑ j ∈ s n, ‖clippedMean (μ n j)‖ ^ 2) * ‖t‖ ^ 2) (fun n => ?_)
    (by simpa using h.mul_const (‖t‖ ^ 2))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ t) 2

/-- **Limit theorem with converging variances** for null arrays of centered random vectors: the row
sums converge to a centered infinitely divisible law with second moments, together with their second
moments, iff the measures `∑ ⟪x, t⟫² μ n j (dx)` converge weakly to `C t t δ₀ + ⟪x, t⟫² ν(dx)`. -/
theorem tendsto_prod_charFun_and_variance_iff [l.IsCountablyGenerated] (hnull : IsNullArray μ s l)
    (h2 : ∀ n, ∀ j ∈ s n, Integrable (fun x : E => ‖x‖ ^ 2) (μ n j))
    (h0 : ∀ n, ∀ j ∈ s n, ∫ x, x ∂(μ n j) = 0) (hQ : HasLevyTriplet Q b C ν)
    (hQ2 : Integrable (fun x : E => ‖x‖ ^ 2) Q) (hQ0 : ∫ x, x ∂Q = 0) :
    ((∀ t, Tendsto (fun n => ∏ j ∈ s n, charFun (μ n j) t) l (𝓝 (charFun Q t))) ∧
      ∀ t, Tendsto (fun n => ∑ j ∈ s n, ∫ x, ⟪x, t⟫ ^ 2 ∂(μ n j)) l (𝓝 (∫ x, ⟪x, t⟫ ^ 2 ∂Q))) ↔
    TendstoSecondMoment (fun n => ∑ j ∈ s n, μ n j) l C ν := by
  have hν2 := hQ.integrable_sq_iff.1 hQ2
  have hvar : ∀ t, ∫ x, ⟪x, t⟫ ^ 2 ∂Q = C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν := fun t => by
    rw [hQ.integral_inner_sq hν2, hQ0]; simp
  have hb : b = -∫ x, (x - radialClip x) ∂ν := by
    have := hQ.integral_eq hν2
    rw [hQ0] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hκ : ∀ n, Integrable (fun x : E => ‖x‖ ^ 2) (∑ j ∈ s n, μ n j) := fun n =>
    integrable_finsetSum_measure.2 (h2 n)
  have hsum : ∀ n (f : E → ℝ), (∀ j ∈ s n, Integrable f (μ n j)) →
      ∫ x, f x ∂(∑ j ∈ s n, μ n j) = ∑ j ∈ s n, ∫ x, f x ∂(μ n j) := fun n f hf =>
    integral_finsetSum_measure hf
  have hmod : ∀ t, modifiedCovariance C ν t t = C t t + ∫ x, ⟪radialClip x, t⟫ ^ 2 ∂ν := fun t => by
    simp only [modifiedCovariance, pow_two]
  have h3 := tendsto_prod_charFun_iff (a := fun _ => (0 : E)) hnull hQ
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
    mul_one] at h3
  rw [h3]
  -- in both directions the sums of the second moments are bounded
  have hsq : (∀ t, Tendsto (fun n => ∫ x, ⟪x, t⟫ ^ 2 ∂(∑ j ∈ s n, μ n j)) l
      (𝓝 (C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν))) →
      Tendsto (fun n => ∑ j ∈ s n, ‖clippedMean (μ n j)‖ ^ 2) l (𝓝 0) := by
    intro h
    have h4 := tendsto_finsetSum Finset.univ fun i _ => h (stdOrthonormalBasis ℝ E i)
    have h5 : ∀ n, ∑ i, ∫ x, ⟪x, stdOrthonormalBasis ℝ E i⟫ ^ 2 ∂(∑ j ∈ s n, μ n j) =
        ∑ j ∈ s n, ∫ x, ‖x‖ ^ 2 ∂(μ n j) := fun n => by
      have := integral_mul_norm_sq (hκ n) (f := fun _ => 1) continuous_const (M := 1) (by simp)
      simp only [one_mul] at this
      rw [← this, hsum n _ (h2 n)]
    simp only [h5] at h4
    exact tendsto_sum_norm_clippedMean_sq hnull h2 h0 (h4.eventually_le_const (lt_add_one _))
  constructor
  · rintro ⟨h4, h5⟩
    simp only [hvar, ← hsum _ _ fun j hj => integrable_inner_sq (h2 _ j hj) _] at h5
    refine tendstoSecondMoment_of_away h4.away hκ hν2 (fun t => ?_) h5
    have h6 := (h4.cov t).add (tendsto_sum_inner_clippedMean_sq (hsq h5) t)
    simp only [sum_clippedVarianceAlong_eq, sub_add_cancel, add_zero, hmod] at h6
    exact h6
  · intro h
    have h5 : ∀ t, Tendsto (fun n => ∫ x, ⟪x, t⟫ ^ 2 ∂(∑ j ∈ s n, μ n j)) l
        (𝓝 (C t t + ∫ x, ⟪x, t⟫ ^ 2 ∂ν)) := fun t => by
      simpa using h t (fun _ => 1) continuous_const ⟨1, by simp⟩
    refine ⟨⟨?_, fun t => ?_, h.tendstoAwayFromZero hκ hν2⟩, fun t => ?_⟩
    · -- the drift: truncated means are minus the means of the excess
      suffices H : ∀ t : E, Tendsto (fun n => ⟪∑ j ∈ s n, clippedMean (μ n j) - 0, t⟫) l (𝓝 ⟪b, t⟫) by
        have h6 := tendsto_finsetSum Finset.univ fun i _ =>
          (H (stdOrthonormalBasis ℝ E i)).smul_const (stdOrthonormalBasis ℝ E i)
        have h7 : ∀ x : E, ∑ i, ⟪x, stdOrthonormalBasis ℝ E i⟫ • stdOrthonormalBasis ℝ E i = x :=
          fun x => by
            simp only [real_inner_comm (stdOrthonormalBasis ℝ E _) x]
            exact (stdOrthonormalBasis ℝ E).sum_repr' x
        simpa only [h7] using h6
      intro t
      have hc : Continuous fun x : E => ⟪x, t⟫ * (1 - (max 1 ‖x‖)⁻¹) / max 1 ‖x‖ ^ 2 := by
        have h6 : Continuous fun x : E => max 1 ‖x‖ := by fun_prop
        have h7 : ∀ x : E, max 1 ‖x‖ ≠ 0 := fun x => by positivity
        have h8 : Continuous fun x : E => (max 1 ‖x‖)⁻¹ := h6.inv₀ h7
        have h9 : Continuous fun x : E => ⟪x, t⟫ := by fun_prop
        exact (h9.mul (continuous_const.sub h8)).div (h6.pow 2) fun x => pow_ne_zero 2 (h7 x)
      have hin : ∀ x : E, ⟪x, t⟫ * (1 - (max 1 ‖x‖)⁻¹) / max 1 ‖x‖ ^ 2 * ‖x‖ ^ 2 =
          ⟪x - radialClip x, t⟫ := fun x => by
        have e : ⟪x - radialClip x, t⟫ = ⟪x, t⟫ * (1 - (max 1 ‖x‖)⁻¹) := by
          rw [inner_sub_left, radialClip, real_inner_smul_left]; ring
        rw [e]
        rcases le_total ‖x‖ 1 with hx | hx
        · rw [max_eq_left hx]; simp
        · have : 0 < ‖x‖ := by linarith
          rw [max_eq_right hx]; field_simp
      have hM : ∀ x : E, |⟪x, t⟫ * (1 - (max 1 ‖x‖)⁻¹) / max 1 ‖x‖ ^ 2| ≤ ‖t‖ := fun x => by
        have hm : 1 ≤ max 1 ‖x‖ := le_max_left _ _
        have hm0 : 0 < max 1 ‖x‖ := by linarith
        have h6 : (max 1 ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm
        have h7 : 0 < (max 1 ‖x‖)⁻¹ := by positivity
        rw [abs_div, abs_mul, abs_of_nonneg (show 0 ≤ 1 - (max 1 ‖x‖)⁻¹ by linarith),
          abs_of_pos (show 0 < max 1 ‖x‖ ^ 2 by positivity), div_le_iff₀ (by positivity)]
        calc _ ≤ ‖x‖ * ‖t‖ * 1 := by
              gcongr
              · exact abs_real_inner_le_norm x t
              · linarith
          _ ≤ max 1 ‖x‖ * ‖t‖ := by rw [mul_one]; gcongr; exact le_max_right _ _
          _ ≤ ‖t‖ * max 1 ‖x‖ ^ 2 := by nlinarith [norm_nonneg t, mul_nonneg (norm_nonneg t) hm0.le]
      have h6 := (h.norm_sq hκ hν2 hc hM).neg
      simp only [hin, inner_zero_left, zero_mul, zero_div, zero_add] at h6
      have hinner : ∀ {κ : Measure E}, Integrable (fun x : E => ‖x‖ ^ 2) κ →
          ∫ x, ⟪x - radialClip x, t⟫ ∂κ = ⟪∫ x, (x - radialClip x) ∂κ, t⟫ := fun {κ} hi => by
        rw [real_inner_comm, ← integral_inner (integrable_sub_radialClip hi)]
        simp only [real_inner_comm t]
      rw [hinner hν2, ← inner_neg_left, ← hb] at h6
      refine h6.congr fun n => ?_
      rw [hsum n _ fun j hj => (integrable_sub_radialClip (h2 n j hj)).inner_const t, sub_zero, sum_inner,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hinner (h2 n j hj), integral_sub (integrable_of_integrable_sq (h2 n j hj))
        (integrable_radialClip' _), h0 n j hj, zero_sub, inner_neg_left, neg_neg]
      rfl
    · -- the truncated variances
      have hc : Continuous fun x : E => (max 1 ‖x‖)⁻¹ ^ 2 :=
        ((by fun_prop : Continuous fun x : E => max 1 ‖x‖).inv₀ fun x => by positivity).pow 2
      have h6 := h t _ hc ⟨1, fun x => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_max_left _ _))⟩
      have e : ∀ x : E, (max 1 ‖x‖)⁻¹ ^ 2 * ⟪x, t⟫ ^ 2 = ⟪radialClip x, t⟫ ^ 2 := fun x => by
        rw [radialClip, real_inner_smul_left, mul_pow]
      simp only [e, norm_zero, max_eq_left zero_le_one, inv_one, one_pow, one_mul] at h6
      have h7 := h6.sub (tendsto_sum_inner_clippedMean_sq (hsq h5) t)
      simp only [sub_zero, ← sum_clippedVarianceAlong_eq, ← hmod] at h7
      exact h7
    · rw [hvar]
      refine (h5 t).congr fun n => hsum n _ fun j hj => integrable_inner_sq (h2 n j hj) t

end Arrays

end InfinitelyDivisible
