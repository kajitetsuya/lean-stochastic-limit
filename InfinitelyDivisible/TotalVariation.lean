/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import InfinitelyDivisible.LocalLimit
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Convergence in total variation

Normalized sums attracted to a full stable law converge in total variation if and only if some
convolution power of the law of the summands is not singular (`AttractedTo.tendsto_tvDist_iff`).
For normal limits this is a theorem of Prokhorov.

The proof splits the convolution powers into a part with a bounded density, to which the argument
for densities applies, and a part whose mass decreases geometrically.
-/

open MeasureTheory Filter Set Module
open scoped Topology RealInnerProductSpace ENNReal

namespace InfinitelyDivisible

/-! ### Densities and total variation -/

section Scheffe

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The total variation distance of two measures with densities is at most the `L¹` distance of
the densities. -/
theorem tvDist_withDensity_le {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    tvDist (μ.withDensity fun x => ENNReal.ofReal (f x))
      (μ.withDensity fun x => ENNReal.ofReal (g x)) ≤ ∫ x, |f x - g x| ∂μ := by
  have := isFiniteMeasure_withDensity_ofReal hf.2
  have := isFiniteMeasure_withDensity_ofReal hg.2
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition (μ.withDensity fun x => ENNReal.ofReal (f x))
    (μ.withDensity fun x => ENNReal.ofReal (g x))
  have hr : ∀ {h : X → ℝ}, Integrable h μ → (∀ x, 0 ≤ h x) → ∀ {A : Set X}, MeasurableSet A →
      (μ.withDensity fun x => ENNReal.ofReal (h x)).real A = ∫ x in A, h x ∂μ := by
    intro h hh h0 A hA
    rw [Measure.real, withDensity_apply _ hA, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ h0) hh.1.restrict]
  have hm := hs.measurableSet
  have he := integral_add_compl hm (hf.sub hg).abs
  simp only [Pi.sub_apply] at he
  rw [hs.tvDist_eq, hr hf hf0 hm, hr hg hg0 hm, hr hf hf0 hm.compl, hr hg hg0 hm.compl,
    ← integral_sub hg.integrableOn hf.integrableOn, ← integral_sub hf.integrableOn hg.integrableOn,
    ← he]
  refine add_le_add (integral_mono (hg.sub hf).integrableOn (hf.sub hg).abs.integrableOn fun x => ?_)
    (integral_mono (hf.sub hg).integrableOn (hf.sub hg).abs.integrableOn fun x => le_abs_self _)
  beta_reduce
  rw [abs_sub_comm]; exact le_abs_self _

/-- **Scheffé's lemma**: densities that converge pointwise and in total mass converge in `L¹`. -/
theorem tendsto_integral_abs_sub {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ᶠ n in atTop, Integrable (f n) μ)
    (hg : Integrable g μ) (hf0 : ∀ᶠ n in atTop, ∀ x, 0 ≤ f n x)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hint : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n => ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ x, max (g x - f n x) 0 ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|) ?_ ?_ hg.abs ?_
    · filter_upwards [hf] with n hn using ((hg.sub hn).pos_part).1
    · filter_upwards [hf0] with n hn
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (hn x)).trans (le_abs_self _)) (abs_nonneg _)
    · refine ae_of_all _ fun x => ?_
      have := ((hlim x).const_sub (g x)).max (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
  have h2 := (hint.sub_const (∫ x, g x ∂μ)).add (h1.const_mul 2)
  simp only [sub_self, integral_zero, mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hf] with n hn
  have he := integral_add (hn.sub hg) ((hg.sub hn).pos_part.const_mul 2)
  simp only [Pi.sub_apply] at he
  rw [← integral_sub hn hg, ← integral_const_mul, ← he]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rcases le_total (f n x) (g x) with h | h
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

end Scheffe

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If characteristic functions converge in mean and the total masses converge, then the measures
converge in total variation. -/
theorem tendsto_tvDist_of_tendsto_integral {μ : ℕ → Measure E} [∀ n, IsFiniteMeasure (μ n)]
    {Q : Measure E} [IsFiniteMeasure Q] (hμ : ∀ᶠ n in atTop, Integrable (charFun (μ n)))
    (hQ : Integrable (charFun Q)) (hmass : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (Q.real univ)))
    (h : Tendsto (fun n => ∫ u, ‖charFun (μ n) u - charFun Q u‖) atTop (𝓝 0)) :
    Tendsto (fun n => tvDist (μ n) Q) atTop (𝓝 0) := by
  have hint : ∀ {ν : Measure E} [IsFiniteMeasure ν], Integrable (charFun ν) →
      Integrable (charFunDensity ν) ∧ ∫ x, charFunDensity ν x = ν.real univ := by
    intro ν _ hν
    have h1 : ∫⁻ x, ENNReal.ofReal (charFunDensity ν x) = ν univ := by
      conv_rhs => rw [eq_withDensity_charFunDensity hν, withDensity_apply _ .univ, Measure.restrict_univ]
    have h2 : Integrable (charFunDensity ν) := by
      refine ⟨(continuous_charFunDensity hν).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (charFunDensity_nonneg hν)), h1]
      exact measure_lt_top _ _
    refine ⟨h2, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (charFunDensity_nonneg hν)) h2.1, h1]; rfl
  have hlim := tendstoUniformly_charFunDensity_of_tendsto_integral hμ hQ h
  have h1 : Tendsto (fun n => ∫ x, |charFunDensity (μ n) x - charFunDensity Q x|) atTop (𝓝 0) := by
    refine tendsto_integral_abs_sub (hμ.mono fun n hn => (hint hn).1) (hint hQ).1
      (hμ.mono fun n hn => charFunDensity_nonneg hn) (fun x => hlim.tendsto_at x) ?_
    rw [(hint hQ).2]
    exact hmass.congr' (hμ.mono fun n hn => (hint hn).2.symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ => tvDist_nonneg) (hμ.mono fun n hn => ?_)
  conv_lhs => rw [eq_withDensity_charFunDensity hn, eq_withDensity_charFunDensity hQ]
  exact tvDist_withDensity_le (hint hn).1 (hint hQ).1 (charFunDensity_nonneg hn) (charFunDensity_nonneg hQ)

/-! ### Splitting convolution powers -/

omit [FiniteDimensional ℝ E] in
theorem charFun_measure_add (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : E) :
    charFun (μ + ν) t = charFun μ t + charFun ν t := by
  have h : ∀ ρ : Measure E, IsFiniteMeasure ρ →
      Integrable (fun x : E => Complex.exp (⟪x, t⟫ * Complex.I)) ρ := fun ρ _ =>
    (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  rw [charFun_apply, integral_add_measure (h μ inferInstance) (h ν inferInstance), charFun_apply,
    charFun_apply]

/-- The `k`-th convolution power of `ν + σ` is the sum of the terms with at most one factor `ν` and a
remainder `M`. -/
theorem exists_split {ν σ : Measure E} [IsFiniteMeasure ν] [IsFiniteMeasure σ] (k : ℕ) :
    ∃ S T M : Measure E, IsFiniteMeasure S ∧ IsFiniteMeasure T ∧ IsFiniteMeasure M ∧
      convPow (ν + σ) k = S + T + M ∧ (∀ t, charFun S t = charFun σ t ^ k) ∧
      (∀ t, charFun T t = k * charFun σ t ^ (k - 1) * charFun ν t) ∧
      ∀ t ρ, ‖charFun ν t‖ + ‖charFun σ t‖ ≤ ρ →
        ρ ^ 2 * ‖charFun M t‖ ≤ ‖charFun ν t‖ ^ 2 * (k ^ 2 * ρ ^ k) := by
  induction k with
  | zero =>
    refine ⟨Measure.dirac 0, 0, 0, inferInstance, inferInstance, inferInstance, by simp [convPow],
      fun t => by simp, fun t => by simp, fun t ρ _ => by simp⟩
  | succ k ih =>
    obtain ⟨S, T, M, _, _, _, h, hS, hT, hM⟩ := ih
    refine ⟨S.conv σ, T.conv σ + S.conv ν, M.conv (ν + σ) + T.conv ν, inferInstance, inferInstance,
      inferInstance, ?_, fun t => ?_, fun t => ?_, fun t ρ hρ => ?_⟩
    · rw [convPow, h, Measure.add_conv, Measure.add_conv, Measure.conv_add S, Measure.conv_add T]
      abel
    · rw [charFun_conv, hS, pow_succ]
    · rw [charFun_measure_add, charFun_conv, charFun_conv, hS, hT]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    · have h0 : 0 ≤ ρ := le_trans (by positivity) hρ
      have h1 := hM t ρ hρ
      have h2 : ρ * ‖charFun T t‖ ≤ ‖charFun ν t‖ * (k * ρ ^ k) := by
        rw [hT, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        rcases k with _ | k
        · simp
        · have : ‖charFun σ t‖ ≤ ρ := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hρ
          rw [Nat.add_sub_cancel]
          calc _ = ‖charFun ν t‖ * (((k + 1 : ℕ) : ℝ) * (ρ * ‖charFun σ t‖ ^ k)) := by ring
            _ ≤ ‖charFun ν t‖ * (((k + 1 : ℕ) : ℝ) * (ρ * ρ ^ k)) := by gcongr
            _ = _ := by ring
      rw [charFun_measure_add, charFun_conv, charFun_conv, charFun_measure_add]
      have h3 : ‖charFun M t * (charFun ν t + charFun σ t) + charFun T t * charFun ν t‖ ≤
          ‖charFun M t‖ * ρ + ‖charFun T t‖ * ‖charFun ν t‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        gcongr
        exact (norm_add_le _ _).trans hρ
      calc _ ≤ ρ ^ 2 * (‖charFun M t‖ * ρ + ‖charFun T t‖ * ‖charFun ν t‖) := by gcongr
        _ = ρ * (ρ ^ 2 * ‖charFun M t‖) + ρ * ‖charFun ν t‖ * (ρ * ‖charFun T t‖) := by ring
        _ ≤ ρ * (‖charFun ν t‖ ^ 2 * (k ^ 2 * ρ ^ k)) +
            ρ * ‖charFun ν t‖ * (‖charFun ν t‖ * (k * ρ ^ k)) := by gcongr
        _ = ‖charFun ν t‖ ^ 2 * ((k ^ 2 + k) * ρ ^ (k + 1)) := by ring
        _ ≤ _ := by
          push_cast
          gcongr
          nlinarith [k.cast_nonneg (α := ℝ)]

/-- A probability measure that is not singular dominates a nonzero measure with a bounded density. -/
theorem exists_le_of_not_mutuallySingular {π : Measure E} [IsFiniteMeasure π]
    (h : ¬ π ⟂ₘ volume) : ∃ ν : Measure E, ν ≠ 0 ∧ ν ≤ π ∧ ν ≤ (1 : ℝ≥0∞) • volume := by
  have hm : Measurable fun x => min (π.rnDeriv volume x) 1 :=
    (Measure.measurable_rnDeriv _ _).min measurable_const
  refine ⟨volume.withDensity fun x => min (π.rnDeriv volume x) 1, fun h0 => h ?_, ?_, ?_⟩
  · rw [← Measure.rnDeriv_eq_zero]
    rw [withDensity_eq_zero_iff hm.aemeasurable] at h0
    filter_upwards [h0] with x hx
    simpa using hx
  · exact (withDensity_mono (ae_of_all _ fun x => min_le_left _ _)).trans
      (Measure.withDensity_rnDeriv_le _ _)
  · rw [one_smul]
    conv_rhs => rw [← withDensity_one (μ := (volume : Measure E))]
    exact withDensity_mono (ae_of_all _ fun x => min_le_right _ _)

/-- Outside every neighborhood of the origin, the characteristic function of a nonzero measure with a
density is bounded away from the total mass. -/
theorem exists_bound_of_absolutelyContinuous {ν : Measure E} [IsFiniteMeasure ν] (h0 : ν ≠ 0)
    (hν : ν ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, 0 ≤ a ∧ a < ν.real univ ∧ ∀ t : E, ε ≤ ‖t‖ → ‖charFun ν t‖ ≤ a := by
  have : NeZero ν := ⟨h0⟩
  have hpos : 0 < ν.real univ := by simp [Measure.real, ENNReal.toReal_pos_iff, pos_iff_ne_zero, h0]
  set p := (ν univ)⁻¹ • ν
  have hp : IsProbabilityMeasure p := ⟨by
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (by simpa using h0) (measure_ne_top _ _)]⟩
  have hpv : p ≪ volume := (Measure.smul_absolutelyContinuous).trans hν
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := (CramerCondition.of_tendsto (tendsto_charFun_cocompact hpv)).exists_bound hε
  have he : ∀ t, charFun ν t = ν.real univ * charFun p t := fun t => by
    rw [charFun_apply, charFun_apply, integral_smul_measure, ENNReal.toReal_inv, Complex.real_smul,
      ← mul_assoc, ← Complex.ofReal_mul, ← Measure.real, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one,
      one_mul]
  refine ⟨ν.real univ * κ, by positivity, mul_lt_of_lt_one_right hpos hκ1, fun t ht => ?_⟩
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  gcongr
  exact hκ t ht

theorem tendsto_inv_pow_mul_div {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hratio : Tendsto (fun n => r (n + 1) / r n) atTop (𝓝 1)) (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) {m : ℕ} (hm : m ≠ 0) :
    Tendsto (fun n => (r n ^ d)⁻¹ * (((n / m : ℕ) + 1 : ℝ) ^ 2 * ρ ^ (n / m))) atTop (𝓝 0) := by
  set q := √ρ
  have hq0 : 0 < q := Real.sqrt_pos.2 hρ
  have hq1 : q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hρ1
  have hqq : q ^ 2 = ρ := Real.sq_sqrt hρ.le
  set κ := q ^ ((m : ℝ)⁻¹)
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hq0 _
  have hκ1 : κ < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hκm : κ ^ m = q := Real.rpow_inv_natCast_pow hq0.le hm
  -- the polynomial factor
  obtain ⟨B, hB⟩ : ∃ B, ∀ k : ℕ, ((k : ℝ) + 1) ^ 2 * q ^ k ≤ B := by
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq0.le hq1
    have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_mul q⁻¹
    have h3 : Tendsto (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * q ^ k) atTop (𝓝 (q⁻¹ * 0)) := by
      refine h2.congr fun k => ?_
      simp only [Function.comp_apply]; push_cast; rw [pow_succ q]; field_simp
    obtain ⟨B, hB⟩ := h3.bddAbove_range
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0)
  have h1 := (tendsto_inv_pow_mul_geometric hr hratio d hκ0.le hκ1).const_mul (B * (κ ^ m)⁻¹)
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => by have := hr n; positivity) (fun n => ?_) h1
  have h2 : q ^ (n / m) ≤ (κ ^ m)⁻¹ * κ ^ n := by
    have h3 : κ ^ n = q ^ (n / m) * κ ^ (n % m) := by
      conv_lhs => rw [← Nat.div_add_mod n m, pow_add, pow_mul, hκm]
    rw [h3, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_of_le_one hκ0.le hκ1.le (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)).le
  have h4 := hr n
  calc _ = (r n ^ d)⁻¹ * ((((n / m : ℕ) + 1 : ℝ) ^ 2 * q ^ (n / m)) * q ^ (n / m)) := by
        rw [← hqq, ← pow_mul, mul_comm 2, pow_mul]; ring
    _ ≤ (r n ^ d)⁻¹ * (B * ((κ ^ m)⁻¹ * κ ^ n)) := by gcongr; exact hB _
    _ = _ := by ring

instance isFiniteMeasure_affineLaw (μ : Measure E) [IsFiniteMeasure μ] (r : ℝ) (c : E) :
    IsFiniteMeasure (affineLaw μ r c) := by unfold affineLaw; infer_instance

omit [FiniteDimensional ℝ E] in
theorem affineLaw_add (μ ν : Measure E) (r : ℝ) (c : E) :
    affineLaw (μ + ν) r c = affineLaw μ r c + affineLaw ν r c :=
  Measure.map_add _ _ (measurable_affine r c)

omit [FiniteDimensional ℝ E] in
theorem measureReal_affineLaw_univ (μ : Measure E) (r : ℝ) (c : E) :
    (affineLaw μ r c).real univ = μ.real univ := by
  rw [affineLaw, map_measureReal_apply (measurable_affine r c) .univ, preimage_univ]

theorem measureReal_conv_univ (μ ν : Measure E) [IsFiniteMeasure μ] [IsProbabilityMeasure ν] :
    (μ.conv ν).real univ = μ.real univ := by
  have h := charFun_conv (μ := μ) (ν := ν) (0 : E)
  simp only [charFun_zero, probReal_univ, Complex.ofReal_one, mul_one] at h
  exact Complex.ofReal_injective h

/-! ### The theorem -/

variable {P Q : Measure E} [IsProbabilityMeasure P] {r : ℕ → ℝ} {c : ℕ → E}

/-- Normalized sums converge in total variation if some convolution power of the summands is not
singular. -/
theorem AttractedTo.tendsto_tvDist [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) {m : ℕ}
    (hm : ¬ convPow P m ⟂ₘ volume) :
    Tendsto (fun n => tvDist (affineLaw (convPow P n) (r n) (c n)) Q) atTop (𝓝 0) := by
  have := hQ.isProbabilityMeasure
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (mutuallySingular_dirac 0 volume)
  obtain ⟨ν, hν0, hνP, hνv⟩ := exists_le_of_not_mutuallySingular hm
  have hνf : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hνP
  set σ := convPow P m - ν
  have hσ : ν + σ = convPow P m := by rw [add_comm]; exact Measure.sub_add_cancel_of_le hνP
  have hσf : IsFiniteMeasure σ := isFiniteMeasure_of_le (convPow P m) (hσ ▸ Measure.le_add_left le_rfl)
  have hac : ν ≪ volume := (Measure.absolutelyContinuous_of_le hνv).trans Measure.smul_absolutelyContinuous
  have hmass : ν.real univ + σ.real univ = 1 := by
    rw [← measureReal_add_apply, hσ, probReal_univ]
  have hνpos : 0 < ν.real univ := by simp [Measure.real, ENNReal.toReal_pos_iff, pos_iff_ne_zero, hν0]
  have hsq := integrable_norm_charFun_sq ENNReal.one_ne_top hνv
  obtain ⟨ε, hε, hconv⟩ := h.exists_tendsto_integral_indicator hr hQ hf
  replace hconv := hconv ε hε le_rfl
  obtain ⟨a, ha0, ha1, ha⟩ := exists_bound_of_absolutelyContinuous hν0 hac hε
  set ρ := max (a + σ.real univ) (1 / 2)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := max_lt (by linarith) (by norm_num)
  have hσρ : σ.real univ ≤ ρ := le_max_of_le_left (by linarith)
  choose S T M hS hT hM hsplit cS cT cM using fun k => exists_split (ν := ν) (σ := σ) k
  -- the part with a density and the negligible part
  set M' : ℕ → Measure E := fun n => (M (n / m)).conv (convPow P (n % m))
  set R' : ℕ → Measure E := fun n => (S (n / m) + T (n / m)).conv (convPow P (n % m))
  have hP : ∀ n, convPow P n = R' n + M' n := fun n => by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have h1 := congrArg (fun μ => charFun μ t) (hsplit (n / m))
    simp only [hσ, charFun_convPow, charFun_measure_add] at h1
    rw [charFun_measure_add, charFun_conv, charFun_conv, charFun_measure_add, ← add_mul, ← h1,
      charFun_convPow, charFun_convPow, ← pow_mul, ← pow_add, Nat.div_add_mod]
  set M'' : ℕ → Measure E := fun n => affineLaw (M' n) (r n) (c n)
  set R'' : ℕ → Measure E := fun n => affineLaw (R' n) (r n) (c n)
  have hP' : ∀ n, affineLaw (convPow P n) (r n) (c n) = R'' n + M'' n := fun n => by
    rw [hP, affineLaw_add]
  set w : ℕ → ℝ := fun n => ((n / m : ℕ) + 1 : ℝ) ^ 2 * ρ ^ (n / m)
  have hw0 : ∀ n, 0 ≤ w n := fun n => by positivity
  have hσ0 : 0 ≤ σ.real univ := measureReal_nonneg
  have hR : ∀ n, (R'' n).real univ ≤ ρ⁻¹ * w n := fun n => by
    set k := n / m
    have h1 : (R'' n).real univ = σ.real univ ^ k + k * σ.real univ ^ (k - 1) * ν.real univ := by
      rw [measureReal_affineLaw_univ, measureReal_conv_univ, measureReal_add_apply]
      have hS0 := cS k 0
      have hT0 := cT k 0
      simp only [charFun_zero] at hS0 hT0
      norm_cast at hS0 hT0
      rw [hS0, hT0]
    rw [h1, inv_mul_eq_div, le_div_iff₀ hρ0]
    have h2 : k * σ.real univ ^ (k - 1) * ρ ≤ k * ρ ^ k := by
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc]; gcongr
    have h3 : σ.real univ ^ k ≤ ρ ^ k := pow_le_pow_left₀ hσ0 hσρ _
    have h4 : 0 ≤ ρ ^ k := by positivity
    have h5 : 0 ≤ k * σ.real univ ^ (k - 1) * ρ := by positivity
    calc _ = σ.real univ ^ k * ρ + (k * σ.real univ ^ (k - 1) * ρ) * ν.real univ := by ring
      _ ≤ ρ ^ k * 1 + (k * ρ ^ k) * 1 := by gcongr; linarith
      _ ≤ w n := by
        simp only [w]
        nlinarith [mul_nonneg k.cast_nonneg h4, mul_nonneg (sq_nonneg (k : ℝ)) h4]
  have hratio := h.tendsto_ratio hf.isNondegenerate hr
  have hw := tendsto_inv_pow_mul_div hr hratio (finrank ℝ E) hρ0 hρ1 hm0
  have hw' : Tendsto w atTop (𝓝 0) := by
    simpa using tendsto_inv_pow_mul_div hr hratio 0 hρ0 hρ1 hm0
  have hRlim : Tendsto (fun n => (R'' n).real univ) atTop (𝓝 0) :=
    squeeze_zero (fun n => measureReal_nonneg) hR (by simpa using hw'.const_mul ρ⁻¹)
  have hM'' : ∀ n u, ‖charFun (M'' n) u‖ ≤ ‖charFun (M (n / m)) (r n • u)‖ := fun n u => by
    rw [norm_charFun_affineLaw, charFun_conv, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one _)
  have hint : ∀ n, Integrable (charFun (M'' n)) := fun n => by
    refine ((hsq.comp_smul (hr n).ne').mul_const (((n / m : ℕ) : ℝ) ^ 2 * 1 ^ (n / m))).mono'
      continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u => ?_)
    have h1 := cM (n / m) (r n • u) 1
      ((add_le_add (norm_charFun_le _) (norm_charFun_le _)).trans hmass.le)
    rw [one_pow, one_mul] at h1
    exact (hM'' n u).trans h1
  have hQi := hQ.integrable_charFun hf
  have hmassM : Tendsto (fun n => (M'' n).real univ) atTop (𝓝 (Q.real univ)) := by
    rw [probReal_univ]
    have h1 := hRlim.const_sub 1
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    have h2 : (R'' n).real univ + (M'' n).real univ = 1 := by
      rw [← measureReal_add_apply, ← hP', probReal_univ]
    linarith
  set V := volume.real (Metric.closedBall (0 : E) ε)
  set J := ∫ t, ‖charFun ν t‖ ^ 2
  have hmain : Tendsto (fun n => ∫ u, ‖charFun (M'' n) u - charFun Q u‖) atTop (𝓝 0) := by
    have hup := hconv.add (hw.const_mul (V * ρ⁻¹ + (ρ ^ 2)⁻¹ * J))
    rw [mul_zero, add_zero] at hup
    refine squeeze_zero (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hup
    set D := {u : E | ‖r n • u‖ ≤ ε}
    have hDe : D = (r n • ·) ⁻¹' Metric.closedBall (0 : E) ε := by
      ext u; simp [D]
    have hDm : MeasurableSet D := (isClosed_le (by fun_prop) continuous_const).measurableSet
    have hDv : volume D = ENNReal.ofReal ((r n ^ finrank ℝ E)⁻¹) *
        volume (Metric.closedBall (0 : E) ε) := by
      rw [hDe, Measure.addHaar_preimage_smul _ (hr n).ne', abs_of_nonneg]
      have := hr n; positivity
    have hDf : volume D ≠ ⊤ := by
      rw [hDv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
    have hDr : volume.real D = (r n ^ finrank ℝ E)⁻¹ * V := by
      have := hr n
      rw [Measure.real, hDv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]; rfl
    set φ := charFun (affineLaw (convPow P n) (r n) (c n))
    have i1 : Integrable fun u => ‖D.indicator φ u - charFun Q u‖ := by
      refine (Integrable.sub ?_ hQi).norm
      refine (integrable_indicator_iff hDm).2 (Measure.integrableOn_of_bounded (M := 1) hDf
        continuous_charFun.aestronglyMeasurable (ae_of_all _ fun u => norm_charFun_le_one u))
    have i2 : Integrable (D.indicator fun _ : E => ρ⁻¹ * w n) :=
      (integrable_indicator_iff hDm).2 (integrableOn_const hDf)
    have i3 : Integrable fun u => (ρ ^ 2)⁻¹ * w n * ‖charFun ν (r n • u)‖ ^ 2 :=
      (hsq.comp_smul (hr n).ne').const_mul _
    calc ∫ u, ‖charFun (M'' n) u - charFun Q u‖
        ≤ ∫ u, ((‖D.indicator φ u - charFun Q u‖ + D.indicator (fun _ => ρ⁻¹ * w n) u) +
            (ρ ^ 2)⁻¹ * w n * ‖charFun ν (r n • u)‖ ^ 2) := by
          refine integral_mono ((hint n).sub hQi).norm ((i1.add i2).add i3) fun u => ?_
          have hφ : φ u = charFun (R'' n) u + charFun (M'' n) u := by
            rw [← charFun_measure_add, ← hP']
          have hlast : 0 ≤ (ρ ^ 2)⁻¹ * w n * ‖charFun ν (r n • u)‖ ^ 2 := by
            have := hw0 n; positivity
          beta_reduce
          by_cases hu : u ∈ D
          · rw [indicator_of_mem hu, indicator_of_mem hu]
            have h1 : charFun (M'' n) u - charFun Q u = (φ u - charFun Q u) - charFun (R'' n) u := by
              rw [hφ]; ring
            have h2 := norm_sub_le (φ u - charFun Q u) (charFun (R'' n) u)
            have h3 := (norm_charFun_le (μ := R'' n) u).trans (hR n)
            rw [h1]; linarith
          · rw [indicator_of_notMem hu, indicator_of_notMem hu, zero_sub, norm_neg, add_zero]
            have h1 : ‖charFun ν (r n • u)‖ + ‖charFun σ (r n • u)‖ ≤ ρ :=
              (add_le_add (ha _ (not_le.1 hu).le) (norm_charFun_le _)).trans (le_max_left _ _)
            have h2 := cM (n / m) (r n • u) ρ h1
            have h3 : ‖charFun (M'' n) u‖ ≤ (ρ ^ 2)⁻¹ * w n * ‖charFun ν (r n • u)‖ ^ 2 := by
              refine (hM'' n u).trans ?_
              rw [mul_assoc, inv_mul_eq_div, le_div_iff₀' (by positivity)]
              refine h2.trans ?_
              rw [mul_comm]
              simp only [w]
              gcongr
              linarith
            refine (norm_sub_le _ _).trans ?_
            linarith
      _ = _ := by
          have e1 := integral_add (i1.add i2) i3
          have e2 := integral_add i1 i2
          simp only [Pi.add_apply] at e1
          rw [e1, e2, integral_indicator hDm,
            setIntegral_const, hDr, integral_const_mul,
            Measure.integral_comp_smul_of_nonneg volume (fun t => ‖charFun ν t‖ ^ 2) (r n)
              (hR := (hr n).le), smul_eq_mul, smul_eq_mul]
          ring
  have hfin := tendsto_tvDist_of_tendsto_integral (Eventually.of_forall hint) hQi hmassM hmain
  have hsum := hRlim.add hfin
  rw [add_zero] at hsum
  refine squeeze_zero (fun n => tvDist_nonneg) (fun n => ?_) hsum
  refine (tvDist_triangle _ (M'' n) _).trans (add_le_add_left (le_of_eq ?_) _)
  rw [hP', tvDist_of_ge (Measure.le_add_left le_rfl), measureReal_add_apply]
  ring

/-- **Convergence in total variation**: normalized sums attracted to a full stable law converge in
total variation if and only if some convolution power of the summands is not singular. -/
theorem AttractedTo.tendsto_tvDist_iff [Nontrivial E] (h : AttractedTo P Q r c)
    (hr : ∀ n, 0 < r n) (hQ : IsStable Q) (hf : IsFull Q) :
    Tendsto (fun n => tvDist (affineLaw (convPow P n) (r n) (c n)) Q) atTop (𝓝 0) ↔
      ∃ m, ¬ convPow P m ⟂ₘ volume := by
  refine ⟨fun h1 => ?_, fun ⟨m, hm⟩ => h.tendsto_tvDist hr hQ hf hm⟩
  by_contra! hs
  have := hQ.isProbabilityMeasure
  have hQv : Q ≪ volume := by
    rw [eq_withDensity_charFunDensity (hQ.integrable_charFun hf)]
    exact withDensity_absolutelyContinuous _ _
  have h2 : ∀ n, tvDist (affineLaw (convPow P n) (r n) (c n)) Q = 2 := fun n => by
    have he : MeasurableEmbedding fun x : E => r n • x + c n :=
      ((Homeomorph.smulOfNeZero (r n) (hr n).ne').trans
        (Homeomorph.addRight (c n))).measurableEmbedding
    have h3 := he.mutuallySingular_map (hs n)
    have h4 : volume ≪ (volume : Measure E).map fun x : E => r n • x + c n := by
      refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
      rw [Measure.map_apply (measurable_affine _ _) hA] at h0
      have h5 : (fun x : E => r n • x + c n) ⁻¹' A = (r n • ·) ⁻¹' ((· + c n) ⁻¹' A) := rfl
      rw [h5, Measure.addHaar_preimage_smul _ (hr n).ne', measure_preimage_add_right, mul_eq_zero] at h0
      refine h0.resolve_left ?_
      have := hr n
      simp only [ENNReal.ofReal_eq_zero, not_le]
      positivity
    have h6 : affineLaw (convPow P n) (r n) (c n) ⟂ₘ Q :=
      Measure.MutuallySingular.mono_ac h3 Measure.AbsolutelyContinuous.rfl (hQv.trans h4)
    rw [tvDist_of_mutuallySingular h6, probReal_univ, probReal_univ]; norm_num
  simp only [h2, tendsto_const_nhds_iff] at h1
  norm_num at h1

end InfinitelyDivisible
