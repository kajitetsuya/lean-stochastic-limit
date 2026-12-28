/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.HallHeyde
import MartingaleLimit.StationaryCLT

/-!
# The random variance in limit theorems for stationary sequences

In the notation of `MartingaleLimit.StationaryCLT`, the limit theorems for `S n = ∑_{j < n} f ∘ T^j`
have the random variance `Q = E[D² | I]`, where `D` is the martingale approximation of `f` and `I` is the
invariant σ-field. This file expresses `Q` through `f`: `E[S n ^ 2 | I] / n → Q` in `L¹`. Here `I` need not
be contained in the σ-fields of the martingale, so orthogonality of the differences given `I` needs an
argument: the martingale `E[h | T^{-k} F₀]` of an invariant `h` is constant in `k`.

The results use only the `L²` size of `S n (f - D)`, not that of the maximum. Under this weaker
assumption the central limit theorem holds at a fixed time, which is the setting of Gordin's theorem;
compare Hall and Heyde (1980), Theorem 5.1.

## Main results

* `condExp_comap_iterate_of_invariant`: `E[h | T^{-k} F₀] = E[h | F₀]` for invariant `h`.
* `condExp_invariants_birkhoffSum_sq`: `E[S n ^ 2 | I] = n E[D² | I]` for martingale differences.
* `tendsto_eLpNorm_condExp_invariants_sq`: `E[S n ^ 2 | I] / n → E[D² | I]` in `L¹`.
* `stableTendsto_birkhoffSum_of_tendstoInMeasure`: the stable central limit theorem at a fixed time if
  `S n (f - D) = o(√n)` in probability.
* `exists_stableTendsto_of_maxwellWoodroofe`: the functional theorem under the Maxwell–Woodroofe
  condition, with `Q` identified as in Theorem 1.1 of Peligrad and Utev (2005).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

variable {Ω : Type*} {F₀ : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [IsProbabilityMeasure μ] {T : Ω → Ω}

/-- An invariant function has the same conditional mean given `T^{-k} F₀` for every `k`, even if it is
not measurable for any of these σ-fields. -/
theorem condExp_comap_iterate_of_invariant (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {h : Ω → ℝ} (hh : MemLp h 2 μ) (hinv : h ∘ T = h) (k : ℕ) :
    μ[h | F₀.comap T^[k]] =ᵐ[μ] μ[h | F₀] := by
  have hle : F₀.comap T^[k] ≤ mΩ := (comapIterateFiltration hm hT.measurable hF).le k
  have hk : h ∘ T^[k] = h := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ', ← Function.comp_assoc, hinv, ih
        ((comapIterateFiltration hm hT.measurable hF).le k)]
  set u := μ[h | F₀.comap T^[k]] with hu
  set v := μ[h | F₀] with hv
  have hu2 : MemLp u 2 μ := hh.condExp one_le_two
  have hv2 : MemLp v 2 μ := hh.condExp one_le_two
  have huv : u =ᵐ[μ] v ∘ T^[k] := by
    have h1 := condExp_comp_comap (hT.iterate k) hm (hh.integrable one_le_two)
    rwa [hk] at h1
  have h1 : ∫ ω, u ω ^ 2 ∂μ = ∫ ω, v ω ^ 2 ∂μ := by
    have h2 : ∫ ω, v (T^[k] ω) ^ 2 ∂μ = ∫ ω, v ω ^ 2 ∂μ := by
      have h3 := (hT.iterate k).map_eq
      conv_rhs => rw [← h3]
      rw [integral_map (hT.iterate k).aemeasurable (by
        rw [h3]; exact hv2.integrable_sq.aestronglyMeasurable)]
    rw [← h2]
    exact integral_congr_ae (huv.mono fun ω hω => by simp only [hω, Function.comp_apply])
  have hvu : Integrable (v * u) μ := hv2.integrable_mul hu2
  have h2 : ∫ ω, v ω * u ω ∂μ = ∫ ω, v ω ^ 2 ∂μ := by
    change ∫ ω, (v * u) ω ∂μ = _
    rw [← integral_condExp hm]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hvu
      (hu2.integrable one_le_two), condExp_condExp_of_le (f := h) (μ := μ) (le_comap_iterate hF k) hle]
      with ω h3 h4
    rw [h3, Pi.mul_apply, h4, sq]
  have h3 : ∫ ω, (u ω - v ω) ^ 2 ∂μ = 0 := by
    have hvu' : Integrable (fun ω => 2 * (v ω * u ω)) μ := hvu.const_mul 2
    have h4 : Integrable (fun ω => u ω ^ 2 - 2 * (v ω * u ω)) μ := hu2.integrable_sq.sub hvu'
    have e : ∀ ω, (u ω - v ω) ^ 2 = u ω ^ 2 - 2 * (v ω * u ω) + v ω ^ 2 := fun ω => by ring
    simp_rw [e]
    rw [integral_add h4 hv2.integrable_sq, integral_sub hu2.integrable_sq hvu', integral_const_mul,
      h1, h2]
    ring
  have h4 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (u ω - v ω))
    (hu2.sub hv2).integrable_sq).1 h3
  filter_upwards [h4] with ω hω
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)

/-- Stationary martingale differences are orthogonal given the invariant σ-field. -/
theorem integral_mul_birkhoffSum_mul_eq_zero (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {d : Ω → ℝ} (hdm : StronglyMeasurable[F₀.comap T] d) (hd : MemLp d 2 μ)
    (hd0 : μ[d | F₀] =ᵐ[μ] 0) {h : Ω → ℝ} (hh : MemLp h ∞ μ) (hinv : h ∘ T = h) (k : ℕ) :
    ∫ ω, h ω * (birkhoffSum T d k ω * d (T^[k] ω)) ∂μ = 0 := by
  have hh2 : MemLp h 2 μ := hh.mono_exponent le_top
  have hdk : MemLp (d ∘ T^[k]) 2 μ := hd.comp_measurePreserving (hT.iterate k)
  have hS := memLp_birkhoffSum hT hd k
  have hle := fun k => (comapIterateFiltration hm hT.measurable hF).le k
  have hdm' : ∀ j, StronglyMeasurable[F₀.comap T^[j + 1]] (d ∘ T^[j]) := fun j => by
    have h1 : StronglyMeasurable[(F₀.comap T).comap T^[j]] (d ∘ T^[j]) :=
      hdm.comp_measurable (comap_measurable _)
    rwa [MeasurableSpace.comap_comp, ← Function.iterate_succ'] at h1
  have hSm : StronglyMeasurable[F₀.comap T^[k]] (birkhoffSum T d k) := by
    rw [birkhoffSum_eq_sum]
    exact Finset.stronglyMeasurable_sum _ fun j hj =>
      (hdm' j).mono (comap_iterate_mono hF (Finset.mem_range.1 hj))
  set Z : Ω → ℝ := birkhoffSum T d k * d ∘ T^[k] with hZ
  have hZi : Integrable Z μ := hS.integrable_mul hdk
  have hZm : StronglyMeasurable[F₀.comap T^[k + 1]] Z :=
    (hSm.mono (comap_iterate_mono hF (Nat.le_succ k))).mul (hdm' k)
  set g := μ[h | F₀] with hg
  have hgi : MemLp g ∞ μ := hh.condExp le_top
  have hgS : MemLp (g * birkhoffSum T d k) 2 μ := by
    rw [mul_comm]; exact hS.mul hgi
  -- replace `h` with its conditional mean
  have h1 : ∫ ω, h ω * Z ω ∂μ = ∫ ω, g ω * Z ω ∂μ := by
    have hZh : Integrable (Z * h) μ := by
      exact memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hZi).mul (r := 1) hh)
    have h2 : ∫ ω, h ω * Z ω ∂μ = ∫ ω, (Z * h) ω ∂μ := by simp only [Pi.mul_apply, mul_comm]
    rw [h2, ← integral_condExp (hle (k + 1))]
    refine integral_congr_ae ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hZm hZh (hh2.integrable one_le_two),
      condExp_comap_iterate_of_invariant hT hm hF hh2 hinv (k + 1)] with ω h3 h4
    change μ[Z * h | F₀.comap T^[k + 1]] ω = _
    rw [h3, Pi.mul_apply, h4, mul_comm]
  change ∫ ω, h ω * Z ω ∂μ = 0
  rw [h1]
  have hint : Integrable (g * birkhoffSum T d k * d ∘ T^[k]) μ := hgS.integrable_mul hdk
  have h2 : (fun ω => g ω * Z ω) = g * birkhoffSum T d k * d ∘ T^[k] := by
    funext ω; simp only [hZ, Pi.mul_apply, mul_assoc]
  rw [h2, ← integral_condExp (show F₀.comap T^[k] ≤ mΩ from hle k)]
  have h3 := condExp_mul_of_stronglyMeasurable_left (m := F₀.comap T^[k])
    ((stronglyMeasurable_condExp.mono (le_comap_iterate hF k)).mul hSm) hint (hdk.integrable one_le_two)
  have h4 : μ[d ∘ T^[k] | F₀.comap T^[k]] =ᵐ[μ] 0 :=
    (condExp_comp_comap (hT.iterate k) hm (hd.integrable one_le_two)).trans
      ((hT.iterate k).quasiMeasurePreserving.ae_eq_comp hd0)
  rw [integral_congr_ae (h3.trans (h4.mono fun ω hω => by
    rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero] : _ =ᵐ[μ] fun _ => (0 : ℝ)))]
  simp

/-- The second moments of sums of stationary martingale differences on an invariant event. -/
theorem integral_mul_birkhoffSum_sq (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {d : Ω → ℝ} (hdm : StronglyMeasurable[F₀.comap T] d) (hd : MemLp d 2 μ)
    (hd0 : μ[d | F₀] =ᵐ[μ] 0) {h : Ω → ℝ} (hh : MemLp h ∞ μ) (hinv : h ∘ T = h) (n : ℕ) :
    ∫ ω, h ω * birkhoffSum T d n ω ^ 2 ∂μ = n * ∫ ω, h ω * d ω ^ 2 ∂μ := by
  have hint : ∀ {Z : Ω → ℝ}, Integrable Z μ → Integrable (fun ω => h ω * Z ω) μ := fun hZ =>
    memLp_one_iff_integrable.1 (by
      have h1 := (memLp_one_iff_integrable.2 hZ).mul (r := 1) hh
      rw [mul_comm] at h1
      exact h1)
  induction n with
  | zero => simp
  | succ k ih =>
    have hS := memLp_birkhoffSum hT hd k
    have hdk : MemLp (d ∘ T^[k]) 2 μ := hd.comp_measurePreserving (hT.iterate k)
    have hk : h ∘ T^[k] = h := by
      clear ih hS hdk
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ', ← Function.comp_assoc, hinv, ih]
    have h0 := integral_mul_birkhoffSum_mul_eq_zero hT hm hF hdm hd hd0 hh hinv k
    have h1 : ∫ ω, h ω * d (T^[k] ω) ^ 2 ∂μ = ∫ ω, h ω * d ω ^ 2 ∂μ := by
      have h3 := (hT.iterate k).map_eq
      conv_rhs => rw [← h3]
      rw [integral_map (hT.iterate k).aemeasurable (by
        rw [h3]; exact (hint hd.integrable_sq).aestronglyMeasurable)]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      change _ = (h ∘ T^[k]) ω * _
      rw [hk]
    have i1 : Integrable (fun ω => h ω * birkhoffSum T d k ω ^ 2) μ := hint hS.integrable_sq
    have i2 : Integrable (fun ω => 2 * (h ω * (birkhoffSum T d k ω * d (T^[k] ω)))) μ :=
      (hint (Z := fun ω => birkhoffSum T d k ω * d (T^[k] ω)) (hS.integrable_mul hdk)).const_mul 2
    have i3 : Integrable (fun ω => h ω * d (T^[k] ω) ^ 2) μ :=
      hint (Z := fun ω => d (T^[k] ω) ^ 2) hdk.integrable_sq
    have i12 : Integrable (fun ω => h ω * birkhoffSum T d k ω ^ 2 +
      2 * (h ω * (birkhoffSum T d k ω * d (T^[k] ω)))) μ := i1.add i2
    have e : ∀ ω, h ω * birkhoffSum T d (k + 1) ω ^ 2 = h ω * birkhoffSum T d k ω ^ 2 +
        2 * (h ω * (birkhoffSum T d k ω * d (T^[k] ω))) + h ω * d (T^[k] ω) ^ 2 := fun ω => by
      rw [birkhoffSum_succ_apply]; ring
    simp_rw [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, h0, h1, ih]
    push_cast; ring

/-- **Conditional variance given the invariant σ-field**: `E[S n ^ 2 | I] = n E[d² | I]` for stationary
martingale differences. -/
theorem condExp_invariants_birkhoffSum_sq (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {d : Ω → ℝ} (hdm : StronglyMeasurable[F₀.comap T] d) (hd : MemLp d 2 μ)
    (hd0 : μ[d | F₀] =ᵐ[μ] 0) (n : ℕ) :
    μ[fun ω => birkhoffSum T d n ω ^ 2 | MeasurableSpace.invariants T] =ᵐ[μ]
      fun ω => n * μ[fun ω => d ω ^ 2 | MeasurableSpace.invariants T] ω := by
  have hI : MeasurableSpace.invariants T ≤ mΩ := MeasurableSpace.invariants_le T
  have hSi := (memLp_birkhoffSum hT hd n).integrable_sq
  refine (ae_eq_condExp_of_forall_setIntegral_eq hI hSi
    (fun _ _ _ => (integrable_condExp.const_mul _).integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.const_mul _).aestronglyMeasurable).symm
  have hs' : MeasurableSet s := hI s hs
  have hh : MemLp (s.indicator fun _ => (1 : ℝ)) ∞ μ :=
    memLp_indicator_const ∞ hs'.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))
  have hinv : (s.indicator fun _ => (1 : ℝ)) ∘ T = s.indicator fun _ => (1 : ℝ) := by
    have h1 : T ⁻¹' s = s := hs.2
    funext ω
    have h2 : T ω ∈ s ↔ ω ∈ s := by rw [← mem_preimage, h1]
    by_cases h3 : ω ∈ s
    · simp [h3, h2.2 h3]
    · simp [h3, mt h2.1 h3]
  have h1 := integral_mul_birkhoffSum_sq hT hm hF hdm hd hd0 hh hinv n
  have e : ∀ Z : Ω → ℝ, ∫ ω, s.indicator (fun _ => (1 : ℝ)) ω * Z ω ∂μ = ∫ ω in s, Z ω ∂μ := fun Z => by
    rw [← integral_indicator hs']
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    by_cases h3 : ω ∈ s <;> simp [h3]
  rw [e, e] at h1
  rw [integral_const_mul, setIntegral_condExp hI hd.integrable_sq hs, h1]

/-- **Identification of the random variance.** If `S n (f - D)` is `o(√n)` in `L²` for stationary
martingale differences `D ∘ T^j`, then `E[S n (f) ^ 2 | I] / n → E[D² | I]` in `L¹`. -/
theorem tendsto_eLpNorm_condExp_invariants_sq (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f D : Ω → ℝ} (hf : MemLp f 2 μ) (hDm : StronglyMeasurable[F₀.comap T] D)
    (hD : MemLp D 2 μ) (hD0 : μ[D | F₀] =ᵐ[μ] 0)
    (hfD : Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T (f - D) n) 2 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => eLpNorm (fun ω =>
      (n : ℝ)⁻¹ * μ[fun ω => birkhoffSum T f n ω ^ 2 | MeasurableSpace.invariants T] ω -
        μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T] ω) 1 μ) atTop (𝓝 0) := by
  set a : ℕ → ℝ≥0∞ := fun n => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T (f - D) n) 2 μ
    with ha
  have hlim : Tendsto (fun n => a n * (a n + 2 * eLpNorm D 2 μ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => a n + 2 * eLpNorm D 2 μ) atTop (𝓝 (0 + 2 * eLpNorm D 2 μ)) :=
      hfD.add_const _
    have hne : 0 + 2 * eLpNorm D 2 μ ≠ ∞ := by
      rw [zero_add]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hD.eLpNorm_ne_top
    simpa using ENNReal.Tendsto.mul hfD (Or.inr hne) h1 (Or.inr ENNReal.zero_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hSf := memLp_birkhoffSum hT hf n
  have hSD := memLp_birkhoffSum hT hD n
  have hSfD := memLp_birkhoffSum hT (hf.sub hD) n
  have e1 : birkhoffSum T f n = birkhoffSum T (f - D) n + birkhoffSum T D n := by
    rw [← birkhoffSum_add_fun, sub_add_cancel]
  -- the difference is a conditional mean
  have h1 : (fun ω => (n : ℝ)⁻¹ * μ[fun ω => birkhoffSum T f n ω ^ 2 | MeasurableSpace.invariants T] ω -
      μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T] ω) =ᵐ[μ]
      (n : ℝ)⁻¹ • μ[fun ω => birkhoffSum T f n ω ^ 2 - birkhoffSum T D n ω ^ 2 |
        MeasurableSpace.invariants T] := by
    filter_upwards [condExp_invariants_birkhoffSum_sq hT hm hF hDm hD hD0 n,
      condExp_sub hSf.integrable_sq hSD.integrable_sq (MeasurableSpace.invariants T)] with ω h2 h3
    rw [Pi.smul_apply, smul_eq_mul]
    change _ = (n : ℝ)⁻¹ * μ[(fun ω => birkhoffSum T f n ω ^ 2) - fun ω => birkhoffSum T D n ω ^ 2 |
      MeasurableSpace.invariants T] ω
    rw [h3, Pi.sub_apply, h2]
    field_simp
  rw [eLpNorm_congr_ae h1, eLpNorm_const_smul]
  have h2 : (fun ω => birkhoffSum T f n ω ^ 2 - birkhoffSum T D n ω ^ 2) =
      birkhoffSum T (f - D) n • (birkhoffSum T f n + birkhoffSum T D n) := by
    funext ω
    have h3 := congrFun e1 ω
    simp only [Pi.add_apply] at h3
    simp only [Pi.smul_apply', Pi.add_apply, smul_eq_mul]
    rw [h3]; ring
  have h3 : eLpNorm (birkhoffSum T f n + birkhoffSum T D n) 2 μ ≤
      eLpNorm (birkhoffSum T (f - D) n) 2 μ + 2 * eLpNorm (birkhoffSum T D n) 2 μ := by
    rw [e1, add_assoc]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add le_rfl ?_)
    rw [two_mul]; exact eLpNorm_add_le one_le_two
  have hc : ‖(n : ℝ)⁻¹‖ₑ = (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) := by
    rw [← ENNReal.rpow_add _ _ (by exact_mod_cast (by omega : n ≠ 0)) (ENNReal.natCast_ne_top n),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
    norm_num [ENNReal.rpow_neg_one]
  have h4 : (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T D n) 2 μ = eLpNorm D 2 μ := by
    rw [eLpNorm_birkhoffSum_of_condExp_eq_zero hT hm hF hDm hD hD0, ← mul_assoc,
      rpow_neg_half_mul_rpow_half (by omega), one_mul]
  calc _ ≤ ‖(n : ℝ)⁻¹‖ₑ * (eLpNorm (birkhoffSum T (f - D) n) 2 μ *
        (eLpNorm (birkhoffSum T (f - D) n) 2 μ + 2 * eLpNorm (birkhoffSum T D n) 2 μ)) := by
        gcongr
        refine (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans ?_
        rw [h2]
        exact (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hSfD.aestronglyMeasurable
          (hSf.add hSD).aestronglyMeasurable).trans (mul_le_mul_right h3 _)
    _ = a n * (a n + 2 * ((n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T D n) 2 μ)) := by
        rw [hc]; simp only [ha]; ring
    _ = _ := by rw [h4]

omit [IsProbabilityMeasure μ] in
/-- A martingale approximation is, in particular, one at each fixed time. -/
theorem IsMartingaleApprox.tendsto_eLpNorm_birkhoffSum_sub (hT : MeasurePreserving T μ μ)
    {f D : Ω → ℝ} (hf : AEStronglyMeasurable f μ) (h : IsMartingaleApprox F₀ μ T f D) :
    Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * eLpNorm (birkhoffSum T (f - D) n) 2 μ)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.tendsto (fun _ => zero_le) fun n =>
    mul_le_mul_right (eLpNorm_birkhoffSum_le_maxNormBirkhoffSum hT (hf.sub h.memLp.aestronglyMeasurable) n) _

/-- **Central limit theorem for stationary sequences with a martingale approximation at a fixed time.**
If `S n (f - D) = o(√n)` in probability for stationary martingale differences `D ∘ T^j`, then
`S n (f) / √n` converges stably, relative to the full σ-field, to `N(0, Q)` with `Q = E[D² | I]`. -/
theorem stableTendsto_birkhoffSum_of_tendstoInMeasure (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f D : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hDm : StronglyMeasurable[F₀.comap T] D) (hD : MemLp D 2 μ) (hD0 : μ[D | F₀] =ᵐ[μ] 0)
    (hfD : TendstoInMeasure μ (fun (n : ℕ) ω => (√n)⁻¹ * birkhoffSum T (f - D) n ω) atTop 0)
    {Q : Ω → ℝ} (hQm : Measurable Q)
    (hQ : Q =ᵐ[μ] μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T]) :
    StableTendsto μ (fun (n : ℕ) ω => (√n)⁻¹ * birkhoffSum T f n ω) atTop
      (gaussianKernel (@measurable_const _ _ _ mΩ (0 : ℝ)) hQm) := by
  set ℱ := comapIterateFiltration hm hT.measurable hF with hℱ
  set X : ℕ → ℕ → Ω → ℝ := fun n j ω => (√n)⁻¹ * D (T^[j] ω) with hXdef
  have hX : ∀ n j, MemLp (X n j) 2 μ := fun n j =>
    (hD.comp_measurePreserving (hT.iterate j)).const_mul _
  have hXm : ∀ n j, StronglyMeasurable[ℱ (j + 1)] (X n j) := fun n j => by
    have h : ℱ (j + 1) = (F₀.comap T).comap T^[j] := by
      rw [MeasurableSpace.comap_comp, ← Function.iterate_succ']; rfl
    rw [h]
    exact (hDm.comp_measurable (comap_measurable T^[j])).const_mul _
  have hmd : ∀ n j, μ[X n j | ℱ j] =ᵐ[μ] 0 := fun n j => by
    refine (condExp_smul (√(n : ℝ))⁻¹ (D ∘ T^[j]) (ℱ j)).trans ?_
    filter_upwards [(condExp_comp_comap (hT.iterate j) hm (hD.integrable one_le_two)).trans
      ((hT.iterate j).quasiMeasurePreserving.ae_eq_comp hD0)] with ω hω
    have h1 : μ[D ∘ T^[j] | ℱ j] ω = 0 := hω
    simp [h1]
  have hsq : TendstoInMeasure μ (fun (n : ℕ) ω => ∑ j ∈ Finset.range n, X n j ω ^ 2) atTop Q := by
    refine tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_
    · exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hX n j).integrable_sq.aestronglyMeasurable
    · filter_upwards [tendsto_sum_sq_stationary hT hD 1, hQ] with ω h1 h2
      have e : ∀ n : ℕ, ⌊linearClock n 1⌋₊ = n := fun n => by
        rw [show linearClock n 1 = (n : ℝ) from mul_one _, Nat.floor_natCast]
      simp only [e] at h1
      rw [h2]; simpa using h1
  have hDs : StableTendsto μ (fun (n : ℕ) ω => (√n)⁻¹ * birkhoffSum T D n ω) atTop
      (gaussianKernel (@measurable_const _ _ _ mΩ (0 : ℝ)) hQm) := by
    have hlim : limitSigmaAlgebra (fun _ : ℕ => ℱ) atTop ≤ mΩ := limitSigmaAlgebra_le
    obtain ⟨Q', hQ', hQQ', h⟩ := exists_stableTendsto_of_nested_condLindebergL1 (ℱ := fun _ => ℱ)
      (K := fun n => n) hXm (fun n j => (hX n j).integrable one_le_two) hmd
      ((condLindeberg_stationary hT ℱ hD).condLindebergL1 hX) hsq fun _ _ => le_rfl
    have h2 := h.congr_kernel (κ' := gaussianKernel (@measurable_const _ _ _ mΩ (0 : ℝ)) hQm) (by
      filter_upwards [hQQ'] with ω hω
      rw [gaussianKernel_apply, gaussianKernel_apply, hω])
    have e : ∀ (n : ℕ) ω, (√n)⁻¹ * birkhoffSum T D n ω = ∑ j ∈ Finset.range n, X n j ω :=
      fun n ω => by simp only [birkhoffSum, Finset.mul_sum, hXdef]
    simpa only [e] using h2
  have hSm := fun {g : Ω → ℝ} (hg : AEStronglyMeasurable g μ) (n : ℕ) =>
    ((aestronglyMeasurable_birkhoffSum hT hg n).const_mul (√(n : ℝ))⁻¹).aemeasurable
  refine hDs.congr_of_sub le_rfl (hSm hD.aestronglyMeasurable) (hSm hf) (hfD.congr_left fun n =>
    ae_of_all _ fun ω => ?_)
  have e1 : birkhoffSum T f n = birkhoffSum T (f - D) n + birkhoffSum T D n := by
    rw [← birkhoffSum_add_fun, sub_add_cancel]
  simp only [e1, Pi.add_apply]; ring

/-- **Functional central limit theorem under the Maxwell–Woodroofe condition**, without ergodicity.
If `f` is square-integrable and `F₀`-measurable and the dyadic Maxwell–Woodroofe seminorm is finite,
then there is a random variable `Q ≥ 0`, measurable for the invariant σ-field `I`, with
`E[S n ^ 2 | I] / n → Q` in `L¹`, such that `t ↦ S (n t) / √n` converges stably, relative to the full
σ-field, to `t ↦ W (t Q)`, where the Brownian motion `W` is independent of the full σ-field. See
`maxwellWoodroofeNorm_ne_top` and `maxwellWoodroofeNorm_ne_top_of_condExp` for sufficient conditions, each of
which implies `E f = 0`, and Theorem 1.1 of Peligrad and Utev (2005). -/
theorem exists_stableTendsto_of_maxwellWoodroofe {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω' → ℝ} (hT : MeasurePreserving T μ μ) (hm : F₀ ≤ mΩ)
    (hF : F₀ ≤ F₀.comap T) {f : Ω → ℝ} (hfm : StronglyMeasurable[F₀] f) (hf : MemLp f 2 μ)
    (hΛ : maxwellWoodroofeNorm F₀ μ T f ≠ ∞) (hW : IsPreBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω', Continuous fun t => W t ω') :
    ∃ (Q : Ω → ℝ≥0) (hQm : Measurable Q), Measurable[MeasurableSpace.invariants T] Q ∧
      Integrable (fun ω => (Q ω : ℝ)) μ ∧
      Tendsto (fun n : ℕ => (∫ ω, birkhoffSum T f n ω ^ 2 ∂μ) / n) atTop (𝓝 (∫ ω, (Q ω : ℝ) ∂μ)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun ω => (n : ℝ)⁻¹ *
        μ[fun ω => birkhoffSum T f n ω ^ 2 | MeasurableSpace.invariants T] ω - Q ω) 1 μ) atTop (𝓝 0) ∧
      StableTendsto μ (birkhoffPath T f) atTop
        (timeChangeKernel P hWm hWc (measurable_scaleClock hQm) (continuous_scaleClock Q)) := by
  obtain ⟨D, hD⟩ := exists_isMartingaleApprox hT hm hF hfm hf hΛ
  set q := μ[fun ω => D ω ^ 2 | MeasurableSpace.invariants T] with hq
  have hinv : MeasurableSpace.invariants T ≤ mΩ := MeasurableSpace.invariants_le T
  have hqm : Measurable[MeasurableSpace.invariants T] fun ω => (q ω).toNNReal :=
    measurable_real_toNNReal.comp stronglyMeasurable_condExp.measurable
  have hQ : (fun ω => ((q ω).toNNReal : ℝ)) =ᵐ[μ] q := by
    filter_upwards [condExp_nonneg (μ := μ) (m := MeasurableSpace.invariants T)
      (ae_of_all _ fun ω => sq_nonneg (D ω))] with ω hω
    exact Real.coe_toNNReal _ hω
  refine ⟨fun ω => (q ω).toNNReal, hqm.mono hinv le_rfl, hqm, integrable_condExp.congr hQ.symm, ?_, ?_,
    hD.stableTendsto hT hm hF hf.aestronglyMeasurable hW hWm hWc (hqm.mono hinv le_rfl) hQ⟩
  · rw [integral_congr_ae hQ, hq, integral_condExp hinv]
    exact hD.tendsto_integral_sq hT hm hF hf
  refine (tendsto_eLpNorm_condExp_invariants_sq hT hm hF hf hD.stronglyMeasurable hD.memLp
    hD.condExp_eq_zero (hD.tendsto_eLpNorm_birkhoffSum_sub hT hf.aestronglyMeasurable)).congr fun n =>
      eLpNorm_congr_ae ?_
  filter_upwards [hQ] with ω hω
  rw [hω]

end MartingaleLimit
