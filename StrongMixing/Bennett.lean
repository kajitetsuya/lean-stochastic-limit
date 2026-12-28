/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.Exponential
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

/-!
# Bennett's maximal inequality

For independent variables bounded above by `K`, with sums of second moments at most `v`, the centered
partial sums ever exceed `x` with probability at most `exp (- (v / K²) h (x K / v))`, where
`h u = (1 + u) log (1 + u) - u`. The variables need not be centered or bounded below
(Rio 2017, Theorem B.1).

## Main results

* `exp_sub_one_sub_le`: `e^y - 1 - y ≤ (y / u)² (e^u - 1 - u)` for `y ≤ u`.
* `measureReal_exists_le_sum_le_bennett`: Bennett's inequality.
* `measureReal_exists_le_sum_le_rpow`: the consequence `(1 + x K / v)^(- x / (2 K))`.
* `measureReal_exists_le_abs_sum_le_rpow`: the two-sided version.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set MartingaleLimit

namespace StrongMixing

theorem hasSum_exp_sub (x : ℝ) :
    HasSum (fun k : ℕ => x ^ (k + 2) / (k + 2).factorial) (Real.exp x - 1 - x) := by
  have h1 : HasSum (fun k : ℕ => x ^ k / k.factorial) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 := (hasSum_nat_add_iff' 2).2 h1
  simpa [Finset.sum_range_succ, sub_sub] using h2

/-- The function `(e^y - 1 - y) / y²` is increasing. -/
theorem exp_sub_one_sub_le {y u : ℝ} (hu : 0 < u) (hy : y ≤ u) :
    Real.exp y - 1 - y ≤ y ^ 2 * ((Real.exp u - 1 - u) / u ^ 2) := by
  have hhalf : 1 / 2 ≤ (Real.exp u - 1 - u) / u ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := Real.quadratic_le_exp_of_nonneg hu.le
    linarith
  rcases le_total y 0 with h | h
  · have h1 := (abs_le.1 (abs_exp_neg_sub_one_add_le (x := -y) (by linarith))).2
    rw [neg_neg] at h1
    nlinarith [sq_nonneg y]
  · have h1 := hasSum_exp_sub y
    have h2 := (hasSum_exp_sub u).mul_left ((y / u) ^ 2)
    have h3 : y ^ 2 * ((Real.exp u - 1 - u) / u ^ 2) = (y / u) ^ 2 * (Real.exp u - 1 - u) := by
      rw [div_pow]; ring
    rw [h3]
    refine hasSum_le (fun k => ?_) h1 h2
    have h4 : y ^ (k + 2) ≤ (y / u) ^ 2 * u ^ (k + 2) := by
      have h5 : (y / u) ^ 2 * u ^ (k + 2) = y ^ 2 * u ^ k := by rw [div_pow, pow_add]; field_simp
      rw [h5, pow_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hy k) (sq_nonneg y)
    rw [← mul_div_assoc]
    gcongr

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_exp_of_le {X : Ω → ℝ} (hX : Measurable X) {c : ℝ} (hc : ∀ ω, X ω ≤ c) :
    Integrable (fun ω => Real.exp (X ω)) μ :=
  Integrable.of_bound (Real.measurable_exp.comp hX).aestronglyMeasurable (Real.exp c)
    (.of_forall fun ω => by rw [Real.norm_eq_abs, Real.abs_exp]; exact Real.exp_le_exp.2 (hc ω))

/-- The exponential moment of a centered variable that is bounded above. -/
theorem integral_exp_sub_le {X : Ω → ℝ} (hX : Measurable X) (hX2 : MemLp X 2 μ) {K t : ℝ} (hK : 0 < K)
    (ht : 0 < t) (hXK : ∀ ω, X ω ≤ K) :
    ∫ ω, Real.exp (t * (X ω - ∫ ω, X ω ∂μ)) ∂μ ≤
      Real.exp ((Real.exp (t * K) - 1 - t * K) / K ^ 2 * ∫ ω, X ω ^ 2 ∂μ) := by
  set c := ∫ ω, X ω ∂μ with hc
  set ψ := (Real.exp (t * K) - 1 - t * K) / K ^ 2 with hψ
  have hXi : Integrable X μ := hX2.integrable one_le_two
  have hb : ∀ ω, Real.exp (t * X ω) ≤ 1 + t * X ω + ψ * X ω ^ 2 := fun ω => by
    have h1 := exp_sub_one_sub_le (y := t * X ω) (u := t * K) (by positivity)
      (mul_le_mul_of_nonneg_left (hXK ω) ht.le)
    have h2 : (t * X ω) ^ 2 * ((Real.exp (t * K) - 1 - t * K) / (t * K) ^ 2) = ψ * X ω ^ 2 := by
      rw [hψ]; field_simp
    linarith
  have hi1 : Integrable (fun ω => 1 + t * X ω) μ := (integrable_const 1).add (hXi.const_mul t)
  have hi2 : Integrable (fun ω => ψ * X ω ^ 2) μ := hX2.integrable_sq.const_mul ψ
  have h1 : ∫ ω, Real.exp (t * X ω) ∂μ ≤ 1 + t * c + ψ * ∫ ω, X ω ^ 2 ∂μ := by
    refine (integral_mono (integrable_exp_of_le (hX.const_mul t) (c := t * K) fun ω =>
      mul_le_mul_of_nonneg_left (hXK ω) ht.le) (hi1.add hi2) hb).trans (le_of_eq ?_)
    have h2 := integral_add hi1 hi2
    have h3 := integral_add (integrable_const (μ := μ) (1 : ℝ)) (hXi.const_mul t)
    simp only [Pi.add_apply] at h2 ⊢
    rw [h2, h3, integral_const_mul, integral_const_mul]
    simp [hc]
  have h2 : ∀ ω, Real.exp (t * (X ω - c)) = Real.exp (-(t * c)) * Real.exp (t * X ω) := fun ω => by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [h2]
  rw [integral_const_mul]
  calc Real.exp (-(t * c)) * ∫ ω, Real.exp (t * X ω) ∂μ
      ≤ Real.exp (-(t * c)) * Real.exp (t * c + ψ * ∫ ω, X ω ^ 2 ∂μ) := by
        gcongr
        refine h1.trans ?_
        have := Real.add_one_le_exp (t * c + ψ * ∫ ω, X ω ^ 2 ∂μ)
        linarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

variable {X : ℕ → Ω → ℝ}

/-- The bound before the choice of `t`. -/
theorem measureReal_exists_le_sum_le_exp (hX : ∀ j, Measurable (X j)) (hX2 : ∀ j, MemLp (X j) 2 μ)
    (hind : iIndepFun X μ) {K v t : ℝ} (hK : 0 < K) (ht : 0 < t) (hXK : ∀ j ω, X j ω ≤ K)
    (hv : ∀ n, ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂μ ≤ v) (x : ℝ) :
    μ.real {ω | ∃ n, x ≤ ∑ j ∈ Finset.range n, (X j ω - ∫ ω, X j ω ∂μ)} ≤
      Real.exp ((Real.exp (t * K) - 1 - t * K) / K ^ 2 * v - t * x) := by
  set ψ := (Real.exp (t * K) - 1 - t * K) / K ^ 2 with hψ
  have hψ0 : 0 ≤ ψ := by
    have := Real.add_one_le_exp (t * K)
    rw [hψ]; exact div_nonneg (by linarith) (by positivity)
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun n => ⨆ i ∈ Iio n, MeasurableSpace.comap (X i) inferInstance
      mono' := fun a b hab => biSup_mono fun i (hi : i < a) => (lt_of_lt_of_le hi hab : i < b)
      le' := fun n => iSup₂_le fun i _ => (hX i).comap_le }
  have hXm : ∀ j, Measurable[ℱ (j + 1)] (X j) := fun j B hB =>
    (le_iSup₂ (f := fun i (_ : i ∈ Iio (j + 1)) => MeasurableSpace.comap (X i) inferInstance) j
      (Nat.lt_succ_self j)) _ ⟨B, hB, rfl⟩
  have hindj : ∀ j, Indep (MeasurableSpace.comap (X j) inferInstance) (ℱ j) μ := fun j => by
    have h := indep_iSup_of_disjoint (S := ({j} : Set ℕ)) (T := Iio j) (fun k => (hX k).comap_le) hind (by simp)
    rwa [iSup_singleton] at h
  set Y : ℕ → Ω → ℝ := fun j ω => t * (X j ω - ∫ ω, X j ω ∂μ) with hY
  set p : ℕ → ℝ := fun j => ψ * ∫ ω, X j ω ^ 2 ∂μ with hp
  have hYc : ∀ j, Measurable[MeasurableSpace.comap (X j) inferInstance] (Y j) := fun j =>
    ((comap_measurable (X j)).sub_const _).const_mul t
  have hYm : ∀ j, Measurable (Y j) := fun j => ((hX j).sub_const _).const_mul t
  have hL := supermartingale_exp (μ := μ) (ℱ := ℱ) (Y := Y) (P := fun j _ => p j)
    (fun j => (((hXm j).sub_const _).const_mul t).stronglyMeasurable) (fun j => stronglyMeasurable_const)
    (fun j => integrable_exp_of_le (hYm j) (c := t * (K - ∫ ω, X j ω ∂μ)) fun ω =>
      mul_le_mul_of_nonneg_left (sub_le_sub_right (hXK j ω) _) ht.le)
    (fun j => by
      have h1 := condExp_indep_eq (hX j).comap_le (ℱ.le j)
        (Real.measurable_exp.comp (hYc j)).stronglyMeasurable (hindj j)
      filter_upwards [h1] with ω hω
      have h2 : (μ[fun ω => Real.exp (Y j ω) | ℱ j]) ω = ∫ ω, Real.exp (Y j ω) ∂μ := hω
      rw [h2]
      exact integral_exp_sub_le (hX j) (hX2 j) hK ht (hXK j))
  have h1 := measureReal_exists_ge_le_of_supermartingale hL (fun n => .of_forall fun ω => (Real.exp_pos _).le)
    (Real.exp_pos (t * x - ψ * v))
  refine (measureReal_mono ?_).trans (h1.trans (le_of_eq ?_))
  · rintro ω ⟨n, hn⟩
    refine ⟨n, Real.exp_le_exp.2 ?_⟩
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := mul_le_mul_of_nonneg_left hn ht.le
    have h3 := mul_le_mul_of_nonneg_left (hv n) hψ0
    linarith
  · simp only [Finset.range_zero, Finset.sum_empty, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    rw [one_div, ← Real.exp_neg]; congr 1; ring

/-- **Bennett's maximal inequality** for independent variables bounded above by `K`, whose second moments sum
to at most `v`. -/
theorem measureReal_exists_le_sum_le_bennett (hX : ∀ j, Measurable (X j)) (hX2 : ∀ j, MemLp (X j) 2 μ)
    (hind : iIndepFun X μ) {K v x : ℝ} (hK : 0 < K) (hv0 : 0 < v) (hx : 0 < x) (hXK : ∀ j ω, X j ω ≤ K)
    (hv : ∀ n, ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂μ ≤ v) :
    μ.real {ω | ∃ n, x ≤ ∑ j ∈ Finset.range n, (X j ω - ∫ ω, X j ω ∂μ)} ≤
      Real.exp (-(v / K ^ 2 * ((1 + x * K / v) * Real.log (1 + x * K / v) - x * K / v))) := by
  have hw : 0 < x * K / v := by positivity
  have hl : 0 < Real.log (1 + x * K / v) := Real.log_pos (by linarith)
  refine (measureReal_exists_le_sum_le_exp hX hX2 hind hK (t := Real.log (1 + x * K / v) / K)
    (by positivity) hXK hv x).trans (le_of_eq ?_)
  congr 1
  rw [div_mul_cancel₀ _ hK.ne', Real.exp_log (by linarith)]
  field_simp
  ring

/-- Bennett's inequality in the form of a power. -/
theorem measureReal_exists_le_sum_le_rpow (hX : ∀ j, Measurable (X j)) (hX2 : ∀ j, MemLp (X j) 2 μ)
    (hind : iIndepFun X μ) {K v x : ℝ} (hK : 0 < K) (hv0 : 0 < v) (hx : 0 < x) (hXK : ∀ j ω, X j ω ≤ K)
    (hv : ∀ n, ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂μ ≤ v) :
    μ.real {ω | ∃ n, x ≤ ∑ j ∈ Finset.range n, (X j ω - ∫ ω, X j ω ∂μ)} ≤
      (1 + x * K / v) ^ (-(x / (2 * K))) := by
  have hw : 0 < x * K / v := by positivity
  refine (measureReal_exists_le_sum_le_bennett hX hX2 hind hK hv0 hx hXK hv).trans ?_
  rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
  set w := x * K / v with hwd
  set L := Real.log (1 + w) with hL
  have h1 : 2 * w / (w + 2) ≤ L := Real.le_log_one_add_of_nonneg hw.le
  rw [div_le_iff₀ (by linarith)] at h1
  have h2 : x / (2 * K) = v / K ^ 2 * (w / 2) := by rw [hwd]; field_simp
  rw [h2]
  have h3 : 0 ≤ v / K ^ 2 := by positivity
  have h4 : w / 2 * L ≤ (1 + w) * L - w := by linarith
  have := mul_le_mul_of_nonneg_left h4 h3
  linarith

/-- The two-sided bound for the maximum of the centered partial sums. -/
theorem measureReal_exists_le_abs_sum_le_rpow (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X μ) {K v x : ℝ}
    (hK : 0 < K) (hv0 : 0 < v) (hx : 0 < x) (hXK : ∀ j ω, |X j ω| ≤ K)
    (hv : ∀ n, ∑ j ∈ Finset.range n, ∫ ω, X j ω ^ 2 ∂μ ≤ v) :
    μ.real {ω | ∃ n, x ≤ |∑ j ∈ Finset.range n, (X j ω - ∫ ω, X j ω ∂μ)|} ≤
      2 * (1 + x * K / v) ^ (-(x / (2 * K))) := by
  have hX2 : ∀ j, MemLp (X j) 2 μ := fun j => MemLp.of_bound (hX j).aestronglyMeasurable K
    (.of_forall (hXK j))
  have h1 := measureReal_exists_le_sum_le_rpow hX hX2 hind hK hv0 hx (fun j ω => (abs_le.1 (hXK j ω)).2) hv
  have h2 := measureReal_exists_le_sum_le_rpow (X := fun j ω => -X j ω) (μ := μ) (fun j => (hX j).neg)
    (fun j => (hX2 j).neg) (hind.comp (fun _ y => -y) fun _ => measurable_neg) hK hv0 hx
    (fun j ω => by linarith [(abs_le.1 (hXK j ω)).1]) (by simpa using hv)
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans ((add_le_add h1 h2).trans (by linarith)))
  rintro ω ⟨n, hn⟩
  rcases le_abs.1 hn with h | h
  · exact .inl ⟨n, h⟩
  · refine .inr ⟨n, h.trans (le_of_eq ?_)⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_neg]; ring

end StrongMixing
