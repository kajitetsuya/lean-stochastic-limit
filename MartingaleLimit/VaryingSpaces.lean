/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
import MartingaleLimit.MartingaleCLT
import MartingaleLimit.Stationary
import Mathlib.Probability.ProductMeasure

/-!
# The martingale central limit theorem for rows on different probability spaces

Stable convergence needs all rows of an array on one probability space. If the limit variance is
constant, convergence in distribution does not, and in applications, such as triangular arrays with
changing laws or local alternatives, every row often has its own space. This file moves the rows to the
product of the spaces.

## Main results

* `tendstoInDistribution_sum_of_condLindeberg`: the martingale central limit theorem under the
  conditional Lindeberg condition with constant limit variance, for rows on different spaces and with no
  relation between the filtrations.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MartingaleLimit

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)]
  {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]

/-- The pullback of a filtration by a measurable map. -/
def comapFiltration {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    (ℱ : Filtration ℕ m₂) {φ : Ω₁ → Ω₂} (hφ : Measurable φ) : Filtration ℕ m₁ where
  seq k := (ℱ k).comap φ
  mono' _ _ h := MeasurableSpace.comap_mono (ℱ.mono h)
  le' k := (MeasurableSpace.comap_mono (ℱ.le k)).trans hφ.comap_le

theorem compensator_comapFiltration {Ω₁ Ω₂ : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (ℱ : Filtration ℕ m₂) {φ : Ω₁ → Ω₂} (hφ : MeasurePreserving φ μ₁ μ₂) {Z : ℕ → Ω₂ → ℝ}
    (hZ : ∀ j, Integrable (Z j) μ₂) (k : ℕ) :
    compensator (fun j => Z j ∘ φ) (comapFiltration ℱ hφ.measurable) μ₁ k =ᵐ[μ₁]
      compensator Z ℱ μ₂ k ∘ φ := by
  filter_upwards [ae_all_iff.2 fun j => condExp_comp_comap hφ (ℱ.le j) (hZ j)] with ω hω
  exact Finset.sum_congr rfl fun j _ => hω j

/-- **Martingale central limit theorem for rows on different probability spaces.** Let `X n j` be
square-integrable martingale differences for the filtration `ℱ n` on `(Ω n, μ n)`. If the sums of the
conditional variances converge in probability to a constant `v`, and the conditional Lindeberg condition
holds, then `∑_{j < K n} X n j` converges in distribution to `N(0, v)`. -/
theorem tendstoInDistribution_sum_of_condLindeberg [l.IsCountablyGenerated]
    {ℱ : ∀ n, Filtration ℕ (mΩ n)} {X : ∀ n, ℕ → Ω n → ℝ} {K : ι → ℕ} {v : ℝ}
    (hXm : ∀ n j, StronglyMeasurable[ℱ n (j + 1)] (X n j)) (hX : ∀ n j, MemLp (X n j) 2 (μ n))
    (hmd : ∀ n j, (μ n)[X n j | ℱ n j] =ᵐ[μ n] 0)
    (hV : ∀ ε > 0, Tendsto (fun n =>
      μ n {ω | ε < |compensator (fun j ω => X n j ω ^ 2) (ℱ n) (μ n) (K n) ω - v|}) l (𝓝 0))
    (hL : ∀ δ > 0, ∀ ε > 0, Tendsto (fun n => μ n {ω | ε < compensator
      (fun j => {ω | δ < |X n j ω|}.indicator fun ω => X n j ω ^ 2) (ℱ n) (μ n) (K n) ω}) l (𝓝 0)) :
    TendstoInDistribution (fun n ω => ∑ j ∈ Finset.range (K n), X n j ω) l id μ
      (gaussianReal 0 v.toNNReal) := by
  set P : Measure (∀ n, Ω n) := Measure.infinitePi μ
  have hπ : ∀ n, MeasurePreserving (Function.eval n) P (μ n) := measurePreserving_eval_infinitePi μ
  set 𝒢 : ι → Filtration ℕ (inferInstance : MeasurableSpace (∀ n, Ω n)) := fun n =>
    comapFiltration (ℱ n) (hπ n).measurable
  have hXs : ∀ n j, Measurable (X n j) := fun n j => ((hXm n j).mono ((ℱ n).le _)).measurable
  have hind : ∀ δ n j, Integrable ({ω | δ < |X n j ω|}.indicator fun ω => X n j ω ^ 2) (μ n) :=
    fun δ n j => integrable_indicator_sq (hX n j) δ
  have h0 : ∀ δ n, ∀ᵐ ω ∂(μ n), 0 ≤ compensator
      (fun j => {ω | δ < |X n j ω|}.indicator fun ω => X n j ω ^ 2) (ℱ n) (μ n) (K n) ω := fun δ n => by
    filter_upwards [ae_all_iff.2 fun j => condExp_nonneg (μ := μ n) (m := ℱ n j)
      (ae_of_all _ fun ω => indicator_nonneg (s := {ω | δ < |X n j ω|}) (f := fun ω => X n j ω ^ 2)
        (fun _ _ => sq_nonneg _) ω)] with ω hω
    exact Finset.sum_nonneg fun j _ => hω j
  -- a statement in probability on a row gives one on the product
  have tr : ∀ (V : ∀ n, Ω n → ℝ) (V' : ι → (∀ n, Ω n) → ℝ) (c : ℝ), (∀ n, V' n =ᵐ[P] V n ∘ Function.eval n) →
      (∀ n, Measurable (V n)) → (∀ ε > 0, Tendsto (fun n => μ n {ω | ε < |V n ω - c|}) l (𝓝 0)) →
      TendstoInMeasure P V' l fun _ => c := fun V V' c hVV hVm h => by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h (ε / 2) (by positivity))
      (fun _ => zero_le) fun n => ?_
    have hms : MeasurableSet {ω | ε / 2 < |V n ω - c|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hVm n).sub_const c))
    beta_reduce
    rw [← (hπ n).measure_preimage hms.nullMeasurableSet]
    refine measure_mono_ae ?_
    filter_upwards [hVV n] with ω h1 (h2 : ε ≤ ‖V' n ω - c‖)
    rw [h1] at h2
    exact (half_lt_self hε).trans_le h2
  have hst := stableTendsto_gaussianKernel_of_condLindeberg (μ := P) (l := l) (ℱ := 𝒢) (K := K)
    (X := fun n j => X n j ∘ Function.eval n) (Q := fun _ => v)
    (fun n j => (hXm n j).comp_measurable (comap_measurable (Function.eval n)))
    (fun n j => (hX n j).comp_measurePreserving (hπ n))
    (fun n j => (condExp_comp_comap (hπ n) ((ℱ n).le j) ((hX n j).integrable one_le_two)).trans
      ((hπ n).quasiMeasurePreserving.ae_eq_comp (hmd n j)))
    (fun δ hδ => tr _ _ 0 (fun n => compensator_comapFiltration (ℱ n) (hπ n) (hind δ n) (K n))
      (fun n => measurable_compensator _) fun ε hε => (hL δ hδ ε hε).congr fun n => by
        refine measure_congr ?_
        filter_upwards [h0 δ n] with ω hω
        rw [sub_zero, abs_of_nonneg hω])
    measurable_const
    (tr _ _ v (fun n => compensator_comapFiltration (ℱ n) (hπ n) (fun j => (hX n j).integrable_sq) (K n))
      (fun n => measurable_compensator _) hV)
  have hSm : ∀ n, Measurable fun ω => ∑ j ∈ Finset.range (K n), X n j ω := fun n =>
    Finset.measurable_fun_sum _ fun j _ => hXs n j
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun n => (hSm n).aemeasurable)
    measurable_id.aemeasurable]
  intro f
  have h1 := hst f (fun _ => 1) (integrable_const _) stronglyMeasurable_const
  simp only [one_mul, gaussianKernel_apply, integral_const, probReal_univ, one_smul] at h1
  refine h1.congr fun n => ?_
  have h2 : AEStronglyMeasurable (fun ω => f (∑ j ∈ Finset.range (K n), X n j ω)) (P.map (Function.eval n)) :=
    (f.continuous.measurable.comp (hSm n)).aestronglyMeasurable
  have h3 := integral_map (hπ n).aemeasurable h2
  rw [(hπ n).map_eq] at h3
  exact h3.symm

end MartingaleLimit
