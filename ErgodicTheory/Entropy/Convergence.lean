module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Martingale.Convergence
public import ErgodicTheory.Entropy.Conditional

/-! # Increasing algebras, conditional entropy and approximation in measure -/

@[expose] public section

open MeasureTheory Filter Real Set
open scoped Topology
noncomputable section
namespace FlowEntropy

variable {X D : Type*} [mX : MeasurableSpace X]

theorem tendsto_up (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    {F : ℕ → MeasurableSpace X} (hF : Monotone F) (hle : ∀ n, F n ≤ mX) :
    Tendsto (fun n => eLpNorm (μ[f | F n] - μ[f | ⨆ i, F i]) 1 μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_condExp (ℱ := ⟨F,hF,hle⟩) f

variable [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]

theorem tendsto_H_iSup (μ : Measure X) [IsProbabilityMeasure μ]
    {a : X → D} (ha : Measurable a)
    {F : ℕ → MeasurableSpace X} (hF : Monotone F) (hle : ∀ n, F n ≤ mX) :
    Tendsto (fun n => H μ (F n) a) atTop (𝓝 (H μ (⨆ n, F n) a)) := by
  unfold H
  refine tendsto_finsetSum _ fun d _ => ?_
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun _ => continuous_negMulLog.comp_aestronglyMeasurable
      integrable_condExp.aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    filter_upwards [weight_mem (μ := μ) (hle n) ha d] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (negMulLog_nonneg hx.1 hx.2)]
    exact (negMulLog_le_one_sub_self hx.1).trans (sub_le_self _ hx.1)
  · filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := ⟨F,hF,hle⟩) (ind a d)] with x hx
    exact (continuous_negMulLog.tendsto _).comp hx

end FlowEntropy
end

open MeasureTheory Filter Set Function
open scoped Topology ENNReal
noncomputable section
namespace FlowEntropy
variable {X : Type*} {m : MeasurableSpace X} [mX : MeasurableSpace X] {μ : Measure X}
variable {e : X ≃ᵐ X}

open scoped symmDiff

theorem approx_iSup (μ : Measure X) [IsFiniteMeasure μ] {F : ℕ → MeasurableSpace X}
    (hF : Monotone F) (hgen : (⨆ n, F n) = mX) {B : Set X} (hb : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ C : Set X, MeasurableSet[F k] C ∧ μ.real (B ∆ C) < ε := by
  have hle (n : ℕ) : F n ≤ mX := (le_iSup F n).trans hgen.le
  let f : X → ℝ := B.indicator 1
  let C (n : ℕ) := {x | (1:ℝ)/2 < μ[f | F n] x}
  have hc (n : ℕ) : MeasurableSet[F n] (C n) :=
    measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable
  have hd (n : ℕ) : MeasurableSet (B ∆ C n) := hb.symmDiff (hle n _ (hc n))
  have hf : ∀ᵐ x ∂μ, Tendsto (fun n => μ[f | F n] x) atTop (𝓝 (f x)) := by
    have ht : ∀ᵐ x ∂μ, Tendsto (fun n => μ[f | F n] x) atTop (𝓝 (μ[f | ⨆ n, F n] x)) :=
      tendsto_ae_condExp (ℱ := ⟨F,hF,hle⟩) f
    rw [hgen,condExp_of_stronglyMeasurable (f := f) (μ := μ) le_rfl
      (stronglyMeasurable_const.indicator hb) ((integrable_const _).indicator hb)] at ht
    exact ht
  have hx : Tendsto (fun n => ∫ x, (B ∆ C n).indicator (1 : X → ℝ) x ∂μ)
      atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (stronglyMeasurable_const.indicator (hd n)).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all μ fun x => by by_cases h : x ∈ B ∆ C n <;> simp [h]
    · filter_upwards [hf] with x hx
      refine tendsto_const_nhds.congr' ?_
      by_cases h : x ∈ B
      · filter_upwards [hx.eventually_const_lt (show 1 / 2 < f x by simp [f,h]; norm_num)]
          with n hn
        have h' : x ∈ C n := hn
        simp [Set.indicator,h,h',Set.mem_symmDiff]
      · filter_upwards [hx.eventually_lt_const (show f x < 1 / 2 by simp [f,h])]
          with n hn
        have h' : x ∉ C n := not_lt.mpr hn.le
        simp [Set.indicator,h,h',Set.mem_symmDiff]
  simp only [integral_indicator_one (hd _),integral_zero] at hx
  obtain ⟨k,hk⟩ := (hx.eventually_lt_const hε).exists
  exact ⟨k,C k,hc k,hk⟩

end FlowEntropy
end
