module

public import Flows.Anosov.Visits.VisitsPositiveArc

/-! # Positive measure after thickening -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Transverse
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {Q V T : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {γ : ℝ → M}

/-- Thickening a positive set.
Apply the product estimate to two indicator functions. -/
theorem positive_thickening (R : Heights A b) (h : InBox μ b m)
    (hd : Density m ν σ R.I R.J H c C)
    (hq : Q ⊆ R.I) (hv : V ⊆ R.J) (hQ : MeasurableSet Q) (hV : MeasurableSet V)
    (hT : MeasurableSet T) (hp : ν Q ≠ 0) (hp' : σ V ≠ 0) (hp'' : volume T ≠ 0)
    (ht : MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target)
    (hg : AEMeasurable γ (ν.restrict Q)) {S E : Set M} (hs : MeasurableSet S)
    (he : MeasurableSet E) (hm : 0 < arcMeasure ν Q γ S)
    (hk : ∀ z ∈ (Q ×ˢ V) ×ˢ T, γ z.1.1 ∈ S → strong R z ∈ E) :
    0 < μ E := by
  let f := S.indicator (fun _ => (1:ℝ≥0∞))
  let g := E.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hs
  have hg' : Measurable g := measurable_const.indicator he
  have hh : ∀ z ∈ (Q ×ˢ V) ×ˢ T, f (γ z.1.1) ≤ g (strong R z) := by
    intro z hz
    by_cases h' : γ z.1.1 ∈ S
    · simp [f,g,h',hk z hz h']
    simp [f,h']
  have hh' := thicken_two (K := 1) R h hd hq hv hQ hV hT hp ht hg hf hg' (by simpa using hh)
  simp only [f,g,lintegral_indicator hs,lintegral_indicator he,setLIntegral_const,one_mul] at hh'
  exact lt_of_lt_of_le (by have := hd.lower; positivity)
    (hh'.trans (Measure.restrict_le_self _))

end Flows.Anosov.Visits
