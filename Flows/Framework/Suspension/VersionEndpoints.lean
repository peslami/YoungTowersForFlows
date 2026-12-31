module

public import Flows.Framework.Suspension.DensityVersion

/-! # Representatives at dependent endpoints

A measure on pairs of futures need not be absolutely continuous with
respect to the product measure. Absolute continuity of each marginal
suffices to transport the estimate for the continuous representative.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
namespace Flows.Framework.Representative
variable {X E : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace E]
    {ν : Measure X} [ν.IsOpenPosMeasure] {U : X → E} {A α : ℝ}
variable [SFinite ν] [CompleteSpace E]

/-- For Lemma 2.7. Dependent endpoints. Each endpoint is a measurable
map up to null sets from the same measured space. No product structure
is imposed on their joint image. -/
theorem endpoints {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {f g : Z → X}
    (ha : 0 < α)
    (h : ∀ᵐ p ∂ν.prod ν, dist (U p.1) (U p.2) ≤ A * dist p.1 p.2 ^ α)
    (hf : AEMeasurable f ρ) (hg : AEMeasurable g ρ)
    (h₁ : ρ.map f ≪ ν) (h₂ : ρ.map g ≪ ν) :
    ∀ᵐ z ∂ρ, dist (U (f z)) (U (g z)) ≤ A * dist (f z) (g z) ^ α := by
  obtain ⟨V,_,he,hb⟩ := exists_version ha h
  filter_upwards [ae_of_ae_map hf (h₁.ae_le he),ae_of_ae_map hg (h₂.ae_le he)]
    with z h₃ h₄
  rw [← h₃,← h₄]
  exact hb _ _

/-- For Lemma 2.7. Norm formulation. This includes the separable
Hilbert spaces used for plaque profiles. -/
theorem norm_version {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    {u : X → H} (ha : 0 < α)
    (h : ∀ᵐ p ∂ν.prod ν, ‖u p.1 - u p.2‖ ≤ A * dist p.1 p.2 ^ α) :
    ∃! v : X → H, Continuous v ∧ v =ᵐ[ν] u ∧
      ∀ x y, ‖v x - v y‖ ≤ A * dist x y ^ α := by
  simp_rw [← dist_eq_norm] at h ⊢
  exact representative ha h

end Flows.Framework.Representative
