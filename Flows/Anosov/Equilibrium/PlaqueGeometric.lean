module

public import Flows.Anosov.Equilibrium.AppendixDiscreteFamily
public import Flows.Anosov.AdaptedMetric.MetricAdapted

/-! # The unstable geometric family at pressure zero -/

@[expose] public section
open Set MeasureTheory Metric Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Normal LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {a r : ℝ}

/-- Uniform geometric masses.
For the geometric potential the covering costs are comparable to arclength
on every complete unit line, at every fixed positive covering radius. -/
theorem geometric_family (ha : 0 < a) (hr : 0 < r)
    (he : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t)) :
    ∃ F : PlaqueFamily A (potential A) 0, F.a = a ∧ F.r = r ∧
      F.C = {D : LeafDistance A ℝ F.a | D.UnitLine} := by
  obtain ⟨c,C,hc,hC,h⟩ := geometric_length A ha hr
  let S := {D : LeafDistance A ℝ a | D.UnitLine}
  have hm : MassBounds S ha (potential A) 0 r 1 1
      (ENNReal.ofReal c * ENNReal.ofReal (2*1)) (ENNReal.ofReal C * ENNReal.ofReal (2*1)) := by
    refine ⟨by positivity,ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,?_⟩
    intro D hD p
    have hp := h D (UnitLine.arc hD ha) (ball p 1) measurableSet_ball
    rw [Real.volume_ball] at hp
    exact hp
  exact ⟨⟨a,ha,S,r,1,1,_,_,hr,one_pos,translated_lines he,fun _ hD => UnitLine.arc hD ha,hm⟩,
    rfl,rfl,rfl⟩

end Flows.Anosov.Equilibrium
