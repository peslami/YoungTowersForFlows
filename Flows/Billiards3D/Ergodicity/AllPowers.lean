import Flows.Billiards3D.Visibility.TransitionTriangle
import Flows.Billiards3D.Visibility.FlightConnected
import Flows.Billiards3D.Ergodicity.InvariantNames

/-! # Closed walks and ergodicity of every positive power -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Visibility
open Table Curvature Pencil Metric
local notation "X" => E3 × E3
variable {T : Table} {x y : X} {a b c : Label T} {s t : ℝ} {m : Fin T.k}

theorem walks_at (hT : T.FiniteHorizon) (i : Fin T.k) :
    ∃ j k, Transition T i j ∧ Transition T j i ∧ Transition T j k ∧ Transition T k i := by
  obtain ⟨b,c,_,_,_,hab,hac,hcb⟩ := triangle hT i
  exact ⟨b.1,c.1,hab,hab.symm hT,hcb.symm hT,hac.symm hT⟩

/-- The two walks share a base vertex and may repeat quotient labels. -/
theorem connected_graph_with_walks (hT : T.FiniteHorizon) :
    (∀ i j, Transition T i j → Transition T j i) ∧
    (∀ i j, Relation.ReflTransGen (Transition T) i j) ∧
    (∃ i j k, Transition T i j ∧ Transition T j i ∧ Transition T j k ∧ Transition T k i) := by
  have := Table.isProbabilityMeasure_mu hT
  obtain ⟨_,hx⟩ := (Patch.central_ae hT).exists
  obtain ⟨i,_⟩ := mem_iUnion.mp hx
  exact ⟨fun _ _ e => e.symm hT,connected hT,i,walks_at hT i⟩

/-- Ergodicity of all powers on periodic sets in the lifted coordinates. -/
theorem all_powers (hT : T.FiniteHorizon) {n : ℕ} (hn : 0 < n)
    {A : Set (X)} (hm : MeasurableSet A) (hp : IsPeriodic A)
    (hi : (T.F^[n] ⁻¹' A) =ᵐ[T.mu] A) : T.mu A = 0 ∨ T.mu A = 1 :=
  periodic_power hT (connected hT) (connected_graph_with_walks hT).2.2 hn hm hp hi

theorem global_ergodicity (hT : T.FiniteHorizon)
    {A : Set (X)} (hm : MeasurableSet A) (hp : IsPeriodic A)
    (hi : (T.F ⁻¹' A) =ᵐ[T.mu] A) : T.mu A = 0 ∨ T.mu A = 1 :=
  all_powers hT (n := 1) one_pos hm hp hi

end Visibility
end Flows.Billiards3D.Section.Polygon
end
