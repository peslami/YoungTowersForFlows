import Flows.Billiards3D.Visibility.FlightPos
import Flows.Billiards3D.Visibility.FlightSegment

/-! # Crossing every nontrivial split by a regular positive transition -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
local notation "X" => E3 × E3
variable {T : Table} {i j : Fin T.k} {p : X} {d e : Fin 3 → ℤ}

theorem crossing (hT : T.FiniteHorizon) {S : Set (Fin T.k)}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : ∃ i ∈ S, ∃ j ∉ S, Transition T i j := by
  obtain ⟨i,hi,j,hj,e,hm⟩ := minimum_gap hS hSc
  have hn : i ≠ j := fun he => hj (he ▸ hi)
  obtain ⟨p,hp,ha,hb⟩ := normal_segment T hn e
  obtain ⟨hc,_,hf⟩ := regular_segment hb (clear_between hi hj hm hp ha hb)
  exact ⟨i,hi,j,hj,transition_of_regular hT hp ha hc hf⟩

/-- Directed connectivity. Reflexivity includes a table with one quotient label. -/
theorem connected (hT : T.FiniteHorizon) (i j : Fin T.k) :
    Relation.ReflTransGen (Transition T) i j := by
  let S := {a | Relation.ReflTransGen (Transition T) i a}
  by_contra h
  obtain ⟨u,hu,v,hv,e⟩ := crossing hT (S:=S) ⟨i,Relation.ReflTransGen.refl⟩ ⟨j,h⟩
  exact hv (Relation.ReflTransGen.tail hu e)
end Flows.Billiards3D.Section.Polygon.Visibility
