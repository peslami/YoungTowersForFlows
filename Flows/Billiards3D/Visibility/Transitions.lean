import Flows.Billiards3D.Connectivity.FluxSupport
/-! # Transitions between quotient labels -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology RealInnerProductSpace ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
local notation "X" => E3 × E3
variable {T : Table} {i j : Fin T.k} {p : X} {d e : Fin 3 → ℤ}

def OnLabel (T : Table) (i : Fin T.k) := ⋃ d, T.onO (i,d)

def Transition (T : Table) (i j : Fin T.k) :=
  0 < T.mu (T.onO (i,0) ∩ T.F ⁻¹' OnLabel T j)

theorem label_meas (T : Table) (i : Fin T.k) : MeasurableSet (OnLabel T i) :=
  MeasurableSet.iUnion fun _ => Table.measurableSet_onO _

theorem transition_meas (T : Table) (i j : Fin T.k) :
    MeasurableSet (T.onO (i,0) ∩ T.F ⁻¹' OnLabel T j) :=
  (Table.measurableSet_onO _).inter ((label_meas T j).preimage Table.measurable_F)
end Flows.Billiards3D.Section.Polygon.Visibility
