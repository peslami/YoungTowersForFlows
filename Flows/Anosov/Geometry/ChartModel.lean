module

public import Flows.Anosov.Geometry.Cone

/-! # Charts with two horizontal coordinates and one vertical coordinate -/

@[expose] public section
namespace Flows.Anosov.Flow

/-- Coordinate chart.
Use an open partial homeomorphism into the frame coordinates. -/
abbrev Chart (M : Type) [TopologicalSpace M] := OpenPartialHomeomorph M Coordinates

end Flows.Anosov.Flow
