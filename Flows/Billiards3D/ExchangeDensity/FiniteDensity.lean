import Flows.Billiards3D.Endpoints.EndResult
import Flows.Billiards3D.Exchange.FiniteSwap

/-! # Density on one finite itinerary
The product contains all interior reflections. Both endpoint cosines convert
surface area to the transverse area convention. The depth stays fixed throughout.
-/

open Set Billiard3D Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {p : States} {n : ℕ} {a : ℕ → Orbit T} {w : Orbit T}

/-- Endpoint density before multiplication by the reciprocal cell mass. -/
def segmentDensity (T : Table) (z : Word T) (p : States) (n : ℕ) :=
  FiniteSource.cosine T p (-(n:ℤ)) * FiniteSource.cosine T p n /
    FiniteSource.jacobian z p (-(n:ℤ)) (n+(n-1))

/-- Passage from the regular bilateral expression to the finite density. -/
theorem Approx.density (hT : T.FiniteHorizon) (hn : 0 < n)
    (hp : Segment (some n) T z p) (ha : Approx a z n p) :
    Tendsto (fun j => endDensity (a j) n) atTop (𝓝 (segmentDensity T z p n)) := by
  obtain ⟨hl,hr⟩ := hp.jacobian_pos hT (m := n+(n-1)) le_rfl (by omega)
  exact ((ha.cosine (inside_left n)).mul (ha.cosine (inside_right n))).div
    (ha.jacobian (m := n+(n-1)) le_rfl (by omega)) (hl.trans_le hr).ne'

/-- Agreement with the positive endpoint density of every regular extension. -/
theorem Matches.density_eq (hT : T.FiniteHorizon) (hn : 0 < n) (hw : Matches z n w) :
    segmentDensity T z w.col n = endDensity w n := by
  have ha : Approx (fun _ => w) z n w.col :=
    ⟨fun _ => hw,fun _ _ => tendsto_const_nhds,hw.segment.outgoing⟩
  exact tendsto_nhds_unique (ha.density hT hn hw.segment) tendsto_const_nhds

end Flows.Billiards3D.Section.Polygon
end
