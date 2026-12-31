import Flows.Billiards3D.Geometry.Incidence
import Flows.Billiards3D.Endpoints.EndSource

/-! # Splitting the finite determinant at each interior vertex -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

variable {a : ℕ → Orbit T} {p : States} {i : ℤ} {m k : ℕ}

namespace FiniteSource
/-- Curvature from a point source at the future endpoint.
The minus sign converts the reversed incoming curvature back to
the original outgoing frame at the splitting vertex. -/
def future (z : Word T) (p : States) (i : ℤ) (k : ℕ) :=
  -before (fun j => z (-j)) (fun j => T.star (p (-j))) (-i) k

/-- Gap. -/
def gap (z : Word T) (p : States) (i : ℤ) (m k : ℕ) :=
  LinearMap.det (expand (p i).2 (p i).2 (after z p i m - future z p i k)).toLinearMap

end FiniteSource

/-- Limit of the determinant of the curvature difference. -/
theorem Approx.gap (hT : T.FiniteHorizon) (h : Approx a z n p)
    (hl : -(n:ℤ) ≤ i-m-1) (hr : i+k+1 ≤ n) :
    Tendsto (fun j => separationArea (a j) i m k) atTop (𝓝 (FiniteSource.gap z p i m k)) := by
  have ha := h.after hl (by omega)
  have hb := (h.rev hT).before (i := -i) (m := k) (by omega) (by omega)
  have hi : Inside (some n) i := inside_iff.mpr ⟨by omega,by omega⟩
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  simp only [(separation_det _ _ hT d _ _).1]
  exact det_limit (ha.sub hb.neg) ((h.state _ hi).snd_nhds)

/-- For Lemma 19.6. Jacobian factorization for every prescribed finite segment.
The left and right numbers of flights are m+1 and k+1. -/
theorem Segment.jacobian_split (hT : T.FiniteHorizon) (hp : Segment (some n) T z p)
    (hl : -(n:ℤ) ≤ i) (hr : i+m+1+k+1 ≤ n) :
    let j := i+m+1
    FiniteSource.jacobian z p i (m+1+k) =
      FiniteSource.jacobian z p i m * FiniteSource.jacobian z p j k *
        FiniteSource.gap z p j m k := by
  intro j
  obtain ⟨a,h⟩ := hp.approx hT (by omega)
  have ha := h.jacobian (m := m) hl (by omega)
  have hb := h.jacobian (i := j) (m := k) (by omega) hr
  have hc := h.gap hT (i := j) (m := m) (by omega) hr
  refine tendsto_nhds_unique (h.jacobian (m := m+1+k) hl (by omega)) ?_
  exact ((ha.mul hb).mul hc).congr (fun l => (jac_split (a l) i m k).symm)

end Flows.Billiards3D.Section.Polygon
