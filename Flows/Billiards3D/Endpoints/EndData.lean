import Flows.Billiards3D.Endpoints.EndDense

/-! # Convergence of the data on each flight in a finite window -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

variable {a : ℕ → Orbit T} {p : States} {i : ℤ}

namespace FiniteSource
/-- Finite flight data.
The length only uses consecutive positions. The angle is read
from the outgoing velocity, also at the final position. -/
def flight (p : States) (i : ℤ) := ‖(p (i+1)).1 - (p i).1‖
/-- Cosine. -/
def cosine (T : Table) (p : States) (i : ℤ) := ⟪(p i).2,T.nrm (p i).1⟫
end FiniteSource

namespace Approx

/-- Convergence of the incidence data at each collision. -/
theorem normal (h : Approx a z n p) (hi : Inside (some n) i) :
    Tendsto (fun j => (a j).normal i) atTop (𝓝 (T.nrm (p i).1)) := by
  let c := T.ctr (z i).1 (z i).2
  let r := T.radius (z i).1
  have ht := (h.state _ hi).fst_nhds.sub (tendsto_const_nhds (x := c))
  have hp : ‖(p i).1-T.ctr (z i).1 (z i).2‖ = T.radius (z i).1 := by
    apply tendsto_nhds_unique ht.norm
    apply tendsto_const_nhds.congr
    intro j
    have hs := (a j).sphere i
    rw [h.same j i hi] at hs
    exact hs.symm
  rw [Table.nrm_eq hp]
  refine ((tendsto_const_nhds (x := r⁻¹)).smul ht).congr ?_
  intro j
  rw [Orbit.normal,Orbit.radius,Orbit.radial,h.same j i hi]
  rfl

/-- Cosine. -/
theorem cosine (h : Approx a z n p) (hi : Inside (some n) i) :
    Tendsto (fun j => (a j).cosine i) atTop (𝓝 (FiniteSource.cosine T p i)) :=
  (h.state _ hi).snd_nhds.inner (h.normal hi)

/-- Cosine pos. -/
theorem cosine_pos (h : Approx a z n p) (hi : Inside (some n) i) :
    0 < FiniteSource.cosine T p i := (Table.mem_MPos_iff.mp (h.outgoing _ hi)).2

/-- Radius. -/
theorem radius (h : Approx a z n p) (hi : Inside (some n) i) :
    Tendsto (fun j => (a j).radius i) atTop (𝓝 (T.radius (z i).1)) := by
  apply tendsto_const_nhds.congr
  intro j
  rw [Orbit.radius,h.same j i hi]

/-- Positive limiting lengths. -/
theorem flight (h : Approx a z n p) (hi : Leg (some n) i) :
    Tendsto (fun j => (a j).length i) atTop (𝓝 (FiniteSource.flight p i)) :=
  (((h.state _ hi.2).fst_nhds.sub (h.state _ hi.1).fst_nhds).norm).congr (fun j => by
    change ‖(a j).q (i+1) - (a j).q i‖ = (a j).length i
    rw [Orbit.flight,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos ((a j).length_pos _),Orbit.v_unit,mul_one])

/-- Flight pos. -/
theorem flight_pos (h : Approx a z n p) (hi : Leg (some n) i) :
    0 < FiniteSource.flight p i := by
  obtain ⟨δ,hd⟩ := T.exists_sepBound
  refine hd.1.trans_le (ge_of_tendsto' (h.flight hi) (fun j => ?_))
  exact hd.le_tau1 (Table.MPos_subset_M ((a j).outgoing i)) ((a j).hit i)

end Approx

end Flows.Billiards3D.Section.Polygon
