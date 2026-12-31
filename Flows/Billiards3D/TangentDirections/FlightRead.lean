import Flows.Billiards3D.TangentDirections.ReverseGuards

/-! # Two signed flight readings on the shifted collision section -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

def readFlight (T : Table) (rev : Bool) (j : ℕ) (x : X) :=
  flow0 (offset T) (T.F^[j] (if rev then T.star (flow0 (-offset T) x)
    else flow0 (-offset T) x))

theorem read_meas (T : Table) (rev : Bool) (j : ℕ) :
    Measurable (readFlight T rev j) := by
  have hm := (continuous_flow0 (-offset T)).measurable
  apply (continuous_flow0 (offset T)).measurable.comp
  apply (Table.measurable_F.iterate j).comp
  cases rev
  · exact hm
  · exact Table.measurable_star.comp hm

def orient (w : Orbit T) (rev : Bool) := if rev then w.rev else w

theorem read_on_orbit (hT : T.FiniteHorizon) (w : Orbit T) (rev : Bool) (j : ℕ) :
    readFlight T rev j (w.atSection 0) = ((orient w rev).shift j).atSection 0 := by
  rw [readFlight,w.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero',Orbit.shifted _ hT]
  have he : (if rev then T.star (w.col 0) else w.col 0) = (orient w rev).col 0 := by
    cases rev <;> simp [orient,Orbit.rev]
  rw [he,Orbit.iterate,zero_add]
  simp [Orbit.shift]

theorem mu_iter (hT : T.FiniteHorizon) {A : Set (X)} (hm : MeasurableSet A)
    (hp : IsPeriodic A) (j : ℕ) : T.mu (T.F^[j] ⁻¹' A) = T.mu A := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ,preimage_comp,Table.mu_preimage_F hT
      (hm.preimage (Table.measurable_F.iterate _)) _,ih]
    intro v x
    simp only [mem_preimage,Table.iterate_F_tshift,hp v]

theorem read_mass (hT : T.FiniteHorizon) (rev : Bool) (j : ℕ) {A : Set (X)}
    (hm : MeasurableSet A) (hp : IsPeriodic A) :
    T.muFlat (offset T) (readFlight T rev j ⁻¹' A) = T.muFlat (offset T) A := by
  let B := flow0 (offset T) ⁻¹' A
  have hb := hm.preimage (continuous_flow0 (offset T)).measurable
  have hper : IsPeriodic B := by
    intro v x
    simp only [B,mem_preimage,Table.flow0_tshift,hp v]
  rw [Table.muFlat_apply (offset_separation hT) (offset_lt hT) (hm.preimage (read_meas T rev j)),
    Table.muFlat_apply (offset_separation hT) (offset_lt hT) hm]
  have he : flow0 (offset T) ⁻¹' (readFlight T rev j ⁻¹' A) =
      (if rev then T.star else id) ⁻¹' (T.F^[j] ⁻¹' B) := by
    ext p
    cases rev <;> simp [B,readFlight,flow0_flow0,flow0_zero']
  rw [he]
  cases rev
  · exact mu_iter hT hb hper j
  · change T.mu (T.star ⁻¹' _) = _
    rw [Table.measurePreserving_star.measure_preimage
      (hb.preimage (Table.measurable_F.iterate j)).nullMeasurableSet]
    exact mu_iter hT hb hper j

theorem shift_margins (w : Orbit T) (i : ℤ) (s : ℝ) :
    Margins (w.shift i) 0 s ↔ Margins w i s := by
  have aux (v : Orbit T) (j : ℤ) : Margins v j s ↔
      s ≤ v.radius j ^ 2 * v.cosine j ^ 2 ∧ s ≤ v.radius (j+1) ^ 2 * v.cosine (j+1) ^ 2 ∧
      RefClear v j s := ⟨fun h => ⟨h.start,h.finish,h.third⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
  rw [aux,aux]
  simp only [RefClear,Orbit.radius,Orbit.cosine,Orbit.normal,Orbit.radial,Orbit.length,
    Orbit.q,Orbit.v,Orbit.ball,Orbit.shift,add_zero,zero_add]

end Flows.Billiards3D.Section.Polygon
end
