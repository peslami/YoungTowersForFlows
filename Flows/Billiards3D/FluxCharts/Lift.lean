import Flows.Billiards3D.FluxCharts.ChartFlux
import Flows.Billiards3D.FluxCharts.Rejections
import Flows.Billiards3D.Tangencies.FluxEvent
import Flows.Billiards3D.FluxCharts.PencilBranch

/-! # Lifted chart coordinates, reversal and signed flight tests -/
open Set Billiard3D
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable {T : Table} {o : Label T} {F G : Frame} {y : Plane × Plane}
    {w : Orbit T} {i : Fin T.k} {d : Fin 3 → ℤ}

def coordAt (o : Label T) (F G : Frame) :=
  pair F G (T.ctr o.1 o.2) (T.radius o.1)

theorem coord_sphere (o : Label T) (F G : Frame) (y : Plane × Plane) :
    ‖(coordAt o F G y).1 - T.ctr o.1 o.2‖ = T.radius o.1 := by
  simp only [coordAt,pair,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos (T.radius_pos _),cap_unit,mul_one]

theorem coord_ball (hw : w.col 0 = coordAt o F G y) : w.ball 0 = o :=
  Table.obstacle_unique (w.sphere 0) (by rw [hw]; exact coord_sphere _ _ _ _)

theorem orient_start (ho : w.ball 0 = o) (hw : w.col 0 = coordAt o F G y) (r : Bool) :
    (orient w r).col 0 = Pencil.start F G (T.ctr o.1 o.2) (T.radius o.1) r y := by
  cases r
  · exact hw
  simp only [orient,ite_true,Orbit.rev,neg_zero]
  have hs := w.sphere 0
  rw [ho] at hs
  rw [Pencil.start_past (T.radius_pos _),Table.star,Table.nrm_eq hs,hw,starAt]
  rfl

theorem tshift_coord (i : Fin T.k) (d : Fin 3 → ℤ) (F G : Frame) (y : Plane × Plane) :
    tshift d (coordAt (T := T) (i,0) F G y) = coordAt (T := T) (i,d) F G y := by
  have hc := T.ctr_add i 0 d
  rw [zero_add] at hc
  simp only [tshift,coordAt,pair,hc]
  exact Prod.ext (by dsimp; abel) rfl

theorem lift_coord (hT : T.FiniteHorizon)
    (hw : w.atSection 0 = tshift d (flow0 (offset T) (coordAt (T := T) (i,0) F G y))) :
    w.ball 0 = (i,d) ∧ w.col 0 = coordAt (T := T) (i,d) F G y := by
  rw [w.shifted hT,← Table.flow0_tshift,tshift_coord] at hw
  have he := congrArg (flow0 (-(offset T))) hw
  rw [flow0_flow0,flow0_flow0,add_neg_cancel,flow0_zero',flow0_zero'] at he
  exact ⟨coord_ball he,he⟩

theorem translate_coord (hw : w.col 0 = coordAt (T := T) (i,0) F G y) (d : Fin 3 → ℤ) :
    (w.translate d).col 0 = coordAt (T := T) (i,d) F G y := by
  change tshift d (w.col 0) = _
  rw [hw,tshift_coord]

theorem margins_translate_iff (w : Orbit T) (d : Fin 3 → ℤ) (j : ℤ) (s : ℝ) :
    Margins (w.translate d) j s ↔ Margins w j s := by
  refine ⟨fun h => ?_,translate_margins d⟩
  have h' := translate_margins (-d) h
  rw [← GuardChart.fixed_iff] at h' ⊢
  simpa only [Orbit.translate,tshift,add_assoc,← lattice_add,add_neg_cancel,
    lattice_zero,add_zero,Prod.mk.eta] using h'

theorem orient_margins (w : Orbit T) (d : Fin 3 → ℤ) (r : Bool) (j : ℤ) (s : ℝ) :
    Margins (orient (w.translate d) r) j s ↔ Margins (orient w r) j s := by
  cases r
  · exact margins_translate_iff w d j s
  simp only [orient,ite_true,margins_reverse,margins_translate_iff]

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
