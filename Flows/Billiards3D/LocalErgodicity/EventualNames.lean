import Flows.Billiards3D.LocalErgodicity.HalfOrbitTail

/-! # Alignment and symbolic names for any representatives of a link -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

theorem eq_of_section_state (hT : T.FiniteHorizon) (h : w.atSection 0 = u.atSection 0) :
    w = u := by
  rw [w.shifted hT,u.shifted hT] at h
  have he : w.col 0 = u.col 0 := by
    simpa only [flow0_flow0,add_neg_cancel,flow0_zero'] using congrArg (flow0 (-offset T)) h
  have hc := Orbit.col_unique he
  cases w
  cases u
  congr

theorem Edge.names (hT : T.FiniteHorizon) (h : Edge T (w.atSection 0) (u.atSection 0)) :
    ∃ (back : Bool) (a : Fin 3 → ℤ) (D r : ℝ), 0 < D ∧ 0 < r ∧
      (∀ n : ℕ, dist (w.col (signedIndex back n)) ((u.translate a).col (signedIndex back n)) ≤
        D * exp (-r * n)) ∧
      ∀ᶠ n in atTop, w.ball (signedIndex back n) = (u.translate a).ball (signedIndex back n) ∧
        latticeIncrement w (signedIndex back n) = latticeIncrement u (signedIndex back n) := by
  obtain ⟨p,q,back,j,d,f,hl,hw,hu⟩ := h
  have he : w = (p.shift j).translate d := eq_of_section_state hT
    (by rw [shifted_lift hT,shifted_origin hT,hw])
  have he' : u = (q.shift j).translate f := eq_of_section_state hT
    (by rw [shifted_lift hT,shifted_origin hT,hu])
  have ha : u.translate (d-f) = (q.shift j).translate d := by
    apply eq_of_section_state hT
    rw [shifted_lift hT,hu,shifted_lift hT,shifted_origin hT]
    simp only [tshift,add_assoc,← lattice_add,add_sub_cancel]
  obtain ⟨D,r,hD,hr,hq⟩ := hl.exponential j
  refine ⟨back,d-f,D,r,hD,hr,?_,?_⟩
  · intro n
    rw [he,ha]
    change dist (tshift d (p.col _)) (tshift d (q.col _)) ≤ _
    simpa only [Prod.dist_eq,tshift,dist_add_right] using hq n
  filter_upwards [hl.names j] with n hn
  constructor
  · rw [he,ha,Orbit.translate_ball,Orbit.translate_ball]
    exact congrArg (Orbit.move d) hn.1
  rw [he,he',latticeIncrement,latticeIncrement]
  simp only [Orbit.translate_ball,Orbit.move,add_sub_add_right_eq_sub]
  change (p.ball (j + (signedIndex back n+1))).2 - (p.ball (j + signedIndex back n)).2 =
    (q.ball (j + (signedIndex back n+1))).2 - (q.ball (j + signedIndex back n)).2
  rw [← add_assoc]
  exact hn.2
end Flows.Billiards3D.Section.Polygon
end
