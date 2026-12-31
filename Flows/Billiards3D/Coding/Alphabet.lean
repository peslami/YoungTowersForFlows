import Flows.Billiards3D.Ergodicity.Quotient
import Flows.Billiards3D.Visibility.FiniteSearch
/-! # First-flight symbols on the lifted regular orbits -/
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
local notation "X" => E3 × E3
variable {T : Table} {w u : Orbit T} {x y : X}

def mark (w : Orbit T) (i : ℤ) : Fin T.k × Label T :=
  ((w.ball i).1, (w.ball (i+1)).1, latticeIncrement w i)

abbrev Alphabet (T : Table) := ↥(Set.range (fun p : Orbit T × ℤ => mark p.1 p.2))

def letter (w : Orbit T) (i : ℤ) : Alphabet T := ⟨mark w i, (w,i), rfl⟩

theorem mark_translate (w : Orbit T) (i : ℤ) (z : Fin 3 → ℤ) :
    mark (w.translate z) i = mark w i := by
  simp [mark,latticeIncrement,Orbit.translate_ball,Orbit.move]

theorem finite (hT : T.FiniteHorizon) : Finite (Alphabet T) := by
  let K (m : Fin T.k) := {b : Label T | ∃ x ∈ T.MPos, x ∈ T.onO (m,0) ∧
      ∃ t ∈ Icc 0 (T.tau1 x), Visibility.touch b x t}
  apply Set.finite_coe_iff.mpr
  refine (finite_iUnion (fun m => (Visibility.finite_targets hT m).image (Prod.mk m))).subset ?_
  rintro _ ⟨⟨w,i⟩,rfl⟩
  let u := w.translate (-(w.ball i).2)
  have hu : (u.ball i).2 = 0 := by simp [u,Orbit.translate_ball,Orbit.move]
  change mark w i ∈ _
  rw [← mark_translate w i (-(w.ball i).2)]
  refine mem_iUnion.mpr ⟨(u.ball i).1,u.ball (i+1),?_,?_⟩
  · refine ⟨u.col i,u.outgoing i,?_,u.length i,⟨(u.length_pos _).le,le_rfl⟩,?_⟩
    · rw [← hu]
      exact u.sphere _
    · change ‖u.q i + u.length i • u.v i - _‖ = _
      rw [← u.flight]
      exact u.sphere _
  · change _ = mark u i
    simp [mark,latticeIncrement,hu]

theorem letter_shift (w : Orbit T) (j i : ℤ) :
    letter (w.shift j) i = letter w (j+i) := by
  have hb (k : ℤ) : (w.shift j).ball k = w.ball (j+k) :=
    Table.obstacle_unique ((w.shift j).sphere k) (w.sphere (j+k))
  apply Subtype.ext
  simp only [letter,mark,latticeIncrement,hb,add_assoc]

theorem letter_translate (w : Orbit T) (i : ℤ) (z : Fin 3 → ℤ) :
    letter (w.translate z) i = letter w i := Subtype.ext (mark_translate w i z)

end Flows.Billiards3D.Section.Polygon.Coding
end
