import Flows.Billiards3D.Geometry.Orbit

/-! # Translating and joining lifted itineraries -/

open Set Billiard3D
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u v : Orbit T} {A B : Set ℤ}

/-- The lifted ball and a change of collision origin. -/
def Orbit.ball (w : Orbit T) (i : ℤ) : Fin T.k × (Fin 3 → ℤ) :=
  ((w.outgoing i).2.choose, (w.outgoing i).2.choose_spec.choose)

/-- Sphere. -/
theorem Orbit.sphere (w : Orbit T) (i : ℤ) :
    ‖(w.col i).1 - T.ctr (w.ball i).1 (w.ball i).2‖ = T.radius (w.ball i).1 :=
  (w.outgoing i).2.choose_spec.choose_spec.1

/-- Shift. -/
def Orbit.shift (w : Orbit T) (a : ℤ) : Orbit T where
  col i := w.col (a+i)
  outgoing i := w.outgoing _
  hit i := w.hit _
  clear i := w.clear _
  step i := by rw [← add_assoc]; exact w.step _

/-- Shift shift. -/
theorem Orbit.shift_shift (w : Orbit T) (a b : ℤ) :
    (w.shift a).shift b = w.shift (a+b) := by
  unfold shift
  simp only [add_assoc]

/-- Shift zero. -/
theorem Orbit.shift_zero (w : Orbit T) : w.shift 0 = w := by
  unfold shift
  simp only [zero_add]

/-- The same translation at every index.
Disjoint obstacles give a unique label for each lifted collision. -/
theorem agree_iff :
    Agree w u A ↔ ∃ a, ∀ i ∈ A,
      (u.ball i).1 = (w.ball i).1 ∧ (u.ball i).2 = (w.ball i).2 + a := by
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,fun i hi => ?_⟩
    obtain ⟨j,z,h₁,h₂⟩ := h i hi
    have hw : w.ball i = (j,z) := Table.obstacle_unique (w.sphere i) h₁
    have hu : u.ball i = (j,z+a) := Table.obstacle_unique (u.sphere i) h₂
    rw [hw,hu]
    exact ⟨rfl,rfl⟩
  rintro ⟨a,h⟩
  refine ⟨a,fun i hi => ⟨_,_,w.sphere i,?_⟩⟩
  rw [← (h i hi).1,← (h i hi).2]
  exact u.sphere i

namespace Agree

/-- Reflexivity of itinerary agreement. -/
theorem refl (w : Orbit T) (A : Set ℤ) : Agree w w A :=
  agree_iff.mpr ⟨0,fun _ _ => ⟨rfl,(add_zero _).symm⟩⟩

/-- Symmetry of itinerary agreement. -/
theorem symm (h : Agree w u A) : Agree u w A := by
  obtain ⟨a,ha⟩ := agree_iff.mp h
  refine agree_iff.mpr ⟨-a,fun i hi => ⟨(ha i hi).1.symm,?_⟩⟩
  rw [(ha i hi).2,add_neg_cancel_right]

/-- Transitivity of itinerary agreement. -/
theorem trans (h : Agree w u A) (h' : Agree u v A) : Agree w v A := by
  obtain ⟨a,ha⟩ := agree_iff.mp h
  obtain ⟨b,hb⟩ := agree_iff.mp h'
  refine agree_iff.mpr ⟨a+b,fun i hi => ⟨(hb i hi).1.trans (ha i hi).1,?_⟩⟩
  rw [(hb i hi).2,(ha i hi).2,add_assoc]

/-- Restriction to a smaller index set. -/
theorem mono (h : Agree w u A) (hs : B ⊆ A) : Agree w u B := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun i hi => ha i (hs hi)⟩

/-- Joining itineraries with at least one shared index. -/
theorem union (h : Agree w u A) (h' : Agree w u B) (hne : (A ∩ B).Nonempty) :
    Agree w u (A ∪ B) := by
  obtain ⟨i,hi,hj⟩ := hne
  obtain ⟨a,ha⟩ := agree_iff.mp h
  obtain ⟨b,hb⟩ := agree_iff.mp h'
  have he : a = b := add_left_cancel ((ha i hi).2.symm.trans (hb i hj).2)
  subst b
  exact agree_iff.mpr ⟨a,fun j h => h.elim (ha j) (hb j)⟩

/-- Shift. -/
theorem shift (h : Agree w u A) (a : ℤ) (hs : ∀ i ∈ B, a+i ∈ A) :
    Agree (w.shift a) (u.shift a) B := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun i hi => hz _ (hs i hi)⟩

end Agree
end Flows.Billiards3D.Section
