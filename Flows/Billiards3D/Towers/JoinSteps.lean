import Flows.Billiards3D.Towers.JoinCoordinates
import Flows.Billiards3D.Rectangles.Spacing

/-! # Projection of the two section maps -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M}

/-- Two measurable steps on the projected section.
These assumptions are verified using the two maps of Rectangle.Back. -/
structure Steps (S : Projection T M) where
  next : M → M
  prev : M → M
  next_mass : MeasurePreserving next (flat S) (flat S)
  prev_mass : MeasurePreserving prev (flat S) (flat S)
  along : ∀ (w : Orbit T) (i : ℤ), next (w.point S i) = w.point S (i+1) ∧
    prev (w.point S (i+1)) = w.point S i

namespace Steps
variable (R : Steps S)

/-- Forward. -/
theorem forward (w : Orbit T) (n : ℕ) :
    R.next^[n] (w.point S 0) = w.point S n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,(R.along w _).1,Nat.cast_succ]

/-- Backward. -/
theorem backward (w : Orbit T) (n : ℕ) :
    R.prev^[n] (w.point S 0) = w.point S (-(n:ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    have h := (R.along w (-((n+1:ℕ):ℤ))).2
    rw [show -((n+1:ℕ):ℤ)+1 = -(n:ℤ) by omega] at h
    exact h

/-- Next maps. -/
theorem next_maps : MapsTo R.next (regular S) (regular S) := by
  rintro _ ⟨w,rfl⟩
  exact ⟨w.shift (0+1),(w.point_shift S _).trans (R.along w 0).1.symm⟩

/-- Prev maps. -/
theorem prev_maps : MapsTo R.prev (regular S) (regular S) := by
  rintro _ ⟨w,rfl⟩
  exact ⟨w.shift (-1),(w.point_shift S _).trans
    (by simpa only [neg_add_cancel] using (R.along w (-1)).2.symm)⟩

/-- Prev next. -/
theorem prev_next : LeftInvOn R.prev R.next (regular S) := by
  rintro _ ⟨w,rfl⟩
  rw [(R.along w 0).1,(R.along w 0).2]

/-- Next prev. -/
theorem next_prev : LeftInvOn R.next R.prev (regular S) := by
  rintro _ ⟨w,rfl⟩
  obtain ⟨h,h'⟩ := R.along w (-1)
  rw [neg_add_cancel] at h h'
  rw [h',h]

end Steps
end Flows.Billiards3D.Section
