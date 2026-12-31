import Flows.Billiards3D.Visits.VisitLowerSection
import Flows.Billiards3D.Visits.VisitCover
import Flows.Billiards3D.Exchange.Margin

/-! # VisitClock -/

open Billiard3D MeasureTheory Set Filter Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Visits
variable {T : Table} (hT : T.FiniteHorizon)

/-- Integer iterates on the shifted section. -/
def iterate (i : ℤ) := if 0 ≤ i then (nextPoint hT)^[i.toNat] else (previous hT)^[(-i).toNat]

/-- Each integer iterate preserves the section measure. -/
theorem iterate_flat (i : ℤ) (E : Set (Phase T)) (he : MeasurableSet E) :
    flat (periodic hT) (iterate hT i ⁻¹' E) = flat (periodic hT) E := by
  unfold iterate
  split
  · exact inv_iterate (nextPoint_meas hT) (fun _ => flat_nextPoint hT) he _
  · exact inv_iterate (previous_meas hT) (fun _ => flat_previous hT) he _

/-- Read the regular orbit in both directions. -/
theorem iterate_orbit (u : Orbit T) (i : ℤ) :
    iterate hT i (u.point (periodic hT) 0) = u.point (periodic hT) i := by
  have hf (m : ℕ) : (nextPoint hT)^[m] (u.point (periodic hT) 0) =
      u.point (periodic hT) m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply',ih,(return_orbit hT u _).1,Nat.cast_succ]
  have hb (m : ℕ) : (previous hT)^[m] (u.point (periodic hT) 0) =
      u.point (periodic hT) (-(m:ℤ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih]
      have h := (return_orbit hT u (-((m+1:ℕ):ℤ))).2
      rw [show -((m+1:ℕ):ℤ)+1 = -(m:ℤ) by omega] at h
      exact h
  unfold iterate
  split
  · rw [hf,Int.toNat_of_nonneg ‹_›]
  · rw [hb,show -(((-i).toNat:ℕ):ℤ) = i by omega]

variable {hT} {P : Params} {w : WParams} {B C θ : ℝ} {N : ℕ}
    {f : ℝ → Phase T → ℝ} (e : Projected hT P w B N C θ f)
include e

/-- At almost every point, forward transport from any signed
starting index agrees with the same regular orbit. -/
theorem Projected.forward :
    ∀ᵐ x ∂flat (periodic hT), ∀ i j : ℤ, i ≤ j →
      (sectionMap hT P)^[(j-i).toNat] (iterate hT i x) = iterate hT j x := by
  filter_upwards [regular_full hT] with x hx i j hij
  obtain ⟨u,rfl⟩ := hx
  have h (m : ℕ) : (sectionMap hT P)^[m] (u.point (periodic hT) i) =
      u.point (periodic hT) (i+m) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply',ih,e.step,Nat.cast_succ,add_assoc]
  rw [iterate_orbit,iterate_orbit,h,show i+((j-i).toNat:ℤ) = j by omega]

end Flows.Billiards3D.Section
