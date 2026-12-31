import Flows.Billiards3D.Rectangles.Nearest
import Flows.Billiards3D.Flow.VolumeCube

/-! # Compactly supported densities in the lattice quotient -/

open Billiard3D Billiard3D.Table MeasureTheory Set Flows.Billiards3D.Motion
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
local notation "X" => E3 × E3
variable {T : Table} {f : X → ℝ} {B : ℝ}

/-- Periodized density. -/
def periodic (f : X → ℝ) (x : X) := ⨆ v, f (tshift v x)

/-- Composition of lattice translations. -/
theorem shifts_add (v w : Fin 3 → ℤ) (x : X) :
    tshift v (tshift w x) = tshift (w+v) x := by
  simp [tshift,lattice_add,add_assoc]

/-- Invariance of the periodization. -/
theorem periodic_shift (f : X → ℝ) (v : Fin 3 → ℤ) (x : X) :
    periodic f (tshift v x) = periodic f x := by
  simp only [periodic,shifts_add]
  exact (Equiv.addLeft v).iSup_comp (g := fun w => f (tshift w x))

/-- Recovery as a sum for supports of diameter less than one. -/
theorem periodic_sum (hf : ∀ x, 0 ≤ f x)
    (hd : ∀ x y, f x ≠ 0 → f y ≠ 0 → dist x y < 1) (x : X) :
    ENNReal.ofReal (periodic f x) = ∑' v, ENNReal.ofReal (f (tshift v x)) := by
  by_cases hz : ∀ v, f (tshift v x) = 0
  · simp [periodic,hz]
  push Not at hz
  obtain ⟨v,hv⟩ := hz
  have ho (w) (hw : w ≠ v) : f (tshift w x) = 0 := by
    by_contra hn
    have he := lattice_lower (w-v) (sub_ne_zero.mpr hw) (tshift v x)
    rw [shifts_add,add_sub_cancel] at he
    exact (hd _ _ hv hn).not_ge he
  rw [tsum_eq_single v (fun w hw => by rw [ho w hw,ENNReal.ofReal_zero])]
  exact congrArg ENNReal.ofReal (ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun w => by
      by_cases h : w = v
      · rw [h]
      · rw [ho w h]; exact hf _)
    (fun _ h => ⟨v,h⟩))

/-- Uniform bounds on the periodization. -/
theorem periodic_bounds (hf : ∀ x, f x ∈ Icc 0 B) (x : X) :
    periodic f x ∈ Icc 0 B := by
  have hb : BddAbove (range (fun v => f (tshift v x))) :=
    ⟨B,forall_mem_range.mpr fun v => (hf _).2⟩
  exact ⟨(hf (tshift 0 x)).1.trans (le_ciSup hb 0),ciSup_le fun _ => (hf _).2⟩

/-- A one-sided bound in the quotient metric. -/
theorem periodic_le (hf : ∀ x, f x ∈ Icc 0 B) (hB : 0 < B)
    (hl : ∀ x y : X, ‖x.2‖ = 1 → ‖y.2‖ = 1 → f x-f y ≤ B * dist x y) (x y : Phase T) :
    periodic f (Motion.lift x) - periodic f (Motion.lift y) ≤ B * dist x y := by
  have he : dist x y = ⨅ v, dist (Motion.lift x) (tshift v (Motion.lift y)) := by
    rw [← proj_dist,Motion.lift,Motion.lift,proj_rep,proj_rep]
    rfl
  rw [he,← div_le_iff₀' hB]
  refine le_ciInf fun v => (div_le_iff₀' hB).mpr ?_
  rw [← periodic_shift f v (Motion.lift y),sub_le_iff_le_add]
  have hx : ‖(Motion.lift x).2‖ = 1 := by
    simpa only [Motion.lift,Metric.mem_sphere,dist_zero_right] using x.property.2
  have hz : ‖(tshift v (Motion.lift y)).2‖ = 1 := by
    change ‖(Motion.lift y).2‖ = 1
    simpa only [Motion.lift,Metric.mem_sphere,dist_zero_right] using y.property.2
  generalize tshift v (Motion.lift y) = z at hz ⊢
  apply ciSup_le
  intro w
  have hb : BddAbove (range (fun v => f (tshift v z))) :=
    ⟨B,forall_mem_range.mpr fun v => (hf _).2⟩
  have hd : dist (tshift w (Motion.lift x)) (tshift w z) = dist (Motion.lift x) z := by
    simp only [Prod.dist_eq,tshift,dist_add_right]
  have h := hl (tshift w (Motion.lift x)) (tshift w z) hx hz
  rw [hd,sub_le_iff_le_add] at h
  exact h.trans (add_le_add_right (le_ciSup hb w) _)

end Flows.Billiards3D.Front.Rotation
