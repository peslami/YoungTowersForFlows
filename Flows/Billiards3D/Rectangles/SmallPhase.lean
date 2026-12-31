import Flows.Billiards3D.Rectangles.SmallSplit

/-! # SmallPhase -/

open Billiard3D Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section
open Curvature
variable {T : Table} {C H L : ℝ} {d : Control T}

namespace Split
variable (hT : T.FiniteHorizon) (d : Control T) (F : Frame) (z : Orbit T)

/-- The two curvature matrices on the plane
of the local frame. -/
def atCollision (hT : T.FiniteHorizon) (d : Control T) (F : Frame) (z : Orbit T) : Split :=
  ⟨F.compress (unstable z 0),LinearEquiv.ofBijective _ (F.gap_bijective hT d z)⟩

/-- Gap apply. -/
theorem gap_apply (x : Plane) :
    (atCollision hT d F z).D x = F.project ((unstable z 0 - stable z 0) (F.lift x)) := rfl

/-- Unstable apply. -/
theorem unstable_apply (x : Plane) :
    (atCollision hT d F z).U x = F.project (unstable z 0 (F.lift x)) := rfl

/-- Inverse norm. -/
theorem inverse_norm (x : Plane) :
    ‖(atCollision hT d F z).D.symm x‖ ≤ bound d * ‖x‖ := by
  have hu := F.gap_bound hT d z ((atCollision hT d F z).D.symm x)
  change _ ≤ bound d * ‖(atCollision hT d F z).D ((atCollision hT d F z).D.symm x)‖ at hu
  rwa [LinearEquiv.apply_symm_apply] at hu

/-- The angle bound controls the unstable
curvature. The inverse difference is bounded for all angles. -/
theorem limit_norm {R : ℝ} (hr : Bounds d R) (hc : (z.cosine 0)⁻¹ ≤ H) :
    ‖unstable z 0‖ ≤ 5*R*H :=
  le_of_tendsto' (tendsto_unstable d z 0).norm (out_norm hr z 0 hc)

/-- Stable norm. -/
theorem stable_norm : ‖stable z 0‖ ≤ d.δ⁻¹ := by
  refine le_of_tendsto' (tendsto_stable d z 0).norm fun n => ?_
  rw [future,norm_neg]
  exact K_upper d z.rev _ n

/-- Collision bounds. -/
theorem collision_bounds (hC : 1 ≤ C) (hu : ‖unstable z 0‖ ≤ C) (hd : bound d ≤ C)
    (p : Coordinates) :
    let A := atCollision hT d F z
    ‖A.transform p‖ ≤ (1+C*(1+C))*‖p‖ ∧ ‖p‖ ≤ (1+C*(1+C))*‖A.transform p‖ := by
  apply controlled _ hC _ _ p
  · intro x
    exact (F.compress_norm _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg x))
  intro x
  exact (inverse_norm hT d F z x).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg x))

end Split

end Flows.Billiards3D.Section
