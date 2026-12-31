import Flows.Billiards3D.Rotation.RotationPlane
import Flows.Billiards3D.Tiles.TileDisk

/-! # The exact volume normalization of plane coordinates -/

open Billiard3D Real MeasureTheory Set Metric Submodule
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable (F : Plane)

/-- The frame with the prescribed plane coordinates. -/
def frame : Section.Frame where
  v := F.N
  unit := F.unit
  basis := LinearIsometryEquiv.symm
    { toFun := fun v => ⟨F.E v,mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [real_inner_comm]; exact F.perp v)⟩
      invFun := fun p => dir F p
      left_inv := by
        intro v
        change dir F (F.E v) = _
        apply ext_inner_right ℝ
        intro w
        rw [dir,ContinuousLinearMap.adjoint_inner_left]
        exact F.E.inner_map_map v w
      right_inv := by
        intro p
        apply Subtype.ext
        apply F.span
        rw [real_inner_comm]
        exact mem_orthogonal_singleton_iff_inner_right.mp p.property
      map_add' := fun x y => Subtype.ext (map_add F.E x y)
      map_smul' := fun c x => Subtype.ext (map_smul F.E c x)
      norm_map' := fun x => F.E.norm_map x }

/-- Product volume in the axial frame. -/
theorem axial : (frame F).axialVolume = volume := by
  let e : WithLp 2 (E2 × ℝ) ≃ₗᵢ[ℝ] E3 :=
    { toLinearEquiv := (WithLp.linearEquiv 2 ℝ (E2 × ℝ)).trans (frame F).axialMap.toLinearEquiv
      norm_map' := by
        intro x
        change ‖F.E x.fst + x.snd • F.N‖ = ‖x‖
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        rw [orthogonal,WithLp.prod_norm_sq_eq_of_L2,Real.norm_eq_abs,sq_abs] }
  exact (e.measurePreserving.comp (WithLp.volume_preserving_toLp E2 ℝ)).map_eq

/-- The projected hemisphere has unit Jacobian after cosine weighting. -/
theorem hemisphere {f : E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p * ENNReal.ofReal ⟪F.N,p⟫ ∂area) =
      ∫⁻ u in ball (0:E2) 1, f (lift F u) := by
  have h := (frame F).axial_integral zero_lt_one hf
  rw [axial,lintegral_cyl zero_lt_one (frame F).unit hf] at h
  simp only [one_pow,ENNReal.ofReal_one,one_mul,one_smul,Section.Frame.graph,lift,
    altitude,real_inner_self_eq_norm_sq] at h ⊢
  exact h

end Flows.Billiards3D.Front.Rotation
