import Flows.Billiards3D.Rectangles.SmallCap

/-! # TileCylinder -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Frame
variable (F : Frame) {r : ℝ}

/-- Join the two transverse coordinates
with the signed normal coordinate. -/
def axialMap : (Plane × ℝ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv (show (Plane × ℝ) ≃ₗ[ℝ] E3 from
    { toFun := fun x => F.lift x.1 + x.2 • F.v
      invFun := fun y => (F.project y,⟪F.v,y⟫)
      left_inv := by
        intro x
        simp only [map_add,map_smul,F.project_lift,F.project_unit,smul_zero,add_zero,
          inner_add_right,F.normal,real_inner_smul_right,real_inner_self_eq_norm_sq,F.unit]
        simp
      right_inv := by
        intro y
        simp only [F.lift_project,transverse,sub_add_cancel]
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
        abel
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,smul_add,smul_assoc] })

/-- Axial volume. -/
def axialVolume : Measure E3 :=
  Measure.map F.axialMap ((volume : Measure Plane).prod (volume : Measure ℝ))

instance : F.axialVolume.IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_map _ F.axialMap.toLinearEquiv.toAddEquiv.toAddMonoidHom
    F.axialMap.continuous F.axialMap.surjective
    F.axialMap.toHomeomorph.isClosedEmbedding.tendsto_cocompact

/-- Cylinder coordinates preserve transverse
projection and recover the graph of the spherical cap. -/
theorem read_axial (x : Plane × ℝ) :
    F.project (F.axialMap x) = x.1 ∧ ⟪F.v,F.axialMap x⟫ = x.2 :=
  Prod.mk.inj (show (F.project (F.axialMap x),⟪F.v,F.axialMap x⟫) = x
    from F.axialMap.symm_apply_apply x)

/-- Cap axial. -/
theorem cap_axial (r : ℝ) (x : Plane × ℝ) :
    capPt F.v r (F.axialMap x) = F.graph r x.1 := by
  have h := F.pythagoras (F.axialMap x)
  rw [(F.read_axial x).1] at h
  have ht := F.lift_project (F.axialMap x)
  rw [(F.read_axial x).1] at ht
  rw [capPt,← h,add_sub_cancel_right,graph,ht,transverse]

/-- Axial preimage. -/
theorem axial_preimage (hr : 0 < r) :
    F.axialMap ⁻¹' cyl F.v r = ball (0:Plane) r ×ˢ Ioo (0:ℝ) 1 := by
  ext x
  have h := F.pythagoras (F.axialMap x)
  rw [(F.read_axial x).1] at h
  simp only [mem_preimage,cyl,mem_ofPred_eq,mem_prod,mem_ball,dist_zero_right,mem_Ioo,
    ← h,add_sub_cancel_right,(F.read_axial x).2]
  have he : ‖x.1‖ ^ 2 < r ^ 2 ↔ ‖x.1‖ < r := by
    constructor <;> intro ht <;> nlinarith [norm_nonneg x.1]
  rw [he]
  tauto

end Flows.Billiards3D.Section.Frame
