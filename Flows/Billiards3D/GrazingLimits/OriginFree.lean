import Flows.Billiards3D.TangentDirections.GrazingOrigin
import Flows.Billiards3D.GrazingLimits.UniqueMark
/-! # Both time directions at the limiting parameter -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Pencil
variable {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ} {b : Label T}

variable {v : X}
def Generic (T : Table) (b : Label T) (v : X) :=
  ‖v.1‖ = 1 ∧ frame v ≠ 0 ∧
    FreeBoth T (tangent (T.ctr b.1 b.2) (T.radius b.1) v)

theorem generic_ae (b : Label T) : ∀ᵐ v ∂Radial.base, Generic T b v := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := Billiard3D.area)
    (ν := (volume : Measure E3))).ae ae_area
  filter_upwards [ae_restrict_mem Radial.domain_meas,ae_restrict_of_ae h,
    ae_restrict_of_ae (isolated T (T.ctr b.1 b.2) (T.radius b.1))] with v hv hp hh
  change ‖v.1‖ = 1 at hp
  have hd : direct v.1 = v.1 := by rw [direct,hp,inv_one,one_smul]
  have hf : frame v ≠ 0 := by
    rw [frame,hd]
    intro hz
    have hq := hv.2.1
    rw [hz,norm_zero] at hq
    norm_num at hq
  have hd' : direct (-v.1) = -v.1 := by rw [direct,norm_neg,hp,inv_one,one_smul]
  have he : frame (-v.1,v.2) = frame v := by
    simp only [frame,hd,hd',perpOp_apply,inner_neg_left,neg_smul,smul_neg,neg_neg]
  have he' : tangent (T.ctr b.1 b.2) (T.radius b.1) (-v.1,v.2) =
      ((tangent (T.ctr b.1 b.2) (T.radius b.1) v).1,
        -(tangent (T.ctr b.1 b.2) (T.radius b.1) v).2) := by
    simp only [tangent,he,hd,hd']
  refine ⟨hp,hf,fun w c => hh.1 w c hf,?_⟩
  rw [← he']
  exact fun w c => hh.2 w c (he.symm ▸ hf)

theorem mark_origin {d : Fin T.k} (hv : Generic T b v)
    (he : state x i = exitLine d b v 0) (ht : TangentAt T x i t b) :
    FreeBoth T (flow0 t (state x i)) := by
  let o := T.ctr b.1 b.2
  let r := T.radius b.1
  let y := tangent o r v
  obtain ⟨u,hu⟩ := line_origin hv.1 d b
  have hn : ⟪y.2,y.1-o⟫ = 0 := by
    have hd : direct v.1 = v.1 := by rw [direct,hv.1,inv_one,one_smul]
    unfold y tangent frame
    rw [hd,add_sub_cancel_left,real_inner_smul_right,direct,real_inner_smul_right,
      ← real_inner_comm v.1 (perpOp v.1 v.2),Pencil.orth hv.1,mul_zero,mul_zero]
  have hvel : ‖y.2‖ = 1 := by
    change ‖direct v.1‖ = _
    rw [direct,hv.1,inv_one,one_smul,hv.1]
  have hh : flow0 t (state x i) = flow0 (u+t) y := by rw [he,hu,flow0_flow0]
  have hg : ⟪(flow0 t (state x i)).2,(flow0 t (state x i)).1-o⟫ = 0 := ht.perp
  rw [hh] at hg
  change ⟪y.2,y.1 + (u+t) • y.2 - o⟫ = 0 at hg
  rw [add_sub_right_comm,inner_add_right,hn,real_inner_smul_right,real_inner_self_eq_norm_sq,hvel] at hg
  rw [hh,show u+t=0 by linarith,flow0_zero']
  exact hv.2.2

end Flows.Billiards3D.Section.Polygon
end
