import Flows.Billiards3D.TangentDirections.PencilStep
/-! # A transverse change of radius without choosing angular frames -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

namespace Radial
variable {p x : E3} {r : ℝ}

def source (p : E3) := {x : E3 | |⟪p,x⟫| < 1/2 ∧ 0 < ‖perpOp p x‖^2 ∧ ‖perpOp p x‖^2 < 1}
def shell (p : E3) (r s : ℝ) := {x : E3 | |⟪p,x⟫| < 1/2 ∧ |‖perpOp p x‖^2-r^2| < s}
def factor (p : E3) (r s : ℝ) (x : E3) := √((‖perpOp p x‖^2)⁻¹ * (r^2-s) + 2*s)
def stretch (p : E3) (r s : ℝ) (x : E3) :=
  factor p r s x • perpOp p x + ⟪p,x⟫ • p

theorem axial (hp : ‖p‖ = 1) (x : E3) : ⟪p,stretch p r s x⟫ = ⟪p,x⟫ := by
  rw [stretch,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    ← real_inner_comm p (perpOp p x),Pencil.orth hp,real_inner_self_eq_norm_sq,hp]
  ring

theorem plane (hp : ‖p‖ = 1) (x : E3) :
    perpOp p (stretch p r s x) = factor p r s x • perpOp p x := by
  rw [stretch,map_add,map_smul,map_smul,Pencil.perp_zero hp,
    Pencil.perp_fixed (Pencil.orth hp x),smul_zero,add_zero]

theorem radius_sq (hp : ‖p‖ = 1) (hs : 0 < s) (hr : s < r^2) (hx : x ∈ source p) :
    ‖perpOp p (stretch p r s x)‖^2 = r^2-s + 2*s*‖perpOp p x‖^2 := by
  have ht := hx.2.1
  have hd := sub_pos.mpr hr
  rw [plane hp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,factor,sq_sqrt (by positivity)]
  rw [add_mul,mul_right_comm,inv_mul_cancel₀ ht.ne',one_mul]

theorem injective (hp : ‖p‖ = 1) (hs : 0 < s) (hr : s < r^2) :
    InjOn (stretch p r s) (source p) := by
  intro x hx y hy he
  have ht : ‖perpOp p x‖^2 = ‖perpOp p y‖^2 := by
    have a := radius_sq hp hs hr hx
    rw [he,radius_sq hp hs hr hy] at a
    exact mul_left_cancel₀ (by positivity : 2*s ≠ 0) (add_left_cancel a.symm)
  have hf : factor p r s x = factor p r s y := by rw [factor,factor,ht]
  have hn : 0 < factor p r s x := by
    have := hx.2.1
    have := sub_pos.mpr hr
    unfold factor
    positivity
  have ha : ⟪p,x⟫ = ⟪p,y⟫ := by rw [← axial (r:=r) (s:=s) hp x,he,axial hp]
  rw [stretch,stretch,← hf,ha] at he
  have hh := smul_right_injective E3 hn.ne' (add_right_cancel he)
  rwa [perpOp_apply,perpOp_apply,ha,sub_left_inj] at hh

theorem image_shell (hp : ‖p‖ = 1) (hs : 0 < s) (hr : s < r^2) :
    stretch p r s '' source p = shell p r s := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨by rw [axial hp]; exact hx.1,?_⟩
    rw [radius_sq hp hs hr hx,abs_lt]
    constructor <;> nlinarith [hx.2.1,hx.2.2]
  intro hy
  let t := (‖perpOp p y‖^2-r^2+s)/(2*s)
  have ha := abs_lt.mp hy.2
  have ht : 0 < t := div_pos (by linarith) (by positivity)
  have hu : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hm : 0 < ‖perpOp p y‖^2 := by linarith
  let b := √(t / ‖perpOp p y‖^2)
  have hb : 0 < b := by unfold b; positivity
  let x := b • perpOp p y + ⟪p,y⟫ • p
  have hq : perpOp p x = b • perpOp p y := by
    unfold x
    rw [map_add,map_smul,map_smul,Pencil.perp_zero hp,
      Pencil.perp_fixed (Pencil.orth hp y),smul_zero,add_zero]
  have hn : ‖perpOp p x‖^2 = t := by
    rw [hq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    unfold b
    rw [sq_sqrt (by positivity),div_mul_cancel₀ _ hm.ne']
  have hv : ⟪p,x⟫ = ⟪p,y⟫ := by
    unfold x
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      ← real_inner_comm p (perpOp p y),Pencil.orth hp,real_inner_self_eq_norm_sq,hp]
    ring
  refine ⟨x,⟨by rw [hv]; exact hy.1,hn.symm ▸ ht,hn.symm ▸ hu⟩,?_⟩
  have hbt : b^2 = t / ‖perpOp p y‖^2 := sq_sqrt (by positivity)
  have he : factor p r s x * b = 1 := by
    have hd := sub_pos.mpr hr
    unfold factor
    rw [hn]
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow,sq_sqrt (by positivity),hbt]
    have e : 2*s*t = ‖perpOp p y‖^2-r^2+s := mul_div_cancel₀ _ (by positivity)
    have hnz : ‖perpOp p y‖ ≠ 0 := by intro h; rw [h] at hm; norm_num at hm
    field_simp
    nlinarith
  rw [stretch,hq,smul_smul,he,one_smul,hv,perpOp_apply,sub_add_cancel]
end Radial

end Flows.Billiards3D.Section.Polygon
end
