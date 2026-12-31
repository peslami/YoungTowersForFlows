import Flows.Billiards3D.Connectivity.FirstContact
import Mathlib.MeasureTheory.Function.Jacobian
/-! # Packing the two radial scales and the cone factor into tangent parameters -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

def source (b : Label T) := tangent (T.ctr b.1 b.2) (T.radius b.1)

def pack (T : Table) (m : Fin T.k) (v u : X) : X :=
  (‖v.1‖ • ((T.radius m)⁻¹ • (u.1 - T.ctr m 0)), ‖frame v‖ • u.2)

def ray (w : X) (s : ℝ) (u : X) : X := w + s • (u-w)

def sweep (m : Fin T.k) (b : Label T) (l : List (Label T)) (w v : X) :=
  ray w ⟪direct v.1,v.2⟫ (pack T m v (route (l.map wall) (source b v)))

theorem pack_out (_hu : u ∈ Ω) (h : ‖v.1‖ = ‖u.1‖) (h' : ‖frame v‖ = ‖u.2‖) :
    pack T m v (out T m u) = u := by
  simp only [pack,out,add_sub_cancel_left,inv_smul_smul₀ (T.radius_pos m).ne',h,h',norm_direct]

theorem source_exists (hu : u ∈ Ω) (s : ℝ) (b : Label T) {q p : E3} (hp : ‖p‖ = 1)
    (hq : ‖q - T.ctr b.1 b.2‖ = T.radius b.1) (ho : ⟪p,q - T.ctr b.1 b.2⟫ = 0) :
    ∃ v : X, v.1 ≠ 0 ∧ frame v ≠ 0 ∧ source b v = (q,p) ∧
      ‖v.1‖ = ‖u.1‖ ∧ ‖frame v‖ = ‖u.2‖ ∧ ⟪direct v.1,v.2⟫ = s := by
  let n := (T.radius b.1)⁻¹ • (q - T.ctr b.1 b.2)
  have hn : ‖n‖ = 1 := by
    rw [show n = _ from rfl,norm_smul,hq,Real.norm_eq_abs,abs_of_pos
      (inv_pos.mpr (T.radius_pos _)),inv_mul_cancel₀ (T.radius_pos _).ne']
  have hpn : ⟪p,n⟫ = 0 := by rw [real_inner_smul_right,ho,mul_zero]
  let v : X := (‖u.1‖ • p, ‖u.2‖ • n + s • p)
  have ha : ‖v.1‖ = ‖u.1‖ := by simp [v,norm_smul,hp]
  have hd : direct v.1 = p := by
    rw [direct,ha]
    exact inv_smul_smul₀ (norm_ne_zero_iff.mpr (nonzero hu).1) p
  have hs : ⟪direct v.1,v.2⟫ = s := by
    rw [hd]
    change ⟪p,‖u.2‖ • n + s • p⟫ = s
    rw [inner_add_right,real_inner_smul_right,hpn,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hp]
    ring
  have hf : frame v = ‖u.2‖ • n := by
    rw [frame,perpOp_apply,hs,hd]
    exact add_sub_cancel_right _ _
  have hb : ‖frame v‖ = ‖u.2‖ := by simp [hf,norm_smul,hn]
  refine ⟨v,norm_ne_zero_iff.mp (ha.trans_ne (norm_ne_zero_iff.mpr (nonzero hu).1)),
    norm_ne_zero_iff.mp (hb.trans_ne (norm_ne_zero_iff.mpr (nonzero hu).2)),?_,ha,hb,hs⟩
  have he : direct (frame v) = n := by
    rw [direct,hb,hf,inv_smul_smul₀ (norm_ne_zero_iff.mpr (nonzero hu).2)]
  rw [source,tangent,hd,he]
  simp only [n,smul_inv_smul₀ (T.radius_pos b.1).ne',add_sub_cancel]

theorem sweep_diff (h : v.1 ≠ 0) (h' : frame v ≠ 0) {l : List (Label T)}
    (hd : DifferentiableAt ℝ (route (l.map wall)) (source b v)) (w : X) :
    DifferentiableAt ℝ (sweep m b l w) v := by
  have hf := (frame_deriv (y:=0) h (by simp)).1
  have ht : DifferentiableAt ℝ (source b) v :=
    (tangent_deriv (y:=0) h h' _ _ (by simp)).1
  have hr := hd.comp v ht
  have hp := (direct_diff h).comp v (differentiableAt_fst (𝕜:=ℝ))
  have he := (differentiableAt_fst (𝕜:=ℝ) (p:=v)).norm ℝ h
  have hh := hf.norm ℝ h'
  have hs := hp.inner ℝ differentiableAt_snd
  have hn := he.smul ((hr.fst.sub_const (T.ctr m 0)).const_smul (T.radius m)⁻¹)
  have hv := hh.smul hr.snd
  exact (hs.smul ((hn.prodMk hv).sub_const w)).const_add w
end Flows.Billiards3D.Section.Polygon.Passage
end
