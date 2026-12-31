import Flows.Billiards3D.Connectivity.OutgoingParameters
/-! # Strict reverse flight lists from a first mark to the base collision -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

def Back (T : Table) (u v : X) : Prop :=
  ∃ w : List (Label T), route (w.map wall) u = v ∧ DifferentiableAt ℝ (route (w.map wall)) u ∧
    (NoMore T u → NoMore T v)

theorem Back.refl (T : Table) (u : X) : Back T u u :=
  ⟨[],rfl,differentiableAt_id,id⟩

theorem Back.step (h : Hit (T.ctr b.1 b.2) (T.radius b.1) u)
    (ht : 0 < h.τ) (hi : ⟪u.2,h.normal⟫ < 0) (hv : advance (wall b) u = v)
    (hw : Back T v w) : Back T u w := by
  obtain ⟨l,he,hd,hn⟩ := hw
  subst v
  exact ⟨b::l,he,hd.comp u (one_diff h (T.radius_pos _) hi),fun hh => hn (hh.after h ht hi)⟩

def retrace (x : Positions) (i : ℤ) (t : ℝ) : X :=
  (x i + t • velocity x i, -velocity x i)

theorem retrace_step (hx : Converges a x z) (hi : 0 < ⟪velocity x i,T.nrm (x i)⟫)
    (ht : 0 < t) (hw : Back T (state (fun l => x (-l)) (-i)) w) :
    Back T (retrace x i t) w := by
  have hs := hx.sphere i
  have he : (retrace x i t).1 + t • (retrace x i t).2 = x i := by
    simp [retrace]
  let hit : Hit (T.ctr (z i).1 (z i).2) (T.radius (z i).1) (retrace x i t) :=
    ⟨t,ht.le,by rw [he];exact hs,by
      rw [he,← Table.nrm_eq hs]
      exact (show ⟪-velocity x i,T.nrm (x i)⟫ ≤ 0 by rw [inner_neg_left]; linarith)⟩
  have hm : hit.normal = T.nrm (x i) := by
    rw [Table.nrm_eq hs,Hit.normal]
    change _ • ((retrace x i t).1+t • (retrace x i t).2 - _) = _
    rw [he]
  have hn : ⟪(retrace x i t).2,hit.normal⟫ < 0 := by
    rw [hm]
    exact (show ⟪-velocity x i,T.nrm (x i)⟫ < 0 by rw [inner_neg_left]; linarith)
  refine Back.step (b:=z i) hit ht hn ?_ hw
  apply Prod.ext
  · change colPoint _ _ _ = x (- -i)
    rw [wall,← hit.point_eq (T.radius_pos _) (hit.colDisc_pos (T.radius_pos _) hn).2,neg_neg]
    exact he
  · rw [wall,reflected hit (T.radius_pos _) hn,hm]
    have hr := hx.reversed.reflection (-i-1)
    rw [sub_add_cancel,(hx.reverse_values i).2,neg_neg] at hr
    exact hr.symm

theorem retrace_link (hx : Converges a x z) (i : ℤ) :
    state (fun l => x (-l)) (-(i+1)) = retrace x i (length x i) := by
  rw [show -(i+1) = -i-1 by omega]
  apply Prod.ext
  · change x (-(-i-1)) = x i + length x i • velocity x i
    rw [show -(-i-1)=i+1 by omega,flight (hx.positive i)]
  · exact (hx.reverse_values i).2
end Flows.Billiards3D.Section.Polygon.Passage
end
