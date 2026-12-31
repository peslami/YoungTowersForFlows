import Flows.Billiards3D.TangentDirections.SecondTangencies
import Flows.Billiards3D.GrazingLimits.ContactSync

/-! # Uniqueness of a grazing on marked limit trajectories -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Pencil
variable {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ} {b : Label T}

structure TangentAt (T : Table) (x : Positions) (i : ℤ) (t : ℝ) (b : Label T) : Prop where
  time : t ∈ Icc 0 (length x i)
  sphere : ‖x i + t • velocity x i - T.ctr b.1 b.2‖ = T.radius b.1
  perp : ⟪velocity x i,x i + t • velocity x i - T.ctr b.1 b.2⟫ = 0

def FreeBoth (T : Table) (y : X) := NoMore T y ∧ NoMore T (y.1,-y.2)

theorem TangentAt.same {u : ℝ} (h : TangentAt T x i t b) (g : TangentAt T x i u b)
    (hv : ‖velocity x i‖ = 1) : t = u := by
  have ht := h.perp
  have hu := g.perp
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv] at ht hu
  linarith

theorem TangentAt.after {u : ℝ} {c : Label T} (h : TangentAt T x i u c) (hpos : t < u)
    (hv : ‖velocity x i‖ = 1) (hn : NoMore T (flow0 t (state x i))) : False := by
  have eq : (flow0 t (state x i)).1 + (u-t) • (flow0 t (state x i)).2 =
      x i + u • velocity x i := by
    change x i + t • velocity x i + (u-t) • velocity x i = _
    rw [add_assoc,← add_smul,add_sub_cancel]
  exact hn.excludes hv (sub_pos.mpr hpos) (b:=c) (by rw [eq];exact h.sphere)
    (by rw [eq];exact h.perp)

namespace Converges
theorem next_free (h : Converges a x z) (ht : TangentAt T x i t b)
    (hn : NoMore T (flow0 t (state x i))) : NoMore T (state x (i+1)) := by
  rcases ht.time.2.eq_or_lt with e|l
  · subst t
    have hs := ht.sphere
    have hp := ht.perp
    rw [← flight (h.positive i)] at hs hp
    have hg : ⟪velocity x i,T.nrm (x (i+1))⟫ = 0 := by
      rw [Table.nrm_eq hs,real_inner_smul_right,hp,mul_zero]
    rw [state,h.straight _ hg,flight (h.positive i)]
    exact hn
  exact h.later_free hn l

theorem later_unmarked (h : Converges a x z) (ht : TangentAt T x i t b)
    (hn : NoMore T (flow0 t (state x i))) {j : ℤ} (hj : i < j) (c : Label T) :
    ¬ IncomingMark T x j c := by
  have hfree : NoMore T (state x j) := by
    suffices ∀ n : ℕ, NoMore T (state x (i+1+n)) by
      simpa only [show i+1+((j-i-1).toNat : ℤ) = j by omega] using this (j-i-1).toNat
    intro n
    induction n with
    | zero => simpa using h.next_free ht hn
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact h.later_free (t:=0) (by rw [flow0_zero']; exact ih) (h.positive _)
  rintro ⟨u,hu,hs,hp⟩
  exact hfree.excludes (velocity_unit (h.positive j)) hu.1 (b:=c) hs hp

theorem reversed (h : Converges a x z) :
    Converges (fun n => (a n).rev) (fun i => x (-i)) (fun i => z (-i)) := by
  refine ⟨fun i => h.position (-i),fun i => ?_⟩
  simp only [Orbit.ball_rev]
  exact h.label _

theorem reverse_values (h : Converges a x z) (i : ℤ) :
    length (fun j => x (-j)) (-i-1) = length x i ∧
    velocity (fun j => x (-j)) (-i-1) = -velocity x i := by
  constructor
  · apply tendsto_nhds_unique (h.reversed.time (-i-1))
    simpa only [Orbit.length_rev,show -(-i-1)-1 = i by omega] using h.time i
  · apply tendsto_nhds_unique (h.reversed.direction (-i-1))
    simpa only [Orbit.v_rev,show -(-i-1)-1 = i by omega] using (h.direction i).neg

theorem reverse_mark (h : Converges a x z) (ht : TangentAt T x i t b) :
    TangentAt T (fun j => x (-j)) (-i-1) (length x i-t) b ∧
    flow0 (length x i-t) (state (fun j => x (-j)) (-i-1)) =
      (x i + t • velocity x i,-velocity x i) := by
  obtain ⟨hl,hv⟩ := h.reverse_values i
  have eq : x (-(-i-1)) + (length x i-t) • velocity (fun j => x (-j)) (-i-1) =
      x i + t • velocity x i := by
    rw [hv,show -(-i-1) = i+1 by omega,flight (h.positive i),smul_neg,sub_smul]
    abel
  refine ⟨⟨?_,?_,?_⟩,Prod.ext eq hv⟩
  · rw [hl];exact ⟨sub_nonneg.mpr ht.time.2,sub_le_self _ ht.time.1⟩
  · rw [eq];exact ht.sphere
  · rw [eq,hv,inner_neg_left,ht.perp,neg_zero]
end Converges
end Flows.Billiards3D.Section.Polygon
end
