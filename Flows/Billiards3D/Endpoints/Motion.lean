import Flows.Billiards3D.Geometry.Reverse

/-! # Linearized position and velocity along a finite flight sequence -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} (z : Orbit T) (i : ℤ)

/-- Linearized motion from a collision.
The output at the last collision is taken after reflection. -/
def motion : ℕ → E3 → E3 → E3 × E3
  | 0, x, y => (x,y)
  | n+1, x, y =>
    let h := motion n x y
    let p := i+n
    let a := rho z (p+1) (h.1 + z.length p • h.2)
    (a,rho z (p+1) h.2 + J z (p+1) a)

/-- Motion succ. -/
theorem motion_succ (n : ℕ) (x y : E3) :
    let h := motion z i n x y
    let p := i+n
    let a := rho z (p+1) (h.1 + z.length p • h.2)
    motion z i (n+1) x y = (a,rho z (p+1) h.2 + J z (p+1) a) := by
  rw [motion]

/-- Motion sub. -/
theorem motion_sub (n : ℕ) (x y a b : E3) :
    motion z i n (x-a) (y-b) = motion z i n x y - motion z i n a b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [motion_succ,ih,Prod.fst_sub,Prod.snd_sub,smul_sub,map_add,map_sub]
    ext1 <;> simp only [Prod.fst_sub,Prod.snd_sub] <;> abel

/-- Motion smul. -/
theorem motion_smul (n : ℕ) (s : ℝ) (x y : E3) :
    motion z i n (s • x) (s • y) = s • motion z i n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [motion_succ,ih,Prod.smul_fst,Prod.smul_snd,map_add,map_smul]
    ext1 <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_add] <;> module

/-- Motion add. -/
theorem motion_add (m n : ℕ) (x y : E3) :
    motion z i (m+n) x y = motion z (i+m) n (motion z i m x y).1 (motion z i m x y).2 := by
  induction n with
  | zero => rw [add_zero,motion]
  | succ n ih =>
    rw [← add_assoc,motion_succ,motion_succ z (i+m),ih,Nat.cast_add,← add_assoc i]

/-- Position part of the point source map. -/
def beam (n : ℕ) : Op :=
  LinearMap.toContinuousLinearMap {
    toFun := fun y => (motion z i n 0 y).1
    map_add' := by
      intro a b
      have h := congrArg Prod.fst (motion_sub z i n 0 (a+b) 0 b)
      simp only [sub_zero,add_sub_cancel_right,Prod.fst_sub] at h
      exact (sub_eq_iff_eq_add.mp h.symm)
    map_smul' := by
      intro s y
      simpa using congrArg Prod.fst (motion_smul z i n s 0 y) }

/-- Beam apply. -/
theorem beam_apply (n : ℕ) (y : E3) : beam z i n y = (motion z i n 0 y).1 := rfl

/-- Beam one. -/
theorem beam_one (y : E3) : beam z i 1 y = rho z (i+1) (z.length i • y) := by
  simp [beam_apply,motion]

/-- The point source graph at every later collision. -/
theorem beam_graph (n : ℕ) (y : E3) :
    (motion z i (n+1) 0 y).2 =
      out z (i+n+1) n (beam z i (n+1) y) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,add_zero,beam_one,motion_succ,motion,Nat.cast_zero,add_zero,
      zero_add,out,theta,add_apply,mul_apply_eq_comp,mul_apply_eq_comp,K_initial]
    simp only [rho,reflect_twice (z.normal_unit _),smul_apply,one_apply_eq_self,
      inv_smul_smul₀ (z.length_pos i).ne']
  | succ n ih =>
    let j := i+n+1
    have hh := (K_flight z j n (beam z i (n+1) y)).2
    rw [beam_apply,motion_succ,ih,Nat.cast_add,Nat.cast_one,← add_assoc,← beam_apply,
      show out z (i+n+1+1) (n+1) = theta z (i+n+1+1) (K z (i+n+1+1) (n+1)) from rfl,
      theta,add_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    simp only [rho,reflect_twice (z.normal_unit _)]
    rw [show i+n+1 = j from rfl,hh]

/-- Transverse position update for a point source. -/
theorem beam_step (n : ℕ) (y : E3) :
    let j := i+n+1
    beam z i (n+1+1) y =
      rho z (j+1) ((1 + z.length j • out z j n) (beam z i (n+1) y)) := by
  intro j
  rw [beam_apply,motion_succ,beam_graph,Nat.cast_add,Nat.cast_one,← add_assoc]
  rfl

end Flows.Billiards3D.Section.Curvature
end
