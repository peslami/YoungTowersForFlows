import Flows.Billiards3D.Rectangles.CircuitArea

/-! # Proposition 18.1, Q7. Compare the mixed form with the coordinates on two sides -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Circuit
open Curvature

variable {T : Table} {z p q u v : Orbit T} {X Y : E3} {r t : ℝ}

/-- Two approximations on each side.
On a side of fixed past the coordinate difference is the projected position
chord up to the prescribed error. On a side of fixed future it is the
curvature difference applied to that projection, up to the same error. -/
structure UnstableSide (z p q : Orbit T) (X : E3) (r t : ℝ) : Prop where
  chord : ‖dq p q 0‖ ≤ r
  slope : ‖dv p q 0 - unstable z 0 (transverse (z.v 0) (dq p q 0))‖ ≤ t
  first : ‖X - transverse (z.v 0) (dq p q 0)‖ ≤ t

/-- Stable side. -/
structure StableSide (z p q : Orbit T) (Y : E3) (r t : ℝ) : Prop where
  chord : ‖dq p q 0‖ ≤ r
  slope : ‖dv p q 0 - stable z 0 (transverse (z.v 0) (dq p q 0))‖ ≤ t
  second : ‖Y - (unstable z 0 - stable z 0) (transverse (z.v 0) (dq p q 0))‖ ≤ t

/-- One pair of sides.
The bound also applies when the two chords have no common endpoint. -/
theorem mixed_error (D : Control T)
    (hp : ‖dv z p 0‖ ≤ r) (hq : ‖dv z q 0‖ ≤ r)
    (hu : ‖dv z u 0‖ ≤ r) (hv : ‖dv z v 0‖ ≤ r)
    (hY : ‖Y‖ ≤ r)
    (ha : UnstableSide z p q X r t) (hb : StableSide z u v Y r t) :
    |mixed p q u v - ⟪X,Y⟫| ≤ 2*r^3 + 4*t*r := by
  let a := transverse (z.v 0) (dq p q 0)
  let b := transverse (z.v 0) (dq u v 0)
  have h₁ := project_error hp hq hb.chord ha.slope
  have h₂ := project_error hu hv ha.chord hb.slope
  have h₃ := product_error ha.first hY
  have h₄ := product_error ((transverse.norm_le _ (z.v_unit 0)).trans ha.chord) hb.second
  change |⟪dv p q 0,dq u v 0⟫ - ⟪unstable z 0 a,b⟫| ≤ _ at h₁
  change |⟪dv u v 0,dq p q 0⟫ - ⟪stable z 0 b,a⟫| ≤ _ at h₂
  change |⟪X-a,Y⟫| ≤ _ at h₃
  change |⟪a,Y - (unstable z 0 - stable z 0) b⟫| ≤ _ at h₄
  rw [unstable_symm D] at h₁
  rw [real_inner_comm a] at h₂
  rw [inner_sub_left] at h₃
  rw [sub_apply,inner_sub_right,inner_sub_right] at h₄
  unfold mixed
  rw [abs_le] at *
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- Mean mixed form of the four pairs. -/
theorem area_error (D : Control T)
    (hp : ‖dv z p 0‖ ≤ r) (hq : ‖dv z q 0‖ ≤ r)
    (hu : ‖dv z u 0‖ ≤ r) (hv : ‖dv z v 0‖ ≤ r) (hY : ‖Y‖ ≤ r)
    (ha : UnstableSide z p q X r t) (hb : UnstableSide z v u X r t)
    (hc : StableSide z p v Y r t) (hd : StableSide z q u Y r t) :
    |pairingAt p q 0 + pairingAt q u 0 + pairingAt u v 0 + pairingAt v p 0 -
      ⟪X,Y⟫| ≤ 2*r^3 + 4*t*r := by
  have h₁ := abs_le.mp (mixed_error D hp hq hp hv hY ha hc)
  have h₂ := abs_le.mp (mixed_error D hp hq hq hu hY ha hd)
  have h₃ := abs_le.mp (mixed_error D hv hu hp hv hY hb hc)
  have h₄ := abs_le.mp (mixed_error D hv hu hq hu hY hb hd)
  rw [area,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

end Flows.Billiards3D.Section.Circuit
