import Flows.Billiards3D.Geometry.Specular

/-! # Variation of the scalar product along two regular orbits -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Differences in the common lift.
Subtract the ball centers before comparing positions. On a common
itinerary this removes exactly the constant lattice translation. -/
def dq (w u : Orbit T) (i : ℤ) := u.radial i - w.radial i
/-- Velocity difference. -/
def dv (w u : Orbit T) (i : ℤ) := u.v i - w.v i
/-- Negative scalar product. -/
def D (w u : Orbit T) (i : ℤ) := -⟪dq w u i,dv w u i⟫

/-- Radius. -/
theorem Agree.radius (h : Agree w u A) (hi : i ∈ A) : u.radius i = w.radius i := by
  obtain ⟨a,ha⟩ := agree_iff.mp h
  unfold Orbit.radius
  rw [(ha i hi).1]

/-- A constant translation on the entire common itinerary. -/
theorem Agree.positions (h : Agree w u A) :
    ∃ a, ∀ i ∈ A, dq w u i = u.q i - (w.q i + Billiard3D.lattice a) := by
  obtain ⟨a,ha⟩ := agree_iff.mp h
  refine ⟨a,fun i hi => ?_⟩
  unfold dq Orbit.radial
  rw [(ha i hi).1,(ha i hi).2,Table.ctr_add_lattice]
  abel

/-- Flight. -/
theorem Agree.flight (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    dq w u (i+1) = dq w u i + (u.length i • u.v i - w.length i • w.v i) := by
  obtain ⟨a,ha⟩ := h.positions
  rw [ha _ hi,ha _ hj,w.flight,u.flight]
  abel

/-- The same scalar identity on each sphere.
We use it for unit velocities and for the radial vectors. -/
theorem weighted_difference {x y : E3} (h : ‖x‖ = ‖y‖) (a b : ℝ) :
    ⟪a • x - b • y,x-y⟫ = (a+b)/2 * ‖x-y‖^2 := by
  rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
    norm_sub_sq_real,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,h,real_inner_comm x y]
  ring

/-- Reflect. -/
theorem Agree.reflect (h : Agree w u A) (hj : i+1 ∈ A) :
    ⟪dq w u (i+1),dv w u (i+1) - dv w u i⟫ =
      (w.cosine (i+1) + u.cosine (i+1)) / w.radius (i+1) * ‖dq w u (i+1)‖^2 := by
  have he : dv w u (i+1) - dv w u i =
      (2 * u.cosine (i+1) * (w.radius (i+1))⁻¹) • u.radial (i+1) -
      (2 * w.cosine (i+1) * (w.radius (i+1))⁻¹) • w.radial (i+1) := by
    unfold dv
    rw [u.reflection,w.reflection,Orbit.normal,Orbit.normal,h.radius hj,smul_smul,smul_smul]
    abel
  have hn : ‖u.radial (i+1)‖ = ‖w.radial (i+1)‖ := by
    rw [u.radial_norm,w.radial_norm,h.radius hj]
  rw [he,real_inner_comm]
  unfold dq
  rw [weighted_difference hn,div_eq_mul_inv _ (w.radius _)]
  ring

/-- Lemma 19.2(i) (Variation at a collision). Both terms measure loss of the scalar quantity. -/
theorem Agree.energy (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    D w u i - D w u (i+1) =
      (w.length i + u.length i)/2 * ‖dv w u i‖^2 +
      (w.cosine (i+1) + u.cosine (i+1)) / w.radius (i+1) * ‖dq w u (i+1)‖^2 := by
  have he : ⟪dq w u (i+1) - dq w u i,dv w u i⟫ =
      (w.length i + u.length i)/2 * ‖dv w u i‖^2 := by
    rw [h.flight hi hj,add_sub_cancel_left,add_comm (w.length i)]
    exact weighted_difference ((u.v_unit i).trans (w.v_unit i).symm) _ _
  rw [← he,← h.reflect hj,inner_sub_left,inner_sub_right]
  unfold D
  ring

end Flows.Billiards3D.Section
