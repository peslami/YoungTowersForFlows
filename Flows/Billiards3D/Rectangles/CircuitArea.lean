import Flows.Billiards3D.Geometry.Reverse

/-! # Proposition 18.1, Q7. Evaluate the polygonal circuit by the mixed symplectic form -/

open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

namespace Curvature

/-- Limit symm. -/
theorem limit_symm {f : ℕ → Op} {U : Op} (h : Tendsto f atTop (𝓝 U))
    (hf : ∀ n, Form (f n)) (x y : E3) : ⟪U x,y⟫ = ⟪x,U y⟫ := by
  have hl : Continuous (fun X : Op => ⟪X x,y⟫) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have hr : Continuous (fun X : Op => ⟪x,X y⟫) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  exact tendsto_nhds_unique_of_eventuallyEq ((hl.tendsto _).comp h)
    ((hr.tendsto _).comp h) (Eventually.of_forall fun n => (hf n).symm x y)

/-- Symmetry of the unstable curvature. -/
theorem unstable_symm (d : Control T) (z : Orbit T) (i : ℤ) (x y : E3) :
    ⟪unstable z i x,y⟫ = ⟪x,unstable z i y⟫ :=
  limit_symm (tendsto_unstable d z i) (out_form z i) x y

/-- Symmetry of the stable curvature. -/
theorem stable_symm (d : Control T) (z : Orbit T) (i : ℤ) (x y : E3) :
    ⟪stable z i x,y⟫ = ⟪x,stable z i y⟫ := by
  have h := limit_symm (tendsto_before d z.rev (-i)) (K_form z.rev (-i)) x y
  simp only [stable,neg_apply,inner_neg_left,inner_neg_right,h]

end Curvature

namespace Circuit

/-- The mixed symplectic form on two chords.
Each chord is oriented from the first to the second displayed state. -/
def mixed (p q u v : Orbit T) :=
  ⟪dv p q 0,dq u v 0⟫ - ⟪dv u v 0,dq p q 0⟫

/-- Pairing around the four corners.
Orient the two unstable sides in the same direction, and likewise for the
two stable sides. The mean of the four mixed forms equals the sum of the
pairings in circuit order. -/
theorem area (p q u v : Orbit T) :
    pairingAt p q 0 + pairingAt q u 0 + pairingAt u v 0 + pairingAt v p 0 =
      (mixed p q p v + mixed p q q u + mixed v u p v + mixed v u q u) / 4 := by
  simp only [mixed,pairingAt,dq,dv,inner_add_left,inner_sub_left,inner_sub_right]
  ring

/-- The longitudinal velocity error.
Both endpoint velocities are compared with the same unit reference velocity. -/
theorem longitudinal {z w u : Orbit T} {r : ℝ} (hw : ‖dv z w 0‖ ≤ r)
    (hu : ‖dv z u 0‖ ≤ r) : |⟪z.v 0,dv w u 0⟫| ≤ r^2 := by
  have h (a : Orbit T) (ha : ‖dv z a 0‖ ≤ r) :
      0 ≤ 1 - ⟪z.v 0,a.v 0⟫ ∧ 1 - ⟪z.v 0,a.v 0⟫ ≤ r^2 := by
    have he := norm_sub_sq_real (a.v 0) (z.v 0)
    rw [a.v_unit,z.v_unit,real_inner_comm] at he
    unfold dv at ha
    exact ⟨by nlinarith [sq_nonneg ‖a.v 0-z.v 0‖],by nlinarith [norm_nonneg (a.v 0-z.v 0)]⟩
  rw [dv,inner_sub_right]
  exact abs_le.mpr ⟨by linarith [h w hw,h u hu],by linarith [h w hw,h u hu]⟩

/-- Product error. -/
theorem product_error {x y : E3} {r t : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ t) :
    |⟪x,y⟫| ≤ r*t :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

/-- Projection of one velocity pairing.
Project the position chord before replacing the velocity chord by the slope. -/
theorem project_error {z p q : Orbit T} {r t : ℝ} {a b : E3}
    (hp : ‖dv z p 0‖ ≤ r) (hq : ‖dv z q 0‖ ≤ r)
    (ha : ‖a‖ ≤ r) (hb : ‖dv p q 0 - b‖ ≤ t) :
    |⟪dv p q 0,a⟫ - ⟪b,transverse (z.v 0) a⟫| ≤ r^3 + t*r := by
  have hh : ⟪dv p q 0,a⟫ - ⟪b,transverse (z.v 0) a⟫ =
      ⟪z.v 0,dv p q 0⟫ * ⟪z.v 0,a⟫ + ⟪dv p q 0-b,transverse (z.v 0) a⟫ := by
    simp only [transverse,inner_sub_left,inner_sub_right,real_inner_smul_right,
      real_inner_comm (dv p q 0) (z.v 0)]
    ring
  rw [hh]
  refine (abs_add_le _ _).trans (add_le_add ?_
    (product_error hb ((transverse.norm_le _ (z.v_unit 0)).trans ha)))
  rw [abs_mul,pow_succ]
  have h := product_error (z.v_unit 0).le ha
  rw [one_mul] at h
  exact mul_le_mul (longitudinal hp hq) h (abs_nonneg _) (sq_nonneg _)

end Circuit
end Flows.Billiards3D.Section
