import Flows.Billiards3D.Rotation.RotationClear

/-! # Plane conditions for the first tangency strip -/

open Billiard3D Set
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {h t ε : ℝ} {q p Q v : E3}
  {i : Fin T.k} {z : Fin 3 → ℤ}

/-- The previous obstacle lies behind the plane.
The axial coordinate of the center is the negative of the signed projection. -/
theorem previous_behind (hq : ‖q-T.ctr i z‖ = T.radius i) (hp : ‖p‖ = 1)
    (hm : 0 ≤ ⟪q-T.ctr i z,p⟫) (ht : P.sf < t) (hv : ‖v‖ = 1)
    (hd : ‖Q-(q+t • p)‖ + (T.radius i+t)*‖v-p‖ ≤ P.sf/2) :
    -tanS (T.ctr i z) (Q,v) < -P.sf/2 := by
  let o := T.ctr i z
  have h₁ := abs_real_inner_le_norm (Q-(q+t • p)) v
  rw [hv,mul_one,show Q-(q+t • p) = (Q-o)-(q+t • p-o) by abel,inner_sub_left,sub_sub_sub_cancel_right] at h₁
  have h₂ := abs_real_inner_le_norm (q+t • p-o) (v-p)
  rw [inner_sub_right] at h₂
  have h₃ : ‖q+t • p-o‖ ≤ T.radius i+t := by
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,hp,mul_one,abs_of_pos (P.sf_pos.trans ht)]
    exact le_of_eq (congrArg (· + t) hq)
  have h₄ : ⟪q+t • p-o,p⟫ ≥ t := by
    rw [add_sub_right_comm,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hp]
    change 0 ≤ ⟪q-o,p⟫ at hm
    linarith
  change -⟪Q-o,v⟫ < -P.sf/2
  linarith only [ht,hd,h₄,(abs_le.mp h₁).1,
    (abs_le.mp (h₂.trans (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)))).1]

/-- Axial position on a near-tangent strip.
Use the whole free interval, including its endpoints. -/
theorem strip_ahead (he : 0 < ε)
    (hfree : ∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j w, T.radius j + ε ≤ ‖Q+s • v-T.ctr j w‖)
    (hs : -P.sf/2 ≤ -tanS (T.ctr i z) (Q,v))
    (hd : |tanH (T.ctr i z) (T.radius i) (Q,v)| ≤ ε^2) :
    2*P.sf < -tanS (T.ctr i z) (Q,v) := by
  by_contra! hn
  have h := hfree _ ⟨by linarith [P.sf_pos],hn⟩ i z
  rw [neg_smul,← sub_eq_add_neg,sub_right_comm] at h
  change T.radius i + ε ≤ ‖tanPerp (T.ctr i z) (Q,v)‖ at h
  unfold tanH at hd
  nlinarith [le_trans (le_abs_self _) hd,mul_pos (T.radius_pos i) he,T.radius_pos i]

/-- The clearance estimate implies readiness. -/
theorem clear_of_margin (he : 0 < ε)
    (hfree : ∀ s ∈ Icc (-P.sf) (2*P.sf), ∀ j w, T.radius j + ε ≤ ‖Q+s • v-T.ctr j w‖) :
    Clear T P (Q,v) := by
  intro s hs j w
  obtain ⟨h₁,h₂⟩ := abs_le.mp hs
  exact (lt_add_of_pos_right _ he).trans_le (hfree s ⟨h₁,by linarith [P.sf_pos]⟩ j w)

end Flows.Billiards3D.Front.Rotation
