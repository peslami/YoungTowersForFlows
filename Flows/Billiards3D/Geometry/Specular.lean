import Flows.Billiards3D.Geometry.Agreement

/-! # The flight and reflection equations for a bilateral orbit -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

variable {T : Table} (w : Orbit T)

/-- Collision coordinates.
The radial vector is measured from the center of the lifted ball. -/
def q (i : ℤ) := (w.col i).1
/-- V. -/
def v (i : ℤ) := (w.col i).2
/-- Radius. -/
def radius (i : ℤ) := T.radius (w.ball i).1
/-- Radial. -/
def radial (i : ℤ) := w.q i - T.ctr (w.ball i).1 (w.ball i).2
/-- Normal. -/
def normal (i : ℤ) := (w.radius i)⁻¹ • w.radial i
/-- Cosine. -/
def cosine (i : ℤ) := ⟪w.v i, w.normal i⟫

/-- Radius pos. -/
theorem radius_pos (i : ℤ) : 0 < w.radius i := T.radius_pos _
/-- Length pos. -/
theorem length_pos (i : ℤ) : 0 < w.length i := Table.tau1_pos (w.hit i)
/-- V unit. -/
theorem v_unit (i : ℤ) : ‖w.v i‖ = 1 := (w.outgoing i).1
/-- Radial norm. -/
theorem radial_norm (i : ℤ) : ‖w.radial i‖ = w.radius i := w.sphere i

/-- Normal unit. -/
theorem normal_unit (i : ℤ) : ‖w.normal i‖ = 1 := by
  rw [normal,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (w.radius_pos i)),
    radial_norm,inv_mul_cancel₀ (w.radius_pos i).ne']

/-- Cosine pos. -/
theorem cosine_pos (i : ℤ) : 0 < w.cosine i := by
  rw [cosine,normal,real_inner_smul_right]
  exact mul_pos (inv_pos.mpr (w.radius_pos i)) (w.outgoing i).2.choose_spec.choose_spec.2

/-- Cosine le one. -/
theorem cosine_le_one (i : ℤ) : w.cosine i ≤ 1 := by
  have he := abs_real_inner_le_norm (w.v i) (w.normal i)
  rw [normal_unit,v_unit,one_mul] at he
  exact (le_abs_self _).trans he

/-- Position and velocity at the next reflection.
The cosine is computed from the outgoing velocity. -/
theorem flight (i : ℤ) : w.q (i+1) = w.q i + w.length i • w.v i := by
  unfold q length v
  rw [← w.step,Table.F,Table.post_fst (w.hit i)]

/-- Incoming. -/
theorem incoming (i : ℤ) :
    w.v (i+1) = w.v i - (2 * ⟪w.v i,w.normal (i+1)⟫) • w.normal (i+1) := by
  let j := (w.ball (i+1)).1
  let u := (w.ball (i+1)).2
  have hs : ‖(w.col i).1 + T.tau1 (w.col i) • (w.col i).2 - T.ctr j u‖ = T.radius j := by
    change ‖w.q i + w.length i • w.v i - T.ctr j u‖ = _
    rw [← w.flight]
    exact w.sphere _
  obtain ⟨j',u',hc⟩ := Table.isCol_tau1 (w.hit i)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Table.obstacle_unique hs hc.2.1)
  have hn : w.normal (i+1) = (Table.hit hc).normal := by
    rw [normal,radial,w.flight]
    rfl
  rw [hn,v,← w.step,Table.F,Table.post_eq hc]
  rfl

/-- Incoming cosine. -/
theorem incoming_cosine (i : ℤ) : ⟪w.v i,w.normal (i+1)⟫ = -w.cosine (i+1) := by
  rw [cosine,w.incoming i,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,w.normal_unit]
  ring

/-- Reflection. -/
theorem reflection (i : ℤ) :
    w.v (i+1) = w.v i + (2*w.cosine (i+1)) • w.normal (i+1) := by
  rw [w.incoming i,w.incoming_cosine,mul_neg,neg_smul,sub_neg_eq_add]

/-- Iterate. -/
theorem iterate (i : ℤ) (n : ℕ) : T.F^[n] (w.col i) = w.col (i+n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,w.step,Nat.cast_succ,← add_assoc]

/-- A uniform incidence bound on all collision blocks. -/
def Incidence (T : Table) : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (u : Orbit T) (i : ℤ), ∃ j : ℤ, i < j ∧ j ≤ i+K ∧ c ≤ u.cosine j

end Flows.Billiards3D.Section.Orbit
