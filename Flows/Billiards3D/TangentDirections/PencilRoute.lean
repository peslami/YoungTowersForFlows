import Flows.Billiards3D.TangentDirections.PencilStep

/-! # Arbitrary finite lists of strict collisions ending before the test sphere -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

abbrev Walls := List (E3 × ℝ)

def advance (a : E3 × ℝ) (x : X) := (colPoint a.1 a.2 x,colVel a.1 a.2 x)

def route : Walls → X → X
  | [] => id
  | a::w => route w ∘ advance a

/-- The flight to the terminal tangency is tested separately. -/
inductive Regular (l : ℝ) : Walls → X → Prop where
  | nil (x : X) : Regular l [] x
  | step {x : X} {c : E3} {r : ℝ} {w : Walls} (h : Hit c r x)
      (hr : 0 < r) (hi : ⟪x.2,h.normal⟫ < 0) (ht : l ≤ h.τ)
      (tail : Regular l w (advance (c,r) x)) : Regular l ((c,r)::w) x

variable {w : Walls} {c : E3}

theorem one_diff (h : Hit c r x) (hr : 0 < r) (hi : ⟪x.2,h.normal⟫ < 0) :
    DifferentiableAt ℝ (advance (c,r)) x :=
  (h.fderiv_colPoint hr hi).1.prodMk (h.fderiv_colVel hr hi).1

theorem one_deriv (h : Hit c r x) (hr : 0 < r) (hi : ⟪x.2,h.normal⟫ < 0) (v : X) :
    fderiv ℝ (advance (c,r)) x v =
      (projOp h.normal x.2 (v.1+h.τ • v.2),dpOne r⁻¹ h.normal x.2 h.τ v) := by
  unfold advance
  rw [(h.fderiv_colPoint hr hi).1.fderiv_prodMk (h.fderiv_colVel hr hi).1,
    ContinuousLinearMap.prod_apply,(h.fderiv_colPoint hr hi).2,h.fderiv_colVel_eq_dpOne hr hi]

theorem Regular.diff (h : Regular l w x) : DifferentiableAt ℝ (route w) x := by
  induction h with
  | nil => exact differentiableAt_id
  | step h hr hi _ _ ih => exact ih.comp _ (one_diff h hr hi)

theorem reflected (h : Hit c r x) (hr : 0 < r) (hi : ⟪x.2,h.normal⟫ < 0) :
    (advance (c,r) x).2 = reflOp h.normal x.2 :=
  (h.pout_eq hr (h.colDisc_pos hr hi).2).symm

theorem Regular.speed (h : Regular l w x) (hx : ‖x.2‖ = 1) : ‖(route w x).2‖ = 1 := by
  induction h with
  | nil => exact hx
  | step h hr hi _ _ ih =>
    apply ih
    rw [reflected h hr hi,norm_reflOp (h.norm_normal hr),hx]

/-- Each strict intermediate hit preserves the projected length and the
nonnegative pairing. Free flight does not decrease that length. -/
theorem Regular.bound (h : Regular l w x) (hl : 0 ≤ l) (hx : ‖x.2‖ = 1)
    {a : ℝ} (hv : ⟪v.2,x.2⟫ = 0) (he : 0 ≤ ⟪v.1,v.2⟫)
    (hb : ∀ t ≥ l, a ≤ ‖perpOp x.2 (v.1+t • v.2)‖) :
    ∀ t ≥ l, a ≤ ‖perpOp (route w x).2
      ((fderiv ℝ (route w) x v).1+t • (fderiv ℝ (route w) x v).2)‖ := by
  induction h generalizing v with
  | nil => simpa only [route,fderiv_id,ContinuousLinearMap.id_apply,id_eq] using hb
  | @step x c r w h hr hi ht tail ih =>
    let u := fderiv ℝ (advance (c,r)) x v
    have hu : ⟪u.2,(advance (c,r) x).2⟫ = 0 ∧ 0 ≤ ⟪u.1,u.2⟫ := by
      unfold u
      rw [one_deriv h hr hi,reflected h hr hi]
      exact reflected_cone (h.norm_normal hr) hi hr hv he (hl.trans ht)
    have hh : ‖(advance (c,r) x).2‖ = 1 := by
      rw [reflected h hr hi,norm_reflOp (h.norm_normal hr),hx]
    have ha : a ≤ ‖perpOp (advance (c,r) x).2 u.1‖ := by
      unfold u
      rw [one_deriv h hr hi,reflected h hr hi,reflected_gain (h.norm_normal hr) hx hi]
      exact hb h.τ ht
    rw [route,fderiv_comp _ tail.diff (one_diff h hr hi)]
    exact ih hh hu.1 hu.2 (fun t h' => ha.trans (expanding hu.1 hu.2 (hl.trans h')))

theorem Regular.gain (h : Regular l w x) (hl : 0 ≤ l) (hx : ‖x.2‖ = 1)
    (ht : l ≤ t) (hy : ⟪y,x.2⟫ = 0) (b : ℝ) :
    let v := fderiv ℝ (route w) x (b • x.2,y)
    l*‖y‖ ≤ ‖perpOp (route w x).2 (v.1+t • v.2)‖ := by
  apply h.bound hl hx (v := (b • x.2,y)) hy _ _ t ht
  · change 0 ≤ ⟪b • x.2,y⟫
    rw [real_inner_smul_left,real_inner_comm y x.2,hy,mul_zero]
  · intro s hs
    change l * ‖y‖ ≤ ‖perpOp x.2 (b • x.2+s • y)‖
    rw [map_add,map_smul,perp_zero hx,smul_zero,zero_add,map_smul,perp_fixed hy,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (hl.trans hs)]
    exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)

end Flows.Billiards3D.Section.Polygon.Pencil
end
