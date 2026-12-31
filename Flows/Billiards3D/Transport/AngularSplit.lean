import Billiard3D.Coupling.GrowChain

/-! # The angular and tangential parts of one regular impact -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular

/-- Mat. -/
abbrev Mat := E3 →ₗ[ℝ] E3
variable {n p z : E3} {X Y K : Mat} {s τ κ c D b : ℝ}

/-- Res. -/
def res (s : ℝ) (Y : Mat) := Ring.inverse (1 + s • Y)

/-- Outgoing. -/
def outgoing (κ : ℝ) (n p : E3) (τ : ℝ) (K : Mat) :=
  thetaOp κ n p (Uop τ K)

/-- Position. -/
def position (κ : ℝ) (n p : E3) (τ s : ℝ) (K : Mat) : Mat :=
  (1 + s • outgoing κ n p τ K) * reflOp n * (1 + τ • K)

/-- InversePosition. -/
def inversePosition (κ : ℝ) (n p : E3) (τ s : ℝ) (K : Mat) : Mat :=
  res τ K * reflOp n * res s (outgoing κ n p τ K)

variable {w : E3} {r b₀ : ℝ}

/-- Tangent. -/
def tangent (κ : ℝ) (n p : E3) (τ s : ℝ) (K : Mat) (w : E3) :=
  res τ K (τ • w + s • reflOp n (normalMap κ n p τ s K w))

/-- Apply add. -/
theorem apply_add (K : Mat) (s : ℝ) (v : E3) : (1+s • K) v = v + s • K v := rfl

/-- Tangent image. -/
theorem tangent_image (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hi : ⟪p,n⟫ ≠ 0)
    (ht : IsUnit (1 + τ • K)) (hs : IsUnit (1 + s • outgoing κ n p τ K)) (w : E3) :
    position κ n p τ s K (tangent κ n p τ s K w) =
      (dPhiOne κ n p τ (τ+s) (0,w)).1 := by
  let X := outgoing κ n p τ K
  let N := normalMap κ n p τ s K w
  have h1 : (1+τ • K) (tangent κ n p τ s K w) = τ • w + s • reflOp n N :=
    resolvent_eq ht _
  have h2 : N + s • X N = reflOp n (res τ K w) := resolvent_eq hs _
  have h3 : dpOne κ n p τ (0,w) = reflOp n (res τ K w) + τ • X (reflOp n w) := by
    rw [dpOne_zero hn hp hi κ τ (Uop τ K),res,← sub_smul_Uop ht,map_sub,map_smul]
    unfold X outgoing
    module
  change (1+s • X) (reflOp n ((1+τ • K) _)) = _
  rw [h1,map_add,map_smul,map_smul,reflOp_reflOp hn,dPhiOne,h3,← h2,
    add_sub_cancel_left,zero_add,apply_add,map_add,map_smul,map_smul,map_smul]
  module

/-- Tangent transport. -/
theorem tangent_transport (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hi : ⟪p,n⟫ ≠ 0)
    (ht : IsUnit (1 + τ • K)) (hs : IsUnit (1 + s • outgoing κ n p τ K)) (y : E3) :
    dPhiOne κ n p τ (τ+s) (y,K y) =
      (position κ n p τ s K y,Uop s (outgoing κ n p τ K) (position κ n p τ s K y)) := by
  have h1 := dPhiOne_fst hn hp hi κ τ (τ+s) ht y
  rw [add_sub_cancel_left] at h1
  refine Prod.ext h1 ?_
  have h2 : dpOne κ n p τ (y,K y) =
      Kop κ n p (Uop τ K) (reflOp n (y + τ • K y)) := by
    rw [dpOne,Kop]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,
      reflOp_reflOp hn,Uop_apply_add ht,curvOp,map_smul,smul_smul]
    congr 2
    ring
  change dpOne _ _ _ _ _ = Uop s _ ((1+s • outgoing κ n p τ K) (reflOp n ((1+τ • K) y)))
  rw [apply_add, Uop_apply_add hs,outgoing,thetaOp_eq_Kop hn hp hi,h2]
  rfl

/-- Split. -/
theorem split (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hi : ⟪p,n⟫ ≠ 0)
    (ht : IsUnit (1 + τ • K)) (hs : IsUnit (1 + s • outgoing κ n p τ K)) (w : E3) :
    let y := tangent κ n p τ s K w
    dPhiOne κ n p τ (τ+s) (0,w) =
      dPhiOne κ n p τ (τ+s) (y,K y) + (0,normalMap κ n p τ s K w) := by
  intro y
  rw [tangent_transport hn hp hi ht hs]
  unfold y
  rw [tangent_image hn hp hi ht hs]
  exact Prod.ext (add_zero _).symm
    ((sub_eq_iff_eq_add'.mp (sub_Uop_eq_normalMap hn hp hi κ τ s ht hs w)))


/-- Res bound. -/
theorem res_bound (ht : 0 ≤ τ) (hk : ∀ v, 0 ≤ ⟪v,K v⟫) (w : E3) :
    ‖res τ K w‖ ≤ ‖w‖ := by
  have h := norm_le_norm_add_smul (w := res τ K w) (Tw := K (res τ K w)) (b := 0)
    ht (by rw [zero_mul]; exact hk _)
  rw [mul_zero,add_zero,one_mul,show res τ K w + τ • K (res τ K w) = w from
    resolvent_eq (isUnit_one_add_smul ht hk) w] at h
  exact h

/-- Through hit. -/
theorem through_hit {o : E3} {x : E3 × E3} (j : Hit o r x) (hr : 0 < r)
    (hp : ‖x.2‖ = 1) (hi : ⟪x.2,j.normal⟫ < 0) (hs : 0 ≤ s) (hb : 0 ≤ b₀)
    (hsym : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) (hz : K x.2 = 0)
    (hK : ∀ v, ⟪v,x.2⟫ = 0 → b₀ * ‖v‖^2 ≤ ⟪v,K v⟫) (hw : ⟪w,x.2⟫ = 0) :
    let y := tangent r⁻¹ j.normal x.2 j.τ s K w
    let N := normalMap r⁻¹ j.normal x.2 j.τ s K w
    let D := fderiv ℝ (flowOne o r (j.τ+s)) x
    D (0,w) = D (y,K y) + (0,N) ∧ ‖y‖ ≤ (j.τ+s)*‖w‖ ∧
      ‖N‖ ≤ (1+j.τ*b₀)⁻¹ * ‖w‖ := by
  intro y N D
  have hn := j.norm_normal hr
  have ht := j.τ_nonneg
  obtain ⟨h1,h2,h3⟩ := norm_normalMap_le hn hp hi (inv_pos.mpr hr).le ht hs hb hsym hz hK
  refine ⟨?_,?_,h3 w hw⟩
  · unfold D
    rw [(j.fderiv_flowOne hr hi _).2,(j.fderiv_flowOne hr hi _).2]
    exact split hn hp hi.ne h1 h2 w
  · have hN : ‖N‖ ≤ ‖w‖ := (h3 w hw).trans
      (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀
        (le_add_of_nonneg_right (mul_nonneg ht hb))))
    refine (res_bound ht (nonneg_of_perp hp hb hsym hz hK) _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg hs,norm_reflOp hn,add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hN hs)

/-- Res perp. -/
theorem res_perp (hi : IsUnit (1+τ • K)) (hs : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫)
    (hz : K p = 0) (hw : ⟪w,p⟫ = 0) : ⟪res τ K w,p⟫ = 0 := by
  rw [res,← sub_smul_Uop hi,inner_sub_left,real_inner_smul_left,Uop_symm hi hs,
    Uop_apply_of_eq_zero hz,inner_zero_right,hw,mul_zero,sub_zero]

/-- Perpendicular. -/
theorem perpendicular (hn : ‖n‖ = 1) (hp : ‖p‖ = 1) (hi : ⟪p,n⟫ ≠ 0)
    (ht : IsUnit (1+τ • K)) (hu : IsUnit (1+s • outgoing κ n p τ K))
    (hs : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) (hz : K p = 0) (hw : ⟪w,p⟫ = 0) :
    ⟪normalMap κ n p τ s K w,reflOp n p⟫ = 0 ∧ ⟪tangent κ n p τ s K w,p⟫ = 0 := by
  have h0 : outgoing κ n p τ K (reflOp n p) = 0 := by
    rw [outgoing,thetaOp_eq_Kop hn hp hi]
    exact Kop_apply_pout hn hi κ (Uop_apply_of_eq_zero hz)
  have h1 : ⟪normalMap κ n p τ s K w,reflOp n p⟫ = 0 :=
    res_perp hu (thetaOp_symm _ (Uop_symm ht hs)) h0
      ((inner_reflOp_reflOp hn _ _).trans (res_perp ht hs hz hw))
  refine ⟨h1,res_perp ht hs hz ?_⟩
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_reflOp_left,h1,hw]
  ring

/-- Normal. -/
def normal (κ : ℝ) (n p : E3) (τ s : ℝ) (K : Mat) :=
  (normalMap κ n p τ s K).toContinuousLinearMap.comp (perp p)

/-- Act. -/
theorem act (hw : ⟪w,p⟫ = 0) :
    normal κ n p τ s K w = normalMap κ n p τ s K w := by
  simp [normal,perp_of_orthogonal hw]

/-- Transverse. -/
theorem transverse (hp : ‖p‖ = 1) (hn : ‖n‖ = 1) (hi : ⟪p,n⟫ < 0)
    (hk : 0 ≤ κ) (ht : 0 ≤ τ) (hs : 0 ≤ s) (hb : 0 ≤ b)
    (hsym : ∀ v w, ⟪K v,w⟫ = ⟪v,K w⟫) (hz : K p = 0)
    (hK : ∀ v, ⟪v,p⟫ = 0 → b * ‖v‖^2 ≤ ⟪v,K v⟫) :
    ‖normal κ n p τ s K‖ ≤ (1+τ*b)⁻¹ ∧
    ∀ v, ⟪normal κ n p τ s K v,reflOp n p⟫ = 0 := by
  obtain ⟨hu,hv,hw⟩ := norm_normalMap_le hn hp hi hk ht hs hb hsym hz hK
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    exact (hw _ (inner_perp_left_self hp v)).trans
      (mul_le_mul_of_nonneg_left (norm_perp_le hp v) (by positivity))
  · intro v
    exact (perpendicular hn hp hi.ne hu hv hsym hz (inner_perp_left_self hp v)).1

end Flows.Billiards3D.Front.Angular
