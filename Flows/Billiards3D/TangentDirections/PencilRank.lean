import Flows.Billiards3D.TangentDirections.PencilRoute

/-! # Full rank on the plane of directions -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

/-- Adjoin one radial component to pass from a transverse injection to an
automorphism of the three-dimensional space. -/
theorem transverse_onto (hq : ‖q‖ = 1) (hl : 0 < l)
    (A : E3 →ₗ[ℝ] E3) (hA : ∀ z, ⟪z,p⟫ = 0 → l * ‖z‖ ≤ ‖perpOp q (A z)‖)
    (hy : ⟪y,q⟫ = 0) :
    ∃ z, ⟪z,p⟫ = 0 ∧ perpOp q (A z) = y ∧ l * ‖z‖ ≤ ‖y‖ := by
  let L : E3 →ₗ[ℝ] E3 := {
    toFun := fun z => perpOp q (A (perpOp p z)) + ⟪p,z⟫ • q
    map_add' := by intros; rw [map_add,map_add,map_add,inner_add_right,add_smul]; abel
    map_smul' := by intros; simp only [map_smul,real_inner_smul_right,smul_add,smul_smul,
      RingHom.id_apply] }
  have hL (z : E3) : ⟪L z,q⟫ = ⟪p,z⟫ := by
    change ⟪perpOp q _ + ⟪p,z⟫ • q,q⟫ = _
    rw [inner_add_left,orth hq,real_inner_smul_left,real_inner_self_eq_norm_sq,hq]
    ring
  have hL' (z : E3) (hz : ⟪L z,q⟫ = 0) : ⟪z,p⟫ = 0 ∧ L z = perpOp q (A z) := by
    rw [hL] at hz
    have he := (real_inner_comm p z).trans hz
    refine ⟨he,?_⟩
    change perpOp q (A (perpOp p z)) + ⟪p,z⟫ • q = _
    rw [hz,zero_smul,add_zero,perp_fixed he]
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨hp',he⟩ := hL' z (by rw [hz,inner_zero_left])
    have h := hA z hp'
    rw [← he,hz,norm_zero] at h
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h hl)
  obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp hinj y
  obtain ⟨hp',he⟩ := hL' z (by rw [hz,hy])
  exact ⟨z,hp',he.symm.trans hz,(hA z hp').trans_eq (congrArg norm (he.symm.trans hz))⟩

theorem foot_perp (hp : ‖x.2‖ = 1) (c : E3) : ⟪tanPerp c x,x.2⟫ = 0 := by
  rw [tanPerp,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hp,tanS]
  ring

theorem signed_deriv (hp : ‖x.2‖ = 1) (c : E3) (r : ℝ) (v : X) :
    DifferentiableAt ℝ (tanH c r) x ∧
    fderiv ℝ (tanH c r) x v =
      2 * ⟪tanPerp c x,perpOp x.2 (v.1+(-tanS c x) • v.2)⟫ := by
  have hd : DifferentiableAt ℝ (tanS c) x := (differentiableAt_fst.sub_const c).inner ℝ differentiableAt_snd
  have ha := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).sub_const c
  have hb := hd.hasFDerivAt.smul (hasFDerivAt_snd (p := x))
  have hn := (ha.sub hb).norm_sq.sub_const (r^2)
  refine ⟨hn.differentiableAt,?_⟩
  change HasFDerivAt (tanH c r) _ x at hn
  rw [hn.fderiv]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    sub_apply,
    add_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,
    nsmul_eq_mul,Nat.cast_ofNat]
  change 2 * ⟪tanPerp c x,v.1 - (tanS c x • v.2 + (fderiv ℝ (tanS c) x v) • x.2)⟫ = _
  rw [perpOp_apply]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,foot_perp hp,mul_zero]
  ring

end Flows.Billiards3D.Section.Polygon.Pencil
end
