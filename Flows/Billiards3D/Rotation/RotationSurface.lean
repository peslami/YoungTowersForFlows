import Billiard3D.Coupling.BallChild

/-! # Recentring a parametrized front over the tangent plane -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {T : Table} {P : Params} {G : Coll}
  {z u v y : E2} {d e t h l r L κ A C B : ℝ} {q p : E2 → E3}
  {O : E3 ≃ₗᵢ[ℝ] E3} {W : StdGraph}

/-- Surface. -/
structure Surface (P : Params) (q p : E2 → E3) (z : E2) (d L : ℝ) : Prop where
  radius : 0 < d
  lower : 0 < L
  smooth : ∀ u ∈ ball z d, ContDiffAt ℝ 1 q u ∧ ContDiffAt ℝ 1 p u
  norm : ∀ u ∈ ball z d, ‖p u‖ = 1
  ortho : ∀ u ∈ ball z d, ∀ w, ⟪fderiv ℝ q u w,p u⟫ = 0
  close : ∀ u ∈ ball z d, ‖p u-p z‖ ≤ 1/4
  expand : ∀ u ∈ ball z d, ∀ v ∈ ball z d, L*‖v-u‖ ≤ ‖q v-q u‖
  cone : LocalCone P.aplus P.b ((fun x => (q x,p x)) '' ball z d)

/-- Coord. -/
def coord (O : E3 ≃ₗᵢ[ℝ] E3) (q : E2 → E3) (z u : E2) :=
  projE (O.symm (q u-q z))

namespace Surface
variable (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

omit ho in
/-- Chart smooth. -/
theorem chart_smooth (hu : u ∈ ball z d) : ContDiffAt ℝ 1 (coord O q z) u :=
  projE.contDiff.contDiffAt.comp u (O.symm.contDiff.contDiffAt.comp u
    ((a.smooth u hu).1.sub contDiffAt_const))

/-- Angle. -/
theorem angle (hu : u ∈ ball z d) : 0 < (O.symm (p u)) 2 := by
  have hh := abs_real_inner_le_norm (p u-p z) (p z)
  rw [inner_sub_left,real_inner_self_eq_norm_sq,a.norm z (mem_ball_self a.radius)] at hh
  rw [← inner_e3,← O.inner_map_map,O.apply_symm_apply,ho,real_inner_comm]
  linarith [(abs_le.mp hh).1,a.close u hu]

/-- Transverse. -/
theorem transverse (hu : u ∈ ball z d) (hv : v ∈ ball z d) :
    ‖q v-q u‖ ≤ 2*‖coord O q z v-coord O q z u‖ := by
  let X := q v-q u
  have hs := (abs_fl_le_fm_iff _ _).mp (a.cone.1 _
    (mem_image_of_mem _ hu) _ (mem_image_of_mem _ hv))
  have h1 : ⟪X,p u⟫ ≤ 0 := hs.1
  have h2 : 0 ≤ ⟪X,p v⟫ := hs.2
  have hx (w) (hw : w ∈ ball z d) : |⟪X,p w⟫-⟪X,p z⟫| ≤ ‖X‖*(1/4) := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (a.close w hw) (norm_nonneg _))
  have he : |(O.symm X) 2| ≤ ‖X‖*(1/4) := by
    rw [← inner_e3,← O.inner_map_map,O.apply_symm_apply,ho,real_inner_comm,abs_le]
    constructor <;> linarith [(abs_le.mp (hx u hu)).1,(abs_le.mp (hx v hv)).2]
  have hb := norm_add_le (inclE (projE (O.symm X))) ((O.symm X) 2 • e3)
  rw [inclE_projE_add,O.symm.norm_map,inclE.norm_map,norm_smul,Real.norm_eq_abs,norm_e3] at hb
  rw [coord,coord,← map_sub,← map_sub,sub_sub_sub_cancel_right]
  change ‖X‖ ≤ 2*‖projE (O.symm X)‖
  linarith [norm_nonneg X]

/-- Expansion. -/
theorem expansion (u) (hu : u ∈ ball z d) (v) (hv : v ∈ ball z d) :
    L/2*‖v-u‖ ≤ ‖coord O q z v-coord O q z u‖ := by
  linarith [a.expand u hu v hv,a.transverse ho hu hv]

/-- Cover. -/
theorem cover :
    closedBall (0:E2) (L*d/4) ⊆ coord O q z '' ball z d := by
  have hh := ball_subset_image a.radius (half_pos a.lower)
    (fun _ hu => a.chart_smooth (O := O) hu) (a.expansion ho)
  rw [show coord O q z z = 0 by simp [coord]] at hh
  exact (closedBall_subset_ball (by nlinarith [a.lower,a.radius])).trans hh

end Surface


/-- BackCoord. -/
def backCoord (O : E3 ≃ₗᵢ[ℝ] E3) (q : E2 → E3) (z : E2) (d : ℝ) :=
  Function.invFunOn (coord O q z) (ball z d)

/-- Graph. -/
def graph (O : E3 ≃ₗᵢ[ℝ] E3) (q : E2 → E3) (z : E2) (d r : ℝ) : StdGraph where
  D := ball 0 r
  center := q z
  rot := O
  G y := ⟪e3,O.symm (q (backCoord O q z d y)-q z)⟫

/-- Back mem. -/
theorem back_mem (hy : y ∈ coord O q z '' ball z d) :
    backCoord O q z d y ∈ ball z d ∧ coord O q z (backCoord O q z d y) = y :=
  Function.invFunOn_pos hy

/-- Graph pos. -/
theorem graph_pos (hy : y ∈ coord O q z '' ball z d) :
    (graph O q z d r).pos y = q (backCoord O q z d y) := by
  have he := (back_mem hy).2
  unfold coord at he
  simp only [StdGraph.pos,graph,inner_e3]
  rw [show inclE y = _ from congrArg inclE he.symm]
  rw [inclE_projE_add,O.apply_symm_apply,add_sub_cancel]

namespace Surface
variable (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Inverse. -/
theorem inverse :
    InjOn (coord O q z) (ball z d) ∧ IsOpen (coord O q z '' ball z d) ∧
    ∀ v ∈ coord O q z '' ball z d, ContDiffAt ℝ 1 (backCoord O q z d) v :=
  inverse_of_expanding isOpen_ball (fun _ hu => a.chart_smooth hu) (half_pos a.lower)
    (a.expansion ho)

/-- Graph one. -/
theorem graph_one (hy : y ∈ coord O q z '' ball z d) :
    ContDiffAt ℝ 1 (graph O q z d r).G y :=
  contDiffAt_const.inner ℝ (O.symm.contDiff.contDiffAt.comp y
    ((((a.smooth _ (back_mem hy).1).1.comp y ((a.inverse ho).2.2 _ hy))).sub contDiffAt_const))

/-- Gradient eq. -/
theorem gradient_eq (hy : y ∈ coord O q z '' ball z d) :
    let v := O.symm (p (backCoord O q z d y))
    projE v = -(⟪e3,v⟫ • gradient (graph O q z d r).G y) := by
  intro v
  let W := graph O q z d r
  let Y := backCoord O q z d
  have hu := (back_mem hy).1
  have hY := ((a.inverse ho).2.2 y hy).differentiableAt one_ne_zero
  have he : W.pos =ᶠ[𝓝 y] q ∘ Y :=
    ((a.inverse ho).2.1.eventually_mem hy).mono fun _ hx => graph_pos hx
  have hq := ((a.smooth _ hu).1.differentiableAt one_ne_zero).hasFDerivAt.comp y hY.hasFDerivAt
  have hh : HasFDerivAt W.G (innerSL ℝ (gradient W.G y)) y :=
    ((a.graph_one (r := r) ho hy).differentiableAt one_ne_zero).hasGradientAt.hasFDerivAt
  have hw : HasFDerivAt W.pos (W.dpos y) y :=
    (O.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
      (inclE.toContinuousLinearMap.hasFDerivAt.add (hh.smul_const e3))).const_add (q z)
  have hh' := hw.unique (hq.congr_of_eventuallyEq he)
  apply ext_inner_right ℝ
  intro w
  have h1 : ⟪W.dpos y w,p (Y y)⟫ = 0 := by
    rw [hh']
    exact a.ortho _ hu _
  rw [StdGraph.dpos_apply] at h1
  change ⟪O (inclE w + _),_⟫ = _ at h1
  rw [← O.symm.inner_map_map,O.symm_apply_apply,inner_add_left,real_inner_smul_left,
    real_inner_comm (O.symm (p (Y y))),← StdGraph.inner_projE] at h1
  rw [inner_neg_left,real_inner_smul_left]
  change ⟪projE v,w⟫+⟪gradient W.G y,w⟫*⟪e3,v⟫ = 0 at h1
  change _ = -(⟪e3,v⟫*⟪gradient W.G y,w⟫)
  linarith
end Surface


namespace Surface
variable (a : Surface P q p z d L) (ho : O e3 = p z)
include a ho

/-- Chart phase. -/
theorem chart_phase (hy : y ∈ coord O q z '' ball z d) :
    (graph O q z d r).phase y = (q (backCoord O q z d y),p (backCoord O q z d y)) := by
  refine Prod.ext (graph_pos hy) ?_
  let W := graph O q z d r
  let u := backCoord O q z d y
  let s := ⟪e3,O.symm (p u)⟫
  have hp : 0 < s := by rw [show s = _ from inner_e3 _]; exact a.angle ho (back_mem hy).1
  have hu : ‖p u‖ = 1 := a.norm _ (back_mem hy).1
  have he : O.symm (p u) = s • (inclE (-gradient W.G y) + (1:ℝ) • e3) := by
    have h1 : projE (O.symm (p u)) = -(s • gradient W.G y) := a.gradient_eq ho hy
    conv_lhs => rw [← inclE_projE_add (O.symm (p u)),h1,← inner_e3]
    rw [map_neg,map_smul,map_neg]
    change _ + s • e3 = _
    module
  have h2 := congrArg (fun x => ‖x‖^2) he
  simp only [O.symm.norm_map,hu,norm_smul,mul_pow,norm_sq_inclE_add,norm_neg,
    Real.norm_eq_abs,sq_abs,one_pow] at h2
  have h3 : s = W.N y := (pow_left_inj₀ hp.le (W.N_pos y).le two_ne_zero).mp
    (mul_right_cancel₀ (by positivity : ‖gradient W.G y‖^2+1 ≠ 0) (h2.symm.trans (W.N_sq y).symm))
  change O (W.N y • _) = p u
  rw [← h3,← he,O.apply_symm_apply]

/-- Chart two. -/
theorem chart_two (hy : y ∈ coord O q z '' ball z d) :
    ContDiffAt ℝ 2 (graph O q z d r).G y := by
  let S := coord O q z '' ball z d
  let Y := backCoord O q z d
  let W := graph O q z d r
  obtain ⟨_,hS,hY⟩ := a.inverse ho
  have hg : ContDiffOn ℝ 1 (gradient W.G) S := by
    let V := fun x => O.symm (p (Y x))
    have hv (x) (hx : x ∈ S) : ContDiffAt ℝ 1 V x :=
      O.symm.contDiff.contDiffAt.comp x ((a.smooth _ (back_mem hx).1).2.comp x (hY x hx))
    have h0 (x) (hx : x ∈ S) : 0 < ⟪e3,V x⟫ := by
      rw [inner_e3]; exact a.angle ho (back_mem hx).1
    have hf : ContDiffOn ℝ 1 (fun x => -(⟪e3,V x⟫⁻¹ • projE (V x))) S :=
      fun x hx => ((((contDiffAt_const.inner ℝ (hv x hx)).inv (h0 _ hx).ne').smul
        (projE.contDiff.contDiffAt.comp x (hv x hx))).neg).contDiffWithinAt
    refine hf.congr fun x hx => ?_
    rw [show projE (V x) = -(⟪e3,V x⟫ • gradient W.G x) from a.gradient_eq ho hx,
      smul_neg,neg_neg,inv_smul_smul₀ (h0 x hx).ne']
  have hc : ContDiffOn ℝ (1+1) W.G S := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr ⟨fun x hx =>
      ((a.graph_one ho hx).differentiableAt one_ne_zero).differentiableWithinAt,by simp,?_⟩
    refine ((innerSL ℝ (E := E2)).contDiff.comp_contDiffOn hg).congr fun x _ => ?_
    exact (toDual_gradient (𝕜 := ℝ) (x := x)).symm
  rw [one_add_one_eq_two] at hc
  exact hc.contDiffAt (hS.mem_nhds hy)

/-- Centered. -/
theorem centered (r : ℝ) :
    (graph O q z d r).G 0 = 0 ∧ gradient (graph O q z d r).G 0 = 0 := by
  have hz := mem_ball_self (x := z) a.radius
  have h0 : coord O q z z = 0 := by simp [coord]
  have hy : (0:E2) ∈ coord O q z '' ball z d := ⟨_,hz,h0⟩
  have he := (a.inverse ho).1 (back_mem hy).1 hz ((back_mem hy).2.trans h0.symm)
  have hg := a.gradient_eq (r := r) ho hy
  dsimp only at hg
  rw [he,← ho,O.symm_apply_apply,projE_e3,real_inner_self_eq_norm_sq,norm_e3,one_pow,
    one_smul] at hg
  exact ⟨by simp [graph,he],neg_eq_zero.mp hg.symm⟩

end Surface


end Flows.Billiards3D.Front.Rotation
