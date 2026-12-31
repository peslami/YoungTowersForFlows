import Flows.Billiards3D.Transport.AngularResolvent

/-! # Smooth extension through grazing -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Angular

variable {P : Params}

namespace Reflection

/-- Info. -/
abbrev Info := E3 × E3 × ℝ × ℝ
/-- State. -/
abbrev State := Info × End3

/-- Domain. -/
def domain (P : Params) : Set State :=
  ((Metric.sphere 0 1 ×ˢ Metric.sphere 0 1 ×ˢ
    Icc (P.τmin/4) P.τmax ×ˢ Icc (P.τmin/4) P.τmax) ×ˢ Metric.closedBall 0 P.Z) ∩
    {y | 0 ≤ -⟪y.1.2.1,y.1.1⟫} ∩ {y | ∀ v, 0 ≤ ⟪v,y.2 v⟫}

/-- Compact. -/
theorem compact (P : Params) : IsCompact (domain P) := by
  have h : IsClosed {y : State | ∀ v, 0 ≤ ⟪v,y.2 v⟫} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)
  exact (((isCompact_sphere _ _ |>.prod ((isCompact_sphere _ _).prod
    (isCompact_Icc.prod isCompact_Icc))).prod (isCompact_closedBall _ _)).inter_right
    (isClosed_le continuous_const (by fun_prop))).inter_right h

/-- Reflect. -/
def reflect (n : E3) : End3 :=
  1 - (2:ℝ) • (innerSL ℝ n).smulRight n

/-- Project. -/
def project (p : E3) : End3 := 1 - (innerSL ℝ p).smulRight p

/-- CosIn. -/
def cosIn (y : State) := -⟪y.1.2.1,y.1.1⟫
/-- Vel. -/
def vel (y : State) := reflect y.1.1 y.1.2.1
/-- Eta. -/
def eta (y : State) := y.1.1 - cosIn y • vel y
/-- Pre. -/
def pre (y : State) := freeK y.1.2.2.1 y.2
/-- Regular. -/
def regular (κ : ℝ) (y : State) :=
  reflect y.1.1 * pre y * reflect y.1.1 + (2*κ*cosIn y) • project (vel y)
/-- M. -/
def M (κ : ℝ) (y : State) := Ring.inverse (1 + y.1.2.2.2 • regular κ y)
/-- Denominator. -/
def denominator (κ : ℝ) (y : State) :=
  cosIn y + 2*y.1.2.2.2*κ*⟪eta y,M κ y (eta y)⟫
/-- V. -/
def V (κ : ℝ) (y : State) := M κ y -
  (2*y.1.2.2.2*κ / denominator κ y) •
    ((innerSL ℝ (eta y)).comp (M κ y)).smulRight (M κ y (eta y))
/-- Result. -/
def result (κ : ℝ) (y : State) := y.1.2.2.2⁻¹ • (1 - V κ y)

/-- Reflect eq. -/
theorem reflect_eq (n : E3) : reflect n = liftMat (reflOp n) := by
  apply ContinuousLinearMap.ext
  intro v
  change v - (2:ℝ) • ⟪n,v⟫ • n = v - (2 * ⟪v,n⟫) • n
  rw [smul_smul,real_inner_comm]

/-- Project eq. -/
theorem project_eq (p : E3) : project p = liftMat (perpOp p) := rfl

/-- Regular eq. -/
theorem regular_eq (κ : ℝ) (y : State) :
    regular κ y = liftMat (thetaZero κ y.1.1 y.1.2.1 (pre y : Mat)) := by
  rw [regular,reflect_eq,vel,reflect_eq,project_eq,thetaZero,map_add]
  rfl

/-- Den eq. -/
theorem den_eq (κ : ℝ) (y : State) :
    denominator κ y = denom (cosIn y) κ y.1.2.2.2
      (thetaZero κ y.1.1 y.1.2.1 (pre y : Mat)) (etaOut y.1.1 y.1.2.1) := by
  unfold denominator M eta vel
  rw [regular_eq,← lift_res,reflect_eq]
  rfl

variable {y : State} {κ : ℝ}

/-- Units. -/
theorem units (hk : 0 < κ) (hy : y ∈ domain P) :
    IsUnit (1 + y.1.2.2.1 • y.2) ∧ IsUnit (1 + y.1.2.2.2 • regular κ y) ∧
    0 < denominator κ y := by
  have hn : ‖y.1.1‖ = 1 := by simpa using hy.1.1.1.1
  have hp : ‖y.1.2.1‖ = 1 := by simpa using hy.1.1.1.2.1
  have ht := P.τmin_pos
  have hτ : 0 ≤ y.1.2.2.1 := le_trans (by positivity) hy.1.1.1.2.2.1.1
  have hs : 0 < y.1.2.2.2 := lt_of_lt_of_le (by positivity) hy.1.1.1.2.2.2.1
  have hK : ∀ v, 0 ≤ ⟪v,(y.2 : Mat) v⟫ := hy.2
  have hx : ∀ v, 0 ≤ ⟪v,(pre y : Mat) v⟫ := by
    have e : pre y = liftMat (Uop y.1.2.2.1 (y.2 : Mat)) := (lift_free _ _).symm
    rw [e]
    exact Uop_nonneg hτ (isUnit_one_add_smul hτ hK) hK
  have hz := regular_positive hn hp hy.1.2 hk.le hx
  rw [regular_eq,den_eq]
  refine ⟨(lift_res_bound hτ hK).1,(lift_res_bound hs.le hz).1,?_⟩
  have hcos : cosIn y ∈ Icc (0:ℝ) 1 := ⟨hy.1.2,by
    unfold cosIn; nlinarith [norm_etaOut_sq hn hp,sq_nonneg ‖etaOut y.1.1 y.1.2.1‖]⟩
  have h := denom_lower hs.le hk.le hcos (norm_etaOut_sq hn hp) hz (b := ‖pre y‖+4*κ)
    (by positivity) (norm_thetaZero_le hn hp hk.le (pre y).le_opNorm)
  exact lt_of_lt_of_le (by positivity) h

/-- Res smooth. -/
theorem res_smooth {A : End3} (h : IsUnit A) :
    ContDiffAt ℝ ∞ Ring.inverse A := by
  obtain ⟨u,rfl⟩ := h
  exact contDiffAt_ringInverse ℝ u

/-- Pre smooth. -/
theorem pre_smooth (hy : y ∈ domain P) : ContDiffAt ℝ ∞ pre y := by
  have h := (units (by norm_num : (0:ℝ) < 1) hy).1
  exact ((res_smooth h).comp y (f := fun z : State => 1 + z.1.2.2.1 • z.2)
    (by fun_prop)).mul (by fun_prop : ContDiffAt ℝ ∞ Prod.snd y)

/-- Ref smooth. -/
theorem ref_smooth (n : E3) : ContDiffAt ℝ ∞ reflect n := by
  unfold reflect
  exact contDiffAt_const.sub (((innerSL ℝ).contDiff.contDiffAt.smulRight
    contDiffAt_id).const_smul _)

/-- Proj smooth. -/
theorem proj_smooth (p : E3) : ContDiffAt ℝ ∞ project p := by
  unfold project
  exact contDiffAt_const.sub ((innerSL ℝ).contDiff.contDiffAt.smulRight contDiffAt_id)

/-- Smooth. -/
theorem smooth (hk : 0 < κ) (hy : y ∈ domain P) :
    ContDiffAt ℝ ∞ (regular κ) y ∧ ContDiffAt ℝ ∞ (denominator κ) y ∧
    ContDiffAt ℝ ∞ (result κ) y := by
  have hr : ContDiffAt ℝ ∞ (fun z : State => reflect z.1.1) y :=
    (ref_smooth _).comp y (f := fun z : State => z.1.1) (by fun_prop)
  have hv : ContDiffAt ℝ ∞ vel y := hr.clm_apply (by fun_prop)
  have hc : ContDiffAt ℝ ∞ cosIn y := by
    exact ((show ContDiffAt ℝ ∞ (fun z : State => z.1.2.1) y by fun_prop).inner ℝ
      (show ContDiffAt ℝ ∞ (fun z : State => z.1.1) y by fun_prop)).neg
  have he : ContDiffAt ℝ ∞ eta y := by unfold eta; fun_prop
  have hp : ContDiffAt ℝ ∞ (fun z => project (vel z)) y := (proj_smooth _).comp y hv
  have h : ContDiffAt ℝ ∞ (regular κ) y :=
    ((hr.mul (pre_smooth hy)).mul hr).add ((contDiffAt_const.mul hc).smul hp)
  obtain ⟨_,hu,hd⟩ := units hk hy
  have hs : ContDiffAt ℝ ∞ (fun z : State => z.1.2.2.2) y := by fun_prop
  have hm : ContDiffAt ℝ ∞ (M κ) y :=
    (res_smooth hu).comp y (f := fun z : State => 1 + z.1.2.2.2 • regular κ z)
      (contDiffAt_const.add (hs.smul h))
  have hz : ContDiffAt ℝ ∞ (denominator κ) y := by
    unfold denominator
    exact hc.add (((contDiffAt_const.mul hs).mul contDiffAt_const).mul
      (he.inner ℝ (hm.clm_apply he)))
  refine ⟨h,hz,?_⟩
  have ha : ContDiffAt ℝ ∞ (V κ) y :=
    hm.sub ((((contDiffAt_const.mul hs).mul contDiffAt_const).div hz hd.ne').smul
      (((((innerSL ℝ).contDiff.contDiffAt).comp y he).clm_comp hm).smulRight (hm.clm_apply he)))
  have ht := P.τmin_pos
  have hs0 : 0 < y.1.2.2.2 := lt_of_lt_of_le (by positivity) hy.1.1.1.2.2.2.1
  exact (hs.inv hs0.ne').smul (contDiffAt_const.sub ha)


variable {n p : E3} {τ s κ : ℝ} {K : End3}

/-- Mat unit. -/
theorem mat_unit {Y : Mat} (h : IsUnit (1 + s • liftMat Y)) :
    IsUnit (1 + s • Y) := by
  have e : liftMat (1 + s • Y) = 1 + s • liftMat Y := by rw [map_add,map_one]; rfl
  rw [← e] at h
  simpa using h.map liftMat.symm

/-- Agrees. -/
theorem agrees (hc : ⟪p,n⟫ < 0) (hs : 0 < s)
    (hu : IsUnit (1 + s • regular κ ((n,p,τ,s),K)))
    (hv : IsUnit (1 + s • (liftMat (reflOp n) * freeK τ K * liftMat (reflOp n) + fixed κ n p)))
    (hd : 0 < denominator κ ((n,p,τ,s),K)) :
    result κ ((n,p,τ,s),K) = update (liftMat (reflOp n)) (fixed κ n p) τ s K := by
  let y : State := ((n,p,τ,s),K)
  let X := outgoing κ n p τ (K : Mat)
  let Y := thetaZero κ n p (Uop τ (K : Mat))
  have h1 : regular κ y = liftMat Y := by
    have e : pre y = liftMat (Uop τ (K : Mat)) := (lift_free _ _).symm
    rw [regular_eq,e]; rfl
  have h2 : IsUnit (1 + s • Y) := mat_unit (h1 ▸ hu)
  have h3 : IsUnit (1 + s • X) := by
    apply mat_unit
    rw [show X = outgoing κ n p τ (K : Mat) from rfl,lift_outgoing]
    exact hv
  have eM : M κ y = liftMat (res s Y) := by rw [M,h1,lift_res]
  have eη : eta y = etaOut n p := by unfold eta vel; rw [reflect_eq]; rfl
  have ed : denominator κ y = denom (-⟪p,n⟫) κ s Y (etaOut n p) := by
    unfold denominator
    rw [eM,eη]; rfl
  have eV : V κ y = liftMat (res s X) := by
    apply ContinuousLinearMap.ext
    intro u
    have r := rank_one (neg_ne_zero.mpr hc.ne) h2 h3 (κ := κ) (z := etaOut n p)
      rfl (hd.trans_eq ed).ne' u
    unfold V
    rw [eM,eη,ed,_root_.sub_apply,_root_.smul_apply,
      ContinuousLinearMap.smulRight_apply,smul_smul,div_mul_eq_mul_div]
    exact r.symm
  change s⁻¹ • (1 - V κ y) = update _ _ _ _ (liftMat (K : Mat))
  rw [eV,update_eq]
  apply ContinuousLinearMap.ext
  intro u
  change s⁻¹ • (u - res s X u) = Uop s X u
  rw [res,← sub_smul_Uop h3,sub_sub_cancel,inv_smul_smul₀ hs.ne']

/-- Agrees near. -/
theorem agrees_near (hk : 0 < κ) (hc : ⟪p,n⟫ < 0)
    (hy : ((n,p,τ,s),K) ∈ domain P) :
    (fun B => result κ ((n,p,τ,s),B)) =ᶠ[𝓝 K]
      update (liftMat (reflOp n)) (fixed κ n p) τ s := by
  let y : State := ((n,p,τ,s),K)
  have hn : ‖n‖ = 1 := by simpa using hy.1.1.1.1
  have hp : ‖p‖ = 1 := by simpa using hy.1.1.1.2.1
  have ht := P.τmin_pos
  have hτ : 0 ≤ τ := le_trans (by positivity) hy.1.1.1.2.2.1.1
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hy.1.1.1.2.2.2.1
  have hK : ∀ v, 0 ≤ ⟪v,(K : Mat) v⟫ := hy.2
  have ho : ∀ v, 0 ≤ ⟪v,outgoing κ n p τ (K : Mat) v⟫ := by
    rw [outgoing,thetaOp_eq_Kop hn hp hc.ne]
    exact Kop_nonneg hn hc hk.le (Uop_nonneg hτ (isUnit_one_add_smul hτ hK) hK)
  have hv := (lift_res_bound hs.le ho).1
  rw [lift_outgoing] at hv
  obtain ⟨_,hu,hd⟩ := units hk hy
  obtain ⟨hr,hden,_⟩ := smooth hk hy
  have hsub : ContinuousAt (fun B : End3 => ((n,p,τ,s),B)) K :=
    continuousAt_const.prodMk continuousAt_id
  have hr' : ContinuousAt (fun B => regular κ ((n,p,τ,s),B)) K := by
    have e := hr.continuousAt.comp hsub
    exact e
  have cq (A : End3) : ContinuousAt (fun _ : End3 => A) K := continuousAt_const
  have cs : ContinuousAt (fun _ : End3 => s) K := continuousAt_const
  have h1 := (cq 1).add (cs.smul hr')
  have hfree : ContinuousAt (freeK τ) K := by
    have hf := (pre_smooth hy).continuousAt.comp hsub
    exact hf
  have h2 := (cq 1).add (cs.smul ((((cq (liftMat (reflOp n))).mul hfree).mul
    (cq (liftMat (reflOp n)))).add (cq (fixed κ n p))))
  have hv' : IsUnit (1 + s • (liftMat (reflOp n) * freeK τ K *
      liftMat (reflOp n) + fixed κ n p)) := hv
  have hu' : IsUnit (1 + s • regular κ ((n,p,τ,s),K)) := hu
  filter_upwards [h1.tendsto.eventually (Units.isOpen.eventually_mem hu'),
    h2.tendsto.eventually (Units.isOpen.eventually_mem hv'),
    (hden.continuousAt.comp hsub).tendsto.eventually (lt_mem_nhds hd)] with B hb hb' hb''
  exact agrees hc hs hb hb' hb''

/-- Partial bound. -/
theorem partial_bound (hk : 0 < κ) (hc : ⟪p,n⟫ < 0)
    (hy : ((n,p,τ,s),K) ∈ domain P) (H : End3) :
    ‖fderiv ℝ (result κ) ((n,p,τ,s),K) (0,H)‖ ≤ ‖H‖ := by
  have hn : ‖n‖ = 1 := by simpa using hy.1.1.1.1
  have hp : ‖p‖ = 1 := by simpa using hy.1.1.1.2.1
  have ht := P.τmin_pos
  have hτ : 0 ≤ τ := le_trans (by positivity) hy.1.1.1.2.2.1.1
  have hs : 0 ≤ s := le_trans (by positivity) hy.1.1.1.2.2.2.1
  obtain ⟨d,hd,bd,_⟩ := reflection_diff (Y := (K : Mat)) hn hp hc hk.le hτ hs hy.2
  have df := ((smooth hk hy).2.2.differentiableAt (by simp)).hasFDerivAt
  have e := (df.comp K ((hasFDerivAt_const (𝕜 := ℝ) (n,p,τ,s) K).prodMk
    (hasFDerivAt_id K))).unique (hd.congr_of_eventuallyEq (agrees_near hk hc hy))
  have h : fderiv ℝ (result κ) ((n,p,τ,s),K) (0,H) = d H :=
    DFunLike.congr_fun e H
  rw [h]
  exact (d.le_opNorm H).trans (mul_le_of_le_one_left (norm_nonneg _) bd)

end Reflection

end Flows.Billiards3D.Front.Angular
