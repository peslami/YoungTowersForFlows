import Flows.Billiards3D.Transport.EndLocalResult

/-! # Smooth continuation to the next shifted section -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.EndLocal
open Motion
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x y : X} {σ L t s r : ℝ}
  {hT : T.FiniteHorizon} {g : Phase T → ℝ} {initial : Bool}

open Smoothing
local notation "J" => (E3 × E3) × ℝ
variable {a b c : J} {τ R : ℝ} {o : E3}

/-- Return along a fixed obstacle branch.
Advance to one offset after the first impact and retain its absolute time. -/
def branch (o : E3) (r s : ℝ) (a : J) : J :=
  (flowOne o r (colTime o r a.1+s) a.1,a.2+colTime o r a.1+s)

/-- Splitting at a fixed duration.
The subsequent free displacement contains the time variation. -/
theorem branch_eq (o : E3) (r s t : ℝ) :
    branch o r s = fun a : J =>
      (flowOne o r t a.1,a.2+t) +
        (colTime o r a.1+s-t) • (((flowOne o r t a.1).2,0),1) := by
  funext a
  simp [branch,flowOne,Prod.smul_mk,Prod.mk_add_mk]
  constructor
  · module
  ring

/-- Smooth extension at a transverse impact. -/
theorem branch_smooth (j : Hit o r a.1) (hr : 0 < r) (hi : ⟪a.1.2,j.normal⟫ < 0)
    (s : ℝ) : ContDiffAt ℝ 1 (branch o r s) a := by
  obtain ⟨hD,hp⟩ := j.colDisc_pos hr hi
  have hf := (contDiffAt_flowOne hD hp 0).comp a (contDiffAt_fst (F := ℝ))
  have ht := (contDiffAt_colTime hD hp).comp a (contDiffAt_fst (F := ℝ))
  rw [branch_eq o r s 0]
  exact (hf.prodMk (contDiffAt_snd.add contDiffAt_const)).add
    (((ht.add contDiffAt_const).sub contDiffAt_const).smul
      ((hf.snd.prodMk contDiffAt_const).prodMk contDiffAt_const))

/-- Derivative in space and time.
Only a multiple of the outgoing free tangent distinguishes the two
derivatives at fixed duration and at the moving section. -/
theorem branch_deriv (j : Hit o r a.1) (hr : 0 < r) (hi : ⟪a.1.2,j.normal⟫ < 0)
    (s : ℝ) (v : J) :
    fderiv ℝ (branch o r s) a v =
      (fderiv ℝ (flowOne o r (j.τ+s)) a.1 v.1,v.2) +
        fderiv ℝ (colTime o r) a.1 v.1 • (((branch o r s a).1.2,0),1) := by
  let t := j.τ+s
  have hp := (j.colDisc_pos hr hi).2
  have hf := (j.fderiv_flowOne hr hi t).1.hasFDerivAt.comp a hasFDerivAt_fst
  have ht := (j.fderiv_colTime hr hi).1.hasFDerivAt.comp a hasFDerivAt_fst
  have hu : DifferentiableAt ℝ (fun b : J => (((flowOne o r t b.1).2,(0:E3)),(1:ℝ))) a :=
    (hf.differentiableAt.snd.prodMk (differentiableAt_const _)).prodMk (differentiableAt_const _)
  have hd := (hf.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := a)).add_const t)).add
    (((ht.add_const s).sub_const t).smul hu.hasFDerivAt)
  conv_lhs => rw [branch_eq o r s t]
  erw [hd.fderiv]
  have hz : colTime o r a.1+s-t = 0 := by rw [← j.τ_eq_colTime hr hp]; exact sub_self _
  simp only [Function.comp_apply,hz,zero_smul,zero_add,add_apply,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply]
  rfl

end Flows.Billiards3D.Front.EndLocal
