import Flows.Billiards3D.TangentDirections.RadialMass
import Flows.Billiards3D.Tangencies.ContactSlab
import Flows.Billiards3D.TangentDirections.PencilFrame
import Flows.Billiards3D.TangentDirections.RestrictedFlight
/-! # The limiting tangent mark belongs to the tested closed flight -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u : Orbit T} {o : Label T} {e t α k c D s : ℝ}
local notation "X" => E3 × E3

open Table
variable {i : Fin T.k} {b : Label T} {v : X}

def exitLine (i : Fin T.k) (b : Label T) (v : X) (s : ℝ) :=
  exitAt (T.ctr i 0) (T.radius i) (Radial.line b s v)

theorem exit_cont (i : Fin T.k) (b : Label T) (v : X) :
    Continuous (exitLine i b v) := by
  unfold exitLine exitAt tanH tanPerp tanS Radial.line Radial.stretch Radial.factor
  fun_prop

theorem tested_orbit (hT : T.FiniteHorizon) (hp : ‖v.1‖ = 1) {U : Set (X)}
    (ht : Radial.line b s v ∈ testedLines T i b s U) :
    ∃ w : Orbit T, w.col 0 = exitLine i b v s ∧ w.atSection 0 ∈ U ∧
      |tanH (T.ctr b.1 b.2) (T.radius b.1) (w.col 0)| < s ∧ w.col 0 ∈ closeFlight b s := by
  obtain ⟨w,hw,_⟩ := ht.2.1.1.1
  have he : w.col 0 = exitLine i b v s := by
    rw [w.shifted hT] at hw
    change _ = flow0 (offset T) (exitLine i b v s) at hw
    have h := congrArg (flow0 (-offset T)) hw
    rwa [flow0_flow0,flow0_flow0,add_neg_cancel,flow0_zero',flow0_zero'] at h
  refine ⟨w,he,hw.symm ▸ (show flow0 (offset T) (exitLine i b v s) ∈ U from ht.2.1.1.2),?_,?_⟩
  · have hh : tanH (T.ctr b.1 b.2) (T.radius b.1) (exitLine i b v s) =
        tanH (T.ctr b.1 b.2) (T.radius b.1) (Radial.line b s v) :=
      tanH_line (show ‖(Radial.line b s v).2‖ = 1 from hp) _
    rw [he,hh]
    exact ht.2.2
  · rw [he]; exact ht.2.1.2

theorem line_origin (hp : ‖v.1‖ = 1) (i : Fin T.k) (b : Label T) :
    ∃ u : ℝ, exitLine i b v 0 =
      flow0 u (Pencil.tangent (T.ctr b.1 b.2) (T.radius b.1) v) := by
  let o := T.ctr b.1 b.2
  let r := T.radius b.1
  let q := perpOp v.1 v.2
  let y := Radial.line b 0 v
  have he : Radial.factor v.1 r 0 v.2 = r * ‖q‖⁻¹ := by
    unfold Radial.factor
    rw [sub_zero,mul_zero,add_zero,Real.sqrt_mul (by positivity),
      Real.sqrt_sq (T.radius_pos _).le,Real.sqrt_inv,Real.sqrt_sq (norm_nonneg _),mul_comm]
  have ht : Pencil.tangent o r v = (o + r • (‖q‖⁻¹ • q),v.1) := by
    simp only [Pencil.tangent,Pencil.frame,direct,hp,inv_one,one_smul,q]
  let a := -tanS (T.ctr i 0) y + √(-tanH (T.ctr i 0) (T.radius i) y)
  refine ⟨⟪v.1,v.2⟫-⟪v.1,o⟫+a,?_⟩
  rw [ht]
  apply Prod.ext
  · change Radial.factor v.1 r 0 v.2 • q + ⟪v.1,v.2⟫ • v.1 + perpOp v.1 o + a • v.1 = _
    rw [he,perpOp_apply]
    change _ = o + r • (‖q‖⁻¹ • q) + _ • v.1
    module
  · rfl

end Flows.Billiards3D.Section.Polygon
end
