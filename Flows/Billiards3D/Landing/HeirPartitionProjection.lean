import Flows.Billiards3D.Landing.HeirPartitionJet

/-! # Exact projection derivative -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

/-- Tangent data on an heir. -/
def data (F : Plane) (ℓ : StdPair) (x w : E2) : Data :=
  (ℓ.rot (inclE w),F.N,ℓ.vel x,arrival F ℓ x,ℓ.B x)

/-- Oblique projection.
The normal equation uniquely determines the scalar correction. -/
theorem oblique {y v n : E3} {s : ℝ} (hn : ⟪v,n⟫ ≠ 0)
    (he : ⟪y+s • v,n⟫ = 0) : y+s • v = y-(⟪y,n⟫/⟪v,n⟫) • v := by
  rw [inner_add_left,real_inner_smul_left] at he
  have hh : s = -(⟪y,n⟫/⟪v,n⟫) := by rw [← neg_div,eq_div_iff hn]; linarith
  rw [hh,neg_smul,sub_eq_add_neg]

variable (a : Centered P ℓ F h)
include a

/-- Variation of the original position. -/
theorem tangent (hu : u ∈ ℓ.D) (w : E2) :
    ℓ.dpos u w = ℓ.rot (inclE w) - (⟪ℓ.vel u,ℓ.rot (inclE w)⟫ / ⟪ℓ.vel u,F.N⟫) • F.N := by
  have hh : ℓ.rot e3 = F.N := (a.graph.smallLeaf P.a_pos.le).vel_zero.symm.trans a.normal.symm
  have hn : ⟪F.N,ℓ.vel u⟫ ≠ 0 := by rw [real_inner_comm]; linarith [(a.angle hu).1]
  have hv := ℓ.inner_dpos_vel u w
  rw [StdGraph.dpos_apply,map_add,map_smul,hh] at hv ⊢
  rw [oblique hn hv,real_inner_comm _ (ℓ.vel u),real_inner_comm F.N]

/-- Derivative of the projected coordinates. -/
theorem projected (hu : u ∈ ℓ.D) (w : E2) :
    F.E (fderiv ℝ (project F ℓ) u w) = imageVector (data F ℓ u w) := by
  have hd := a.graph.contDiffAt_of_mem hu
  have hg := StdGraph.hasFDerivAt_pos hd
  have hp := StdGraph.hasFDerivAt_vel hd
  have ht := ((a.smooth hu).1.differentiableAt one_ne_zero).hasFDerivAt
  have hq : HasFDerivAt F.Q F.E.toContinuousLinearMap (project F ℓ u) :=
    F.E.toContinuousLinearMap.hasFDerivAt.const_add F.q
  have he : F.Q ∘ project F ℓ =ᶠ[𝓝 u] point F ℓ :=
    (a.graph.isOpen.eventually_mem hu).mono fun _ hx => a.point_eq hx
  have e := (hq.comp u ((a.smooth hu).2.differentiableAt one_ne_zero).hasFDerivAt).unique
    ((hg.add (ht.smul hp)).congr_of_eventuallyEq he)
  have e' : F.E (fderiv ℝ (project F ℓ) u w) =
      ℓ.dpos u w + (arrival F ℓ u • ℓ.dvel u w + fderiv ℝ (arrival F ℓ) u w • ℓ.vel u) :=
    DFunLike.congr_fun e w
  rw [← add_assoc,← StdGraph.B_dpos] at e'
  have hn : ⟪ℓ.vel u,F.N⟫ ≠ 0 := by linarith [(a.angle hu).1]
  have ho := F.perp (fderiv ℝ (project F ℓ) u w)
  rw [e'] at ho
  rw [e',oblique hn ho,tangent a hu]
  rfl

end Flows.Billiards3D.Front.Rotation.Partition
