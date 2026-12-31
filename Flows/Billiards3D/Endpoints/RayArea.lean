import Flows.Billiards3D.Endpoints.EndCoordinates

/-! # Positive area change for every regular finite segment -/

open Set Billiard3D Real MeasureTheory Filter
open scoped RealInnerProductSpace ENNReal Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {z : Word T} {n : ℕ} {q v w : E3} {x : E3 × E3}

/-- Area change at a fixed first position.
Differentiate the homogeneous extension in the velocity variable.
The squared terminal radius changes unit area to physical area. -/
def rayLinear (A : E3 × E3 →L[ℝ] E3 × E3) : Op :=
  (ContinuousLinearMap.snd ℝ E3 E3).comp (A.comp (ContinuousLinearMap.inr ℝ E3 E3))

/-- Ray area. -/
def rayArea (z : Word T) (n : ℕ) (x : E3 × E3) : ℝ :=
  |LinearMap.det (rayLinear (fderiv ℝ (rayChart z n) x)).toLinearMap| * T.radius (z n).1 ^ 2

/-- Positive continuous area change on each finite passage. -/
theorem rayArea_regular (hT : T.FiniteHorizon) (hn : 0 < n)
    (hx : x ∈ passage z (-(n:ℤ)) (n+n)) :
    0 < rayArea z n x ∧ ContinuousAt (rayArea z n) x := by
  have hs := rayChart_smooth hT hx
  have hd := (hs.differentiableAt one_ne_zero).hasFDerivAt
  let L := (rayLinear (fderiv ℝ (rayChart z n) x)).toLinearMap
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro w hw
    apply ray_zero (z := z) hT hn (show (x.1,x.2) ∈ passage z (-(n:ℤ)) (n+n) from hx)
    let r := fun t : ℝ => (x.1,x.2+t • w)
    have ht : HasDerivAt r (0,w) 0 := by
      simpa only [one_smul] using (hasDerivAt_const (0:ℝ) x.1).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x.2)
    have hh := hd.snd.comp_hasDerivAt_of_eq 0 ht (by simp [r])
    change HasDerivAt _ (L w) 0 at hh
    rw [hw] at hh
    exact hh
  let e := LinearEquiv.ofBijective L ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  have he : LinearMap.det L ≠ 0 := e.isUnit_det'.ne_zero
  refine ⟨mul_pos (abs_pos.mpr he) (pow_pos (T.radius_pos _) _),?_⟩
  have hc : Continuous rayLinear :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp
    (hc.continuousAt.comp (hs.continuousAt_fderiv one_ne_zero))).abs.mul continuousAt_const

end Flows.Billiards3D.Section.Polygon
