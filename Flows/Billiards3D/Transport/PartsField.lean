import Flows.Billiards3D.Transport.PartsCone

/-! # Uniform regularity of curvature before the first collision -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
namespace Transverse
variable {F : Plane} {g : E2 → E2} {a u s : E2}


open Angular.Reflection

/-- Plane data including the orthogonal projection. -/
abbrev FieldData := Data × (E3 →L[ℝ] E2)

/-- Curvature as a function of bounded derivatives. -/
def operator (x : FieldData) :=
  (dp x.1).comp (x.2 - (innerSL ℝ x.1.2.2.2.2.2).smulRight ((altitude x.1.1)⁻¹ • x.1.1))

/-- Regularity on the compact data set. -/
theorem operator_bounds (U L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (box U L ×ˢ closedBall (0:E3 →L[ℝ] E2) 1),
      ‖operator x‖ ≤ C ∧ ∀ y ∈ (box U L ×ˢ closedBall (0:E3 →L[ℝ] E2) 1),
        ‖operator x-operator y‖ ≤ C*‖x-y‖ := by
  let S := box U L ×ˢ closedBall (0:E3 →L[ℝ] E2) 1
  have hs : IsCompact S := IsCompact.prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))) (isCompact_closedBall _ _)
  have hd : ∀ x ∈ S, ContDiffAt ℝ 1 operator x := by
    intro x hx
    have h : ContDiffAt ℝ 1 (fun y : Data => fderiv ℝ altitude y.1) x.1 :=
      ((smooth_altitude hx.1.1).fderiv_right (by simp)).comp x.1 contDiffAt_fst
    have hp : ContDiffAt ℝ 1 dp x.1 :=
      (contDiffAt_snd.snd.snd.snd.fst.add
        (h.smulRight contDiffAt_snd.snd.snd.snd.snd)).clm_comp contDiffAt_snd.snd.fst
    have ha : ContDiffAt ℝ 1 (fun y : FieldData => (altitude y.1.1)⁻¹) x :=
      by
        have hv : ContDiffAt ℝ 1 (fun y : FieldData => altitude y.1.1) x :=
          (smooth_altitude hx.1.1).of_le (by simp) |>.comp x (f := fun y : FieldData => y.1.1)
            contDiffAt_fst.fst
        exact hv.inv (alt_pos hx.1.1).ne'
    have hn : ContDiffAt ℝ 1 (fun y : FieldData => innerSL ℝ y.1.2.2.2.2.2) x :=
      (innerSL ℝ).contDiff.contDiffAt.comp x contDiffAt_fst.snd.snd.snd.snd.snd
    exact (hp.comp x contDiffAt_fst).clm_comp (contDiffAt_snd.sub
      (hn.smulRight (ha.smul contDiffAt_fst.fst)))
  obtain ⟨A,hA,h⟩ := compact_bound hs hd
  obtain ⟨B,_,hb⟩ := bounded_variation hs hd
  exact ⟨max A B,hA.trans (le_max_left _ _),fun x hx => ⟨(h x hx).1.trans (le_max_left _ _),
    fun y hy => (hb x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩

end Transverse
end Flows.Billiards3D.Front.Rotation
