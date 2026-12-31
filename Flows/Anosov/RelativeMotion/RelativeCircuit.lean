module

public import Flows.Anosov.RelativeMotion.RelativeDifference

/-! # Four sides of an oriented circuit -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {a b x u y z v D : ℝ} {w : ℝ → ℝ}

/-- Outer labels.
Use the full closed coordinate range on each side. -/
def labels (U : Box A) := closedBall (0:ℝ) (2*U.r)

/-- Integrability along the sides.
Include endpoints at the boundary of the disk. -/
theorem sides (U : Box A) : (A.coefficients U.b).Regular (labels U) (labels U) := by
  have hc : OrdConnected (labels U) := convex_iff_ordConnected.mp (convex_closedBall _ _)
  refine (U.adapted.continuous_coefficients ?_).regular hc hc
  intro z hz
  apply U.outer
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  refine max_le (max_le hz.1 hz.2) ?_
  change dist (0:ℝ) 0 ≤ _
  rw [dist_self]
  linarith [U.pos]

/-- Four-side identity.
Group the integrals by coordinate and keep the signed orientation. -/
theorem four_sides (hx : x ∈ labels U) (hu : u ∈ labels U)
    (hy : y ∈ labels U) (hz : z ∈ labels U) :
    (A.coefficients U.b).time x u y z =
      (∫ s in x..u, horizontal U s y - horizontal U s z) +
      (∫ t in y..z, vertical U u t - vertical U x t) := by
  have h := sides U
  unfold horizontal vertical Circulation.Form.time
  simp only [neg_sub_neg]
  rw [intervalIntegral.integral_sub (h.horizontal _ hx _ hu _ hz)
      (h.horizontal _ hx _ hu _ hy),
    intervalIntegral.integral_sub (h.vertical _ hx _ hy _ hz)
      (h.vertical _ hu _ hy _ hz)]
  ring

/-- Normalized four-side identity.
Subtract a multiple of the relative length before bounding the stable integral. -/
theorem normalized_sides (hx : x ∈ labels U) (hu : u ∈ labels U)
    (hj : Icc a b ⊆ labels U) (hy : y ∈ Icc a b) (hz : z ∈ Icc a b)
    (hw : Weight (Icc a b) D w) (v : ℝ) :
    (A.coefficients U.b).time x u y z - ell w y z * (vertical U u v - vertical U x v) =
      (∫ s in x..u, horizontal U s y - horizontal U s z) +
      (∫ t in y..z, vertical U u t - vertical U x t - w t * (vertical U u v - vertical U x v)) := by
  have h := sides U
  have hi : IntervalIntegrable (fun t => vertical U u t - vertical U x t) volume y z :=
    (h.vertical _ hu _ (hj hy) _ (hj hz)).neg.sub (h.vertical _ hx _ (hj hy) _ (hj hz)).neg
  have hs := hw.continuous.mono (hw.interval.uIcc_subset hy hz)
  rw [four_sides hx hu (hj hy) (hj hz),intervalIntegral.integral_sub hi
    (hs.intervalIntegrable.mul_const _),intervalIntegral.integral_mul_const,ell,add_sub_assoc]

end Flows.Anosov.Relative
