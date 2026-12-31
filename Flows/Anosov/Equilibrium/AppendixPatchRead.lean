module

public import Flows.Anosov.Equilibrium.AppendixPatchPositive

/-! # Reading strong coordinates in the interior of a larger patch -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

namespace ProductFamilies
variable [MeasurableSpace M] [BorelSpace M] (H : ProductFamilies A φ P)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Same origins under restriction.
Both disks start with zero height at the same pair of labels. -/
theorem same_origins (he : U.b = V.b) :
    (outer_origin U).oU = (outer_origin V).oU ∧ (outer_origin U).D = (outer_origin V).D ∧
      (outer_origin U).u = (outer_origin V).u := by
  have hu : (outer_origin U).u = (outer_origin V).u := by
    change (A.coefficients U.b).unstableOrigin 0 0 0 =
      (A.coefficients V.b).unstableOrigin 0 0 0
    rw [he]
  refine ⟨?_,?_,hu⟩
  · funext x y
    unfold Heights.oU
    rw [hu,he]
  change (A.coefficients U.b).D 0 0 = (A.coefficients V.b).D 0 0
  rw [he]

variable {H} {Λ : Measure M}

/-- Reading a set above the interior.
Translate the time at each label by the height of the strong unstable origin. -/
theorem Agrees.strong_source (h : H.Agrees Λ) {S : Set Coordinates} (hs : MeasurableSet S)
    (hl : MapsTo Prod.fst S (interior (labels U) ×ˢ interior (labels U)))
    (ht : MapsTo (shiftHeight (uncurry (outer_origin U).u)) S U.b.target) :
    Λ ((fun z : Coordinates => A.act z.2 ((outer_origin U).oU z.1.1 z.1.2)) '' S) =
      H.coordinates U S := by
  classical
  let W := labels U ×ˢ labels U
  let g := W.piecewise (uncurry (outer_origin U).u) (fun _ => (0:ℝ))
  have hg : Measurable g := (height_continuous U).measurable_piecewise continuousOn_const
    (measurableSet_closedBall.prod measurableSet_closedBall)
  have he {z : Coordinates} (hz : z ∈ S) : shiftHeight g z =
      shiftHeight (uncurry (outer_origin U).u) z := by
    have hm : z.1 ∈ W := ⟨interior_subset (hl hz).1,interior_subset (hl hz).2⟩
    simp [shiftHeight,g,hm]
  have hi : shiftHeight g '' S ⊆ U.b.target := by
    rintro _ ⟨z,hz,rfl⟩
    rw [he hz]
    exact ht hz
  have hj : MapsTo Prod.fst (shiftHeight g '' S) (interior (labels U) ×ˢ interior (labels U)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hl (x := z) hz
  have hk : (fun z : Coordinates => A.act z.2 ((outer_origin U).oU z.1.1 z.1.2)) '' S =
      U.b.symm '' (shiftHeight g '' S) := by
    rw [← image_comp]
    apply image_congr
    intro z hz
    rw [comp_apply,he hz]
    unfold Heights.oU
    rw [A.add]
    exact (U.adapted.2.2.2.1 _ _ (ht hz)).symm
  rw [hk,h.source (shifted_meas hg hs) hi hj]
  exact shifted_mass (H.transverse U) hg hs

end ProductFamilies
end Flows.Anosov.Equilibrium
