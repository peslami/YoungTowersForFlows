module

public import Flows.Anosov.Equilibrium.AppendixWeakIntegral

/-! # Changing the time origin on a weak stable plaque -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Coordinate expression for the strong density.
Use the time-independent transverse measure on a Borel set of strong coordinates. -/
theorem strong_measure {c : ℝ} (hc : 0 < c) {S : Set Coordinates} (hs : MeasurableSet S)
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) :
    (∫⁻ z in S, ENNReal.ofReal (strongDensity U φ P c z)
      ∂((H.first U).prod (H.second U)).prod volume) =
      ENNReal.ofReal c * H.coordinates U S := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  rw [coordinates,transverse,prod_withDensity_left (H.weight_meas U),withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with z hz
  rw [strong_eq_weight (U := U) hφ hα (hl hz),ENNReal.ofReal_mul hc.le,
    boxWeight,indicator_of_mem (hl hz)]

/-- Coordinates from the chosen transversal.
The variable height is measured from the strong stable origin at first label j. -/
def fromPlaque (U : Passage.Box A) (j : ℝ) (z : Coordinates) : Coordinates :=
  (z.1,plaqueTime U j z.2 z.1.2)

/-- Translation in the time coordinate.
At each pair of labels the height change is translation by a fixed circuit time. -/
theorem time_translation (hj : j ∈ labels U) {S : Set Coordinates} (hs : MeasurableSet S)
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) :
    MeasurableSet (fromPlaque U j '' S) ∧
      H.coordinates U (fromPlaque U j '' S) = H.coordinates U S := by
  classical
  let I := labels U ×ˢ labels U
  let f : ℝ × ℝ → ℝ := fun z => (outer_origin U).D j z.2
  have hf : ContinuousOn f I := by
    have hd := Records.continuous_D (outer_origin U)
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hg : MapsTo (fun z : ℝ × ℝ => (j,z.2)) I I := fun _ h => ⟨hj,h.2⟩
    exact hd.comp (continuousOn_const.prodMk continuous_snd.continuousOn) hg
  let g := I.piecewise f (fun _ => (0:ℝ))
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const
    (measurableSet_closedBall.prod measurableSet_closedBall)
  have he : fromPlaque U j '' S = shiftHeight g '' S := by
    apply image_congr
    intro z hz
    have hi : z.1 ∈ I := hl hz
    simp [fromPlaque,shiftHeight,g,hi,plaqueTime,f]
  rw [he]
  exact ⟨shifted_meas hg hs,shifted_mass (H.transverse U) hg hs⟩

end ProductFamilies
end Flows.Anosov.Equilibrium
