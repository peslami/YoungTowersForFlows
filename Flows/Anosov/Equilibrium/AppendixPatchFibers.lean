module

public import Flows.Anosov.Equilibrium.AppendixPatchDensity

/-! # Integration of the time fibers under a change of chart -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

/-- The length of each time fiber is preserved.
Injectivity of both label changes identifies all preimages on the fiber. -/
theorem BoxOverlap.fiber (B : BoxOverlap U V) (b : ℝ × ℝ → ℝ) {S : Set Coordinates}
    (hs : MeasurableSet S) (hl : MapsTo Prod.fst S (B.X.I ×ˢ B.Y.I))
    {x y : ℝ} (hx : x ∈ B.X.I) (hy : y ∈ B.Y.I) :
    volume (Prod.mk (B.X.f x,B.Y.f y) ⁻¹' (B.change b '' S)) =
      volume (Prod.mk (x,y) ⁻¹' S) := by
  have he : Prod.mk (B.X.f x,B.Y.f y) ⁻¹' (B.change b '' S) =
      (fun t => t + -b (x,y)) ⁻¹' (Prod.mk (x,y) ⁻¹' S) := by
    ext t
    constructor
    · rintro ⟨⟨⟨u,v⟩,s⟩,hh,hm⟩
      obtain ⟨hu,hv⟩ := hl hh
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hm
      obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₁
      obtain rfl := B.X.inj hu hx h₃
      obtain rfl := B.Y.inj hv hy h₄
      subst t
      simpa using hh
    exact fun h => ⟨_,h,by simp [change]⟩
  rw [he]
  exact (measurePreserving_add_right volume (-b (x,y))).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Product in disk coordinates.
The time measure is ordinary Lebesgue measure on the entire line. -/
def coordinates (U : Passage.Box A) : Measure Coordinates := (H.transverse U).prod volume

/-- Integration by time fibers.
Only labels in the prescribed subrectangle enter the integral. -/
theorem by_fibers {I J : Set ℝ} (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hu : I ⊆ labels U) (hv : J ⊆ labels U) {S : Set Coordinates}
    (hs : MeasurableSet S) (hl : MapsTo Prod.fst S (I ×ˢ J)) :
    H.coordinates U S =
      ∫⁻ y in J, ∫⁻ x in I, ENNReal.ofReal (exp (boxLog U φ P x y)) *
        volume (Prod.mk (x,y) ⁻¹' S) ∂H.first U ∂H.second U := by
  let v := fun z : ℝ × ℝ => volume (Prod.mk z ⁻¹' S)
  have hm : Measurable v := measurable_measure_prodMk_left hs
  let k := boxWeight U φ P * v
  have hk : Measurable k := (H.weight_meas U).mul hm
  have he : (I ×ˢ J).indicator k = k := by
    ext z
    by_cases hz : z ∈ I ×ˢ J
    · exact indicator_of_mem hz _
    have ht : Prod.mk z ⁻¹' S = ∅ := eq_empty_of_forall_notMem (fun _ h => hz (hl h))
    simp [indicator_of_notMem hz,k,v,ht]
  rw [coordinates,Measure.prod_apply hs,transverse,
    lintegral_withDensity_eq_lintegral_mul _ (H.weight_meas U) hm]
  change (∫⁻ z, k z ∂(H.first U).prod (H.second U)) = _
  rw [← he,lintegral_indicator (hi.prod hj),setLIntegral_prod_symm k hk.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hj] with y hy
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hi] with x hx
  have hz : (x,y) ∈ labels U ×ˢ labels U := ⟨hu hx,hv hy⟩
  exact congrArg (fun t => t * v (x,y)) (indicator_of_mem hz _)

end ProductFamilies
end Flows.Anosov.Equilibrium
