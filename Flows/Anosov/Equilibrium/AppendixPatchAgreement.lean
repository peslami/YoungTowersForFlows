module

public import Flows.Anosov.Equilibrium.AppendixPatchFibers

/-! # Local agreement in disk coordinates -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Agreement on a coordinate overlap.
The Lebesgue lengths of matched fibers coincide, and the two center factors
cancel the change of transverse density. -/
theorem coordinate_agreement (B : BoxOverlap U V) (b : ℝ × ℝ → ℝ) {S : Set Coordinates}
    (hs : MeasurableSet S) (hl : MapsTo Prod.fst S (B.X.I ×ˢ B.Y.I))
    (hk : MeasurableSet (B.change b '' S)) :
    H.coordinates U S = H.coordinates V (B.change b '' S) := by
  have hi := B.X.compact.measurableSet
  have hj := B.Y.compact.measurableSet
  have hm := (B.X.compact.image_of_continuousOn B.X.cont).measurableSet
  have hn := (B.Y.compact.image_of_continuousOn B.Y.cont).measurableSet
  have ht : MapsTo Prod.fst (B.change b '' S) ((B.X.f '' B.X.I) ×ˢ (B.Y.f '' B.Y.I)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨_,(hl hz).1,rfl⟩,⟨_,(hl hz).2,rfl⟩⟩
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  have hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-H.G.a*t) := by
    rw [H.same]
    exact H.unstable
  let w := fun x y : ℝ => volume (Prod.mk (x,y) ⁻¹' (B.change b '' S))
  have he := B.integral H.F H.G H.forward H.reverse hφ hα H.unstable H.stable hu H.backward
    (H.axes U).D (H.axes U).E (H.axes V).D (H.axes V).E w
  rw [H.by_fibers hi hj B.X.inside B.Y.inside hs hl,
    H.by_fibers hm hn B.X.into.image_subset B.Y.into.image_subset hk ht]
  refine Eq.trans ?_ he.symm
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hj] with y hy
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hi] with x hx
  exact congrArg (fun t => ENNReal.ofReal (exp (boxLog U φ P x y)) * t) (B.fiber b hs hl hx hy).symm

variable [MeasurableSpace M] [BorelSpace M]

/-- Agreement near each common point.
Shrink the neighborhood once for all Borel sets considered there. -/
theorem near_agreement {q : M} (hu : q ∈ patch U) (hv : q ∈ patch V) :
    ∃ W ∈ 𝓝 q, W ⊆ patch U ∩ patch V ∧
      ∀ Z ⊆ W, MeasurableSet Z → H.coordinates U (U.b '' Z) = H.coordinates V (V.b '' Z) := by
  obtain ⟨B,b,h⟩ := patch_transition hu hv
  let W := patch U ∩ patch V
  have hm := ((patch_open U).inter (patch_open V)).mem_nhds (show q ∈ W from ⟨hu,hv⟩)
  refine ⟨_,inter_mem hm h,inter_subset_left,?_⟩
  intro Z hz hk
  have hi : Z ⊆ U.b.source := fun _ hx => (hz hx).1.1.1
  have hj : Z ⊆ V.b.source := fun _ hx => (hz hx).1.2.1
  have he : V.b '' Z = B.change b '' (U.b '' Z) := by
    rw [← image_comp]
    exact image_congr (fun _ hx => (hz hx).2.2)
  have hl : MapsTo Prod.fst (U.b '' Z) (B.X.I ×ˢ B.Y.I) := by
    rintro _ ⟨z,hz',rfl⟩
    exact (hz hz').2.1
  have hv' := image_meas V.b hj hk
  rw [he] at hv' ⊢
  exact H.coordinate_agreement B b (image_meas U.b hi hk) hl hv'

end ProductFamilies
end Flows.Anosov.Equilibrium
