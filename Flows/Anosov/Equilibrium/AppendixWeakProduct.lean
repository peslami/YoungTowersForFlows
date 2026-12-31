module

public import Flows.Anosov.Equilibrium.AppendixWeakTime

/-! # The local product formula across every weak stable plaque -/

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

variable [MeasurableSpace M] {μ : Measure M}

/-- Local product at a weak stable plaque.
Fix any transverse first label. Integrate at each time along the corresponding
strong stable arc and through its points along the strong unstable plaques.
The Borel set specifies the height range, including any translation of the time origin. -/
def WeakProduct (μ : Measure M) (U : Passage.Box A) (c : ℝ) :=
  let R := outer_origin U
  ∀ j ∈ labels U,
    ∀ (E : ∀ t : ℝ, A.backward.LiftedArc H.G.a (labels U) (fun y => A.act t (R.oS j y)))
      (ν : ℝ → ℝ → Measure ℝ), (∀ t, H.WeakSlices U j t (ν t)) →
    ∀ S : Set Coordinates, MeasurableSet S → MapsTo Prod.fst S (labels U ×ˢ labels U) →
      MapsTo (shiftHeight (uncurry R.u) ∘ fromPlaque U j) S U.b.target →
      μ ((fun z : Coordinates => A.act (plaqueTime U j z.2 z.1.2) (R.oU z.1.1 z.1.2)) '' S) =
        ∫⁻ t, weakIntegral U φ P c j t S ((E t).mass H.G.ha φ P H.G.r) (ν t)

/-- Change of weak stable plaque.
Changing the first label preserves the normalization of the measure. -/
theorem change_plaque {c : ℝ} (hc : 0 < c) (h : CenterProduct μ U H.F H.G c) :
    H.WeakProduct μ U c := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  have hs : StrongProduct μ U φ P c (H.first U) (H.second U) :=
    (center_product_iff μ H.F H.G H.forward H.reverse hφ hα H.unstable H.stable H.backward
      (H.axes U).D (H.axes U).E hc).mp h
  intro j hj E ν hν S hm hl ht
  obtain ⟨hi,hk⟩ := H.time_translation hj hm hl
  have hu : MapsTo Prod.fst (fromPlaque U j '' S) (labels U ×ˢ labels U) := by
    rintro _ ⟨z,hz,rfl⟩
    exact hl (x := z) hz
  have hv : MapsTo (shiftHeight (uncurry (outer_origin U).u)) (fromPlaque U j '' S)
      U.b.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact ht hz
  have he := hs _ hi hu hv
  rw [← image_comp,H.strong_measure hc hi hu,hk,← H.strong_measure hc hm hl,
    strong_iterated hφ hα _ _ hm hl] at he
  exact he.trans (lintegral_congr (fun t => (H.weak_integral hj hc t S (E t) (hν t)).symm))

/-- One constant for all transverse plaques.
The threshold for the box depends on the adapted chart and is independent
of the stable transversal, its time origin and the arclength lifts. -/
theorem weak_product (h : LiftFormula μ H.F H.G) :
    ∃ c > 0, ∀ b, A.Adapted b → (0 : Coordinates) ∈ b.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = b → 2*U.r < δ → H.WeakProduct μ U c := by
  obtain ⟨c,hc,h⟩ := H.center_formula h
  refine ⟨c,hc,?_⟩
  intro b hb hz
  obtain ⟨d,hd,g⟩ := h b hb hz
  exact ⟨d,hd,fun U hu hr => H.change_plaque hc (g U hu hr)⟩

end ProductFamilies
end Flows.Anosov.Equilibrium
