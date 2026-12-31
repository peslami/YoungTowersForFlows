module

public import Flows.Anosov.Equilibrium.AppendixWeakInner

/-! # Two integrations in the local product formula -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j k : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Integration over the weak stable measure.
The inner integral multiplied by the density is a measurable function of
the stable label and time, regardless of the arclength lift used on each plaque. -/
theorem double_integral (hj : j ∈ labels U) {ν : ℝ → ℝ → Measure ℝ}
    (hν : ∀ t, H.WeakSlices U j t (ν t)) {S : Set Coordinates} (hs : MeasurableSet S)
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) :
    (∫⁻ z, innerPlaque U φ P j ν S z ∂H.weakMeasure U j) = H.coordinates U S := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  let w := S.indicator (fun z => ENNReal.ofReal (strongDensity U φ P 1 z))
  have hw : Measurable w := by
    classical
    exact (ENNReal.continuous_ofReal.comp_continuousOn
      (strong_continuous hφ hα hl)).measurable_piecewise continuousOn_const hs
  let v := fun z : ℝ × ℝ => ∫⁻ x, w ((x,z.1),z.2) ∂H.first U
  have hv : Measurable v := by
    have hh : Measurable (fun z : ℝ × (ℝ × ℝ) => w ((z.1,z.2.1),z.2.2)) :=
      hw.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
    exact hh.lintegral_prod_left'
  have he : weakDensity U φ P j * innerPlaque U φ P j ν S = v :=
    funext (H.inner_change hj hν hl)
  have hf : ∀ᵐ z ∂(H.second U).prod volume, weakDensity U φ P j z < ⊤ := by
    apply ae_of_all
    intro z
    by_cases hz : z ∈ labels U ×ˢ (univ : Set ℝ)
    · rw [weakDensity,indicator_of_mem hz]
      exact ENNReal.ofReal_lt_top
    rw [weakDensity,indicator_of_notMem hz]
    exact ENNReal.zero_lt_top
  rw [weakMeasure,lintegral_withDensity_eq_lintegral_mul_non_measurable _ (H.weak_density_meas hj) hf,
    he,lintegral_prod_symm' v hv]
  have h := H.strong_measure one_pos hs hl
  rw [strong_iterated hφ hα _ _ hs hl,ENNReal.ofReal_one,one_mul] at h
  exact h

variable [MeasurableSpace M] {μ : Measure M} {c : ℝ} {H}

/-- The weak stable integral.
Use the strong unstable measure at each point and then the measure of
the transverse weak stable plaque, with the common normalization outside. -/
theorem WeakProduct.double (h : H.WeakProduct μ U c) (hc : 0 < c)
    (hj : j ∈ labels U) {ν : ℝ → ℝ → Measure ℝ}
    (hν : ∀ t, H.WeakSlices U j t (ν t)) {S : Set Coordinates} (hs : MeasurableSet S)
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U))
    (ht : MapsTo (shiftHeight (uncurry (outer_origin U).u) ∘ fromPlaque U j) S U.b.target) :
    μ (plaquePoint U j '' S) = ENNReal.ofReal c *
      ∫⁻ z, innerPlaque U φ P j ν S z ∂H.weakMeasure U j := by
  let E := fun t => (transverse_lift hj H.backward t).some
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  have hk := H.strong_measure hc hs hl
  rw [strong_iterated hφ hα _ _ hs hl] at hk
  rw [H.double_integral hj hν hs hl,← hk]
  exact (h j hj E ν hν S hs hl ht).trans
    (lintegral_congr (fun t => H.weak_integral hj hc t S (E t) (hν t)))

end ProductFamilies
end Flows.Anosov.Equilibrium
