module

public import Flows.Anosov.Equilibrium.AppendixWeakDensity

/-! # The weak stable measure in plaque coordinates -/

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

/-- Weak stable measure.
Use the second center measure in the stable label and Lebesgue measure in time,
with the weak stable density. -/
def weakMeasure (U : Passage.Box A) (j : ℝ) : Measure (ℝ × ℝ) :=
  ((H.second U).prod volume).withDensity (weakDensity U φ P j)

/-- Construction by translated stable arcs.
For each fixed time use the conformal measure on the translated strong stable arc.
No joint measurability of the choices of complete lines is required. -/
theorem weak_integrate (hj : j ∈ labels U)
    (E : ∀ t : ℝ, A.backward.LiftedArc H.G.a (labels U)
      (fun y => A.act t ((outer_origin U).oS j y)))
    {v : ℝ × ℝ → ℝ≥0∞} (hv : Measurable v) :
    (∫⁻ z, v z ∂H.weakMeasure U j) =
      ∫⁻ t, ∫⁻ y, v (y,t) ∂(E t).mass H.G.ha φ P H.G.r := by
  have hw := H.weak_density_meas hj
  rw [weakMeasure,lintegral_withDensity_eq_lintegral_mul _ hw hv,
    lintegral_prod_symm' _ (hw.mul hv)]
  apply lintegral_congr
  intro t
  rw [H.weak_vertical hj t (E t)]
  apply lintegral_congr_ae
  filter_upwards [(H.axes U).E.supported measurableSet_closedBall H.G.ha φ P H.G.r] with y hy
  rw [Pi.mul_apply,weakDensity,indicator_of_mem
    (show (y,t) ∈ labels U ×ˢ (univ : Set ℝ) from ⟨hy,mem_univ _⟩)]

/-- Measuring a Borel set on a weak stable plaque.
The vertical section in time t is integrated against the corresponding stable measure. -/
theorem weak_sections (hj : j ∈ labels U)
    (E : ∀ t : ℝ, A.backward.LiftedArc H.G.a (labels U)
      (fun y => A.act t ((outer_origin U).oS j y)))
    {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    H.weakMeasure U j S =
      ∫⁻ t, (E t).mass H.G.ha φ P H.G.r ((fun y => (y,t)) ⁻¹' S) := by
  rw [← lintegral_indicator_one hs,H.weak_integrate hj E (measurable_one.indicator hs)]
  apply lintegral_congr
  intro t
  rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_right)]
  apply lintegral_congr
  intro y
  by_cases h : (y,t) ∈ S <;> simp [h]

end ProductFamilies
end Flows.Anosov.Equilibrium
