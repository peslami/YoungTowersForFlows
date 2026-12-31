module

public import Flows.Anosov.Equilibrium.AppendixProductFamilies

/-! # The weighted measure on the label square -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

/-- Weight on the full square.
Extend the density by zero away from the closed set of labels. -/
def boxWeight (U : Passage.Box A) (φ : M → ℝ) (P : ℝ) : ℝ × ℝ → ℝ≥0∞ :=
  (labels U ×ˢ labels U).indicator (fun z => ENNReal.ofReal (exp (boxLog U φ P z.1 z.2)))

/-- Height-independent density.
The two center translations cancel for every time. -/
theorem strong_eq_weight (hφ : HolderControl φ α K) (hα : 0 < α)
    {z : Coordinates} (hz : z.1 ∈ labels U ×ˢ labels U) (P c : ℝ) :
    strongDensity U φ P c z = c * exp (boxLog U φ P z.1.1 z.1.2) := by
  obtain ⟨a,R,ha,hR,h⟩ := outer_tracking U
  have he := product_cancellation (h _ hz.1 _ hz.2).2 hφ hα ha hR.le
    ((outer_origin U).oU z.1.1 0) P (-(outer_origin U).D z.1.1 z.1.2) z.2
  exact congrArg (fun t => c * exp t) he

/-- Continuous weight on the closed square. -/
theorem weight_cont (U : Passage.Box A) (hφ : HolderControl φ α K) (hα : 0 < α)
    (P : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => exp (boxLog U φ P z.1 z.2)) (labels U ×ˢ labels U) := by
  let S : Set Coordinates := (labels U ×ˢ labels U) ×ˢ univ
  have hc := strong_continuous (P := P) (c := 1) hφ hα
    (show MapsTo Prod.fst S (labels U ×ˢ labels U) from fun _ hz => hz.1)
  apply (hc.comp (f := fun z => (z,0)) (continuousOn_id.prodMk continuousOn_const)
    (fun _ h => ⟨h,mem_univ _⟩)).congr
  intro z hz
  rw [comp_apply,strong_eq_weight (U := U) hφ hα hz,one_mul]

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- The transverse measure on the label square. -/
def transverse (U : Passage.Box A) :=
  ((H.first U).prod (H.second U)).withDensity (boxWeight U φ P)

include H in
/-- Measurable extended weight. -/
theorem weight_meas (U : Passage.Box A) : Measurable (boxWeight U φ P) := by
  classical
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  convert (ENNReal.continuous_ofReal.comp_continuousOn (weight_cont U hφ hα P)).measurable_piecewise
    (continuousOn_const (c := 0)) (show MeasurableSet (labels U ×ˢ labels U) from
      measurableSet_closedBall.prod measurableSet_closedBall) using 1
  ext z
  by_cases hz : z ∈ labels U ×ˢ labels U <;> simp [boxWeight,hz]

/-- Finiteness of the transverse measure.
Use compactness of the square and the two finite center measures. -/
instance transverse_finite (U : Passage.Box A) : IsFiniteMeasure (H.transverse U) := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  have hi : IsCompact (labels U ×ˢ labels U) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := hi.exists_bound_of_continuousOn (weight_cont U hφ hα P)
  apply isFiniteMeasure_withDensity
  refine ne_of_lt ((lintegral_mono (g := fun _ => ENNReal.ofReal B) ?_).trans_lt ?_)
  · intro z
    by_cases hz : z ∈ labels U ×ˢ labels U
    · rw [boxWeight,indicator_of_mem hz]
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB z hz))
    rw [boxWeight,indicator_of_notMem hz]
    exact bot_le
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

end ProductFamilies
end Flows.Anosov.Equilibrium
