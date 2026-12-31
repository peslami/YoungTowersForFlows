module

public import Flows.Anosov.Equilibrium.AppendixWeakProduct

/-! # Borel sets in the plaque coordinates -/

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

/-- Point of an unstable plaque.
At fixed time and stable label vary the first label only. -/
def plaquePoint (U : Passage.Box A) (j : ℝ) (z : Coordinates) : M :=
  A.act (plaqueTime U j z.2 z.1.2) ((outer_origin U).oU z.1.1 z.1.2)

/-- Continuity in the plaque coordinates.
Use the height of the translated stable arc and the horizontal displacement. -/
theorem plaque_continuous (hj : j ∈ labels U) {S : Set Coordinates}
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) : ContinuousOn (plaquePoint U j) S := by
  let R := outer_origin U
  have hd : ContinuousOn (disk U.b) (labels U ×ˢ labels U) :=
    U.b.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const) R.target
  have ho : ContinuousOn (uncurry R.oU) (labels U ×ˢ labels U) :=
    A.joint.comp_continuousOn ((height_continuous U).prodMk hd)
  have hc : ContinuousOn (fun z : Coordinates => plaqueTime U j z.2 z.1.2) S := by
    have hv := (plaqueTime_continuous hj 0).comp (f := fun z : Coordinates => z.1.2)
      continuous_fst.snd.continuousOn (fun z hz => (hl hz).2)
    simp only [plaqueTime,comp_def,zero_add] at hv
    exact continuous_snd.continuousOn.add hv
  exact A.joint.comp_continuousOn (hc.prodMk (ho.comp continuous_fst.continuousOn hl))

variable [MeasurableSpace M] [BorelSpace M]

/-- Borel pullback of an ambient set.
Extend the coordinate function measurably outside its domain. -/
theorem plaque_preimage (hj : j ∈ labels U) {S : Set Coordinates} (hs : MeasurableSet S)
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) {Z : Set M} (hz : MeasurableSet Z) :
    MeasurableSet (S ∩ plaquePoint U j ⁻¹' Z) := by
  classical
  let e := S.piecewise (plaquePoint U j) (fun _ => U.b.symm 0)
  have he : Measurable e := (plaque_continuous hj hl).measurable_piecewise continuousOn_const hs
  have hk : S ∩ plaquePoint U j ⁻¹' Z = S ∩ e ⁻¹' Z := by
    ext z
    by_cases h : z ∈ S <;> simp [h,e]
  rw [hk]
  exact hs.inter (hz.preimage he)

end ProductFamilies
end Flows.Anosov.Equilibrium
