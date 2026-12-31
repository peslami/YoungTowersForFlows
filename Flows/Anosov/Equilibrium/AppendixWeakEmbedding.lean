module

public import Flows.Anosov.Equilibrium.AppendixWeakDouble

/-! # Embedding the weak stable plaque in the manifold -/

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

/-- Stable plaque embedding.
Apply the time parameter to the stable origin at the prescribed first label. -/
def stableChart (U : Passage.Box A) (j : ℝ) (z : ℝ × ℝ) :=
  A.act z.2 ((outer_origin U).oS j z.1)

/-- Reading a weak stable plaque point.
Recover the stable label and subtract the starting height to recover time. -/
def stableRead (U : Passage.Box A) (j : ℝ) (p : M) :=
  ((U.b p).1.2,(U.b p).2 - (outer_origin U).s j (U.b p).1.2)

/-- Transversal inside the chart. -/
def Crosses (U : Passage.Box A) (j : ℝ) (W : Set (ℝ × ℝ)) :=
  ∀ z ∈ W, ((j,z.1),z.2 + (outer_origin U).s j z.1) ∈ U.b.target

/-- The transversal crosses the selected domain.
Evaluate the target condition on the prescribed first label. -/
theorem crosses {I J L : Set ℝ} (hj : j ∈ I)
    (ht : MapsTo (shiftHeight (uncurry (outer_origin U).u) ∘ fromPlaque U j)
      ((I ×ˢ J) ×ˢ L) U.b.target) : Crosses U j (J ×ˢ L) := by
  intro z hz
  have he := ht (show ((j,z.1),z.2) ∈ (I ×ˢ J) ×ˢ L from ⟨⟨hj,hz.1⟩,hz.2⟩)
  change ((j,z.1),plaqueTime U j z.2 z.1 + (outer_origin U).u j z.1) ∈ U.b.target at he
  unfold Heights.s
  rw [Circulation.Form.difference,add_comm (Circulation.Form.unstableOrigin _ _ _ _ _ _),← add_assoc]
  exact he

variable {W : Set (ℝ × ℝ)}

/-- Recovery of the label and time.
The chart excludes any identification arising from a return outside the plaque. -/
theorem Crosses.left (h : Crosses U j W) : LeftInvOn (stableRead U j) (stableChart U j) W := by
  intro z hz
  have he : stableChart U j z = U.b.symm ((j,z.1),z.2 + (outer_origin U).s j z.1) := by
    rw [stableChart,Heights.oS,A.add]
    exact (U.adapted.2.2.2.1 _ _ (h z hz)).symm
  rw [he,stableRead,U.b.right_inv (h z hz)]
  simp

variable [MeasurableSpace M] [BorelSpace M]

/-- Weak stable measure on the manifold.
Push the restricted measure in stable label and time to the embedded plaque. -/
def stableMeasure (U : Passage.Box A) (j : ℝ) (W : Set (ℝ × ℝ)) : Measure M :=
  ((H.weakMeasure U j).comap (Subtype.val : W → ℝ × ℝ)).map (W.domRestrict (stableChart U j))

/-- Integration on the embedded plaque.
Use injectivity to retain arbitrary nonnegative integrands. -/
theorem stable_integral (hj : j ∈ labels U) (hw : MeasurableSet W)
    (hl : MapsTo Prod.fst W (labels U)) (ht : Crosses U j W) (v : M → ℝ≥0∞) :
    (∫⁻ p, v p ∂H.stableMeasure U j W) =
      ∫⁻ z in W, v (stableChart U j z) ∂H.weakMeasure U j := by
  let := A.compact
  let E := (transverse_lift hj H.backward 0).some
  have he : ContinuousOn ((outer_origin U).oS j) (labels U) := by
    simpa only [A.zero] using E.continuous
  have hc : ContinuousOn (stableChart U j) W := A.joint.comp_continuousOn
    (continuous_snd.continuousOn.prodMk (he.comp continuous_fst.continuousOn hl))
  rw [stableMeasure,(hc.measurableEmbedding hw ht.left.injOn).lintegral_map,
    ← map_comap_subtype_coe hw,(MeasurableEmbedding.subtype_coe hw).lintegral_map]
  rfl

end ProductFamilies
end Flows.Anosov.Equilibrium
