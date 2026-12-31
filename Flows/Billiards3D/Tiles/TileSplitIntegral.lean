import Flows.Billiards3D.Tiles.TileSphere
import Flows.Billiards3D.Rectangles.SmallPairFrame

/-! # TileSplitIntegral -/

open Billiard3D Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.PairFrame
variable (F : PairFrame)

/-- Product surface measure and the product
of the two projection factors. -/
def surfacePair := (sphereArea F.o F.r).prod area
/-- Weight. -/
def weight (x : E3 × E3) :=
  ENNReal.ofReal ⟪F.v.v,x.2⟫ * F.q.component F.o F.r x.1

/-- Measurable weight. -/
theorem measurable_weight : Measurable F.weight :=
  Measurable.mul (by fun_prop) ((F.q.component_measurable _ _).comp measurable_fst)

/-- For each fixed position integrate over velocities
first. Then integrate the resulting function over positions. -/
theorem split {f : E3 × E3 → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x * F.weight x ∂F.surfacePair) =
      ∫⁻ q, (∫⁻ v, f (q,v) * ENNReal.ofReal ⟪F.v.v,v⟫ ∂area) *
        F.q.component F.o F.r q ∂sphereArea F.o F.r := by
  have h : Measurable (fun x => f x * F.weight x) := hf.mul F.measurable_weight
  rw [surfacePair,lintegral_prod _ h.aemeasurable]
  refine lintegral_congr fun q => ?_
  rw [← lintegral_mul_const' _ _ (show F.q.component F.o F.r q ≠ ∞ from ENNReal.ofReal_ne_top)]
  exact lintegral_congr (fun v => (mul_assoc _ _ _).symm)

end Flows.Billiards3D.Section.PairFrame
