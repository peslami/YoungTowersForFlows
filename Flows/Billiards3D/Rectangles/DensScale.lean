import Flows.Billiards3D.Rectangles.DensQuotient

/-! # DensScale -/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Normalizing the section measure leaves the
restricted exchange constant unchanged. -/
theorem scale {m : Measure (X × Y)} [IsFiniteMeasure m] {K : ℝ≥0∞}
    {s : Set ((X × Y) × (X × Y))}
    (h : ((m.prod m).restrict s).map exchange ≤ K • (m.prod m).restrict s) (c : ℝ≥0∞) :
    (((c • m).prod (c • m)).restrict s).map exchange ≤
      K • ((c • m).prod (c • m)).restrict s := by
  rw [Measure.prod_smul_left,Measure.prod_smul_right,
    Measure.restrict_smul,Measure.restrict_smul,
    Measure.map_smul _ exchange_measurable.aemeasurable,
    Measure.map_smul _ exchange_measurable.aemeasurable,smul_comm K c,smul_comm K c]
  intro a
  exact mul_le_mul_right (mul_le_mul_right (h a) c) c

end Flows.Billiards3D.Section.Density
