import Flows.Billiards3D.Towers.JoinTimes
import ErgodicTheory.Suspension.SectionMeasuredTail

/-! # From the exponential bound on the tail of the roof to an integral -/

open Set Real MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section

/-- Exponential tail on an arithmetic progression.
The bound is required only for sufficiently large indices. -/
theorem roof_integral {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {τ : X → ℝ} (hm : Measurable τ) {A D B c : ℝ} (hD : 0 < D) (hc : 0 < c)
    (ht : ∀ᶠ n : ℕ in atTop, μ.real {x | A+D*n < τ x} ≤ B*exp (-c*n)) :
    ∃ r > 0, Integrable (fun x => exp (r*τ x)) μ :=
  Flows.Framework.SectionVisits.roof_integral hm hD hc ht

end Flows.Billiards3D.Section
