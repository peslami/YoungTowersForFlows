import Flows.Billiards3D.Coding.LinkSaturation

/-! # Triviality of the Pinsker algebra of the collision map -/
open Set Billiard3D MeasureTheory Filter FlowEntropy
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Coding
open Curvature Patch
variable {T : Table}
local notation "X" => E3 × E3

theorem pinsker (hT : T.FiniteHorizon) {A : Set (ℤ → Alphabet T)} (ha : MeasurableSet A)
    (hz : FlowEntropy.rate (mass hT) advance (binary A) = 0) :
    mass hT A = 0 ∨ mass hT A = 1 := by
  apply constant_mass hT ha
  intro l
  have he : MeasurePreserving (shift (Alphabet T)) (mass hT) (mass hT) := preserving hT
  exact signed_names hT ((he.measurable.iterate l) ha) (translate_zero he ha hz l)

/-- A completed event represented by a zero-rate binary label is trivial. -/
theorem pinsker_cell (hT : T.FiniteHorizon) {B : Set (X)}
    (h : ∃ A : Set (ℤ → Alphabet T), MeasurableSet A ∧ code hT ⁻¹' A =ᵐ[T.mu] B ∧
      FlowEntropy.rate (mass hT) advance (binary A) = 0) :
    T.mu B = 0 ∨ T.mu B = 1 := by
  obtain ⟨A,ha,he,hz⟩ := h
  have ht := pinsker hT ha hz
  rwa [mass, Measure.map_apply (code_meas hT) ha,measure_congr he] at ht

end Flows.Billiards3D.Section.Polygon.Coding
end
