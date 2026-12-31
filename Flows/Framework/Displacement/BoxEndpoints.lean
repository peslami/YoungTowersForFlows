module

public import Flows.Framework.Displacement.BoxIteration

/-! # Weighted endpoint estimates inside a future factor -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
namespace Boxes
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {ν : Measure X} {m : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ b β α r ρ : ℝ}

/-- Extension of endpoint tests. Restrict a
Borel test to the future factor. The extra condition on the
triple can be the threshold on the third coordinate or the
entire triple space. -/
theorem endpoint_test {U : Set X} (hu : MeasurableSet U)
    {σ : TripleMeasures X} {p : Triple X → X} {q : Triple X → Prop}
    {w : X → ℝ≥0∞} {L : ℝ≥0∞}
    (hp : ∀ᵐ z ∂ν.restrict Z, ∀ᵐ t ∂σ z, p t ∈ U)
    (h : ∀ A ⊆ U, MeasurableSet A →
      (∫⁻ z in Z, w z * σ z {t | p t ∈ A ∧ q t} ∂ν) ≤ L * ∫⁻ x in A, w x ∂ν)
    (A : Set X) (ha : MeasurableSet A) :
    (∫⁻ z in Z, w z * σ z {t | p t ∈ A ∧ q t} ∂ν) ≤ L * ∫⁻ x in A, w x ∂ν := by
  refine le_trans ?_ ((h (A ∩ U) inter_subset_right (ha.inter hu)).trans
    (mul_le_mul_right (lintegral_mono_set inter_subset_left) _))
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hp] with z hz
  congr 1
  apply measure_congr
  filter_upwards [hz] with t ht
  simp [ht]

end Boxes
end Flows.Framework
