module

public import Flows.Anosov.Passages.PassageModulus

/-! # Scalar derivative coefficients -/

@[expose] public section
open Set Filter Metric Real
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal
variable {F : Coordinates → Coordinates} {z : Coordinates} {f g : ℝ → ℝ}

/-- Axis coefficient.
Evaluate the derivative on the corresponding coordinate vector. -/
def coefficient (a : Bool) (D : Coordinates →L[ℝ] Coordinates) :=
  if a then (D first).1.1 else (D second).1.2

/-- Operator norm estimate.
Bound the selected component of the image of a unit vector. -/
theorem coefficient_bound (a : Bool) (D : Coordinates →L[ℝ] Coordinates) :
    |coefficient a D| ≤ ‖D‖ := by
  cases a
  · have h := D.le_opNorm second
    rw [show ‖second‖ = 1 by simp [second,Prod.norm_def],mul_one,Prod.norm_def,Prod.norm_def] at h
    simpa [coefficient] using (max_le_iff.mp (max_le_iff.mp h).1).2
  have h := D.le_opNorm first
  rw [show ‖first‖ = 1 by simp [first,Prod.norm_def],mul_one,Prod.norm_def,Prod.norm_def] at h
  simpa [coefficient] using (max_le_iff.mp (max_le_iff.mp h).1).1

/-- Variation of a coefficient.
Apply the norm bound to a difference of linear maps. -/
theorem coefficient_dist (a : Bool) (D E : Coordinates →L[ℝ] Coordinates) :
    |coefficient a D - coefficient a E| ≤ ‖D-E‖ := by
  have he : coefficient a D - coefficient a E = coefficient a (D-E) := by cases a <;> rfl
  rw [he]
  exact coefficient_bound a _

/-- Identification with the scalar derivatives.
Differentiate the separated coordinate formulas. -/
theorem coefficients (hf : DifferentiableAt ℝ F z)
    (he : ∀ᶠ w in 𝓝 z, (F w).1 = (f w.1.1,g w.1.2)) :
    coefficient true (fderiv ℝ F z) = deriv f z.1.1 ∧
    coefficient false (fderiv ℝ F z) = deriv g z.1.2 := by
  obtain ⟨hr,hs⟩ := scalar_diff hf he
  have h := projected hf hr hs he
  constructor
  · simpa [coefficient,first] using congrArg Prod.fst (h first)
  simpa [coefficient,second] using congrArg Prod.snd (h second)

end Flows.Anosov.Passage
