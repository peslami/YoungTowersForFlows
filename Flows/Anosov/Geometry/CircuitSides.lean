module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Oriented circulation on the transverse disk -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace Flows.Anosov.Circulation

/-- Coordinate form.
The first coefficient measures motion along projected unstable plaques at fixed stable coordinate. -/
structure Form where
  P : ℝ → ℝ → ℝ
  Q : ℝ → ℝ → ℝ


variable (ω : Form) (x x' y y' : ℝ)

/-- Circuit time.
Take the negative circulation starting with the projected unstable side. -/
def Form.time : ℝ :=
  -(∫ a in x..x', ω.P a y) - (∫ b in y..y', ω.Q x' b) +
    (∫ a in x..x', ω.P a y') + (∫ b in y..y', ω.Q x b)

/-- Orientation convention.
Reverse the endpoints on the third and fourth sides. -/
theorem Form.oriented :
    ω.time x x' y y' =
      -((∫ a in x..x', ω.P a y) + (∫ b in y..y', ω.Q x' b) +
        (∫ a in x'..x, ω.P a y') + (∫ b in y'..y, ω.Q x b)) := by
  rw [Form.time,intervalIntegral.integral_symm x x',intervalIntegral.integral_symm y y']
  ring

/-- Subdivision in the unstable coordinate.
Apply interval additivity to both projected unstable sides. -/
theorem Form.split_x (z : ℝ)
    (h₁ : IntervalIntegrable (fun a => ω.P a y) volume x z)
    (h₂ : IntervalIntegrable (fun a => ω.P a y) volume z x')
    (h₃ : IntervalIntegrable (fun a => ω.P a y') volume x z)
    (h₄ : IntervalIntegrable (fun a => ω.P a y') volume z x') :
    ω.time x x' y y' = ω.time x z y y' + ω.time z x' y y' := by
  unfold Form.time
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ h₄]
  ring

/-- Subdivision in the stable coordinate.
Apply interval additivity to both projected stable sides. -/
theorem Form.split_y (z : ℝ)
    (h₁ : IntervalIntegrable (ω.Q x) volume y z)
    (h₂ : IntervalIntegrable (ω.Q x) volume z y')
    (h₃ : IntervalIntegrable (ω.Q x') volume y z)
    (h₄ : IntervalIntegrable (ω.Q x') volume z y') :
    ω.time x x' y y' = ω.time x x' y z + ω.time x x' z y' := by
  unfold Form.time
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_add_adjacent_intervals h₃ h₄]
  ring

/-- Cancellation of endpoint shifts.
The four changes telescope when each side integral gains an endpoint difference. -/
theorem Form.change (ω' : Form) (τ : ℝ → ℝ → ℝ)
    (h : ∀ b ∈ ({y,y'} : Set ℝ),
      (∫ a in x..x', ω'.P a b) = (∫ a in x..x', ω.P a b) + (τ x' b - τ x b))
    (v : ∀ a ∈ ({x,x'} : Set ℝ),
      (∫ b in y..y', ω'.Q a b) = (∫ b in y..y', ω.Q a b) + (τ a y' - τ a y)) :
    ω'.time x x' y y' = ω.time x x' y y' := by
  unfold Form.time
  rw [h y (by simp),h y' (by simp),v x (by simp),v x' (by simp)]
  ring


end Flows.Anosov.Circulation
