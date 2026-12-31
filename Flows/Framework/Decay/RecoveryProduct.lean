module

public import Flows.Framework.Decay.ScaledLocalBound
public import Flows.Framework.Profiles.SobolevInputs

/-! # Dyadic inputs of a recovered product profile -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile
variable [MetricSpace X] {f : ℝ → ℝ} {H : X → ℝ} {C p : ℝ}

/-- Recovered product at one past.
The density factor depends on the future alone. Use a common
constant for its absolute value and its Hölder variation. -/
structure ProductBounds (u : Profile X Y) (H : X → ℝ) (f : ℝ → ℝ)
    (γ K C p : ℝ) : Prop where
  value : ∀ x s, u.value x s = H x * f s
  bound : ∀ x, |H x| ≤ K
  variation : ∀ x z, |H x - H z| ≤ K * dist x z ^ γ
  support : ∀ s, C*p < |s| → f s = 0

/-- Commutation with height differences.
The same density factor occurs at both translated heights. -/
theorem ProductBounds.input (h : u.ProductBounds H f γ K C p) (Q : ℝ) (i : ℕ) (x : X) :
    (u.scaleInput Q i).value x = fun s => H x * heightInput Q i f s := by
  rw [input_eq]
  funext s
  by_cases hi : i = 0
  · simp [heightInput,hi,h.value]
  simp only [heightInput,ite_eq_right hi,h.value]
  ring

/-- Support after a height difference.
Enlarge the radius by two units to include the endpoints
and every translate of length at most one. -/
theorem ProductBounds.vanish (h : u.ProductBounds H f γ K C p)
    (hq : 0 ≤ Q) (i : ℕ) (x : X) (s : ℝ) (hs : C*p+2 ≤ |s|) :
    (u.scaleInput Q i).value x s = 0 := by
  obtain ⟨hr,hl,hu⟩ := width_bounds hq i
  have he := abs_add_le (s+dyadicWidth Q i) (-dyadicWidth Q i)
  rw [add_neg_cancel_right,abs_neg,abs_of_pos hr] at he
  by_cases hi : i = 0
  · simp [h.input,heightInput,hi,h.support s (by linarith)]
  simp [h.input,heightInput,hi,h.support s (by linarith),
    h.support (s+dyadicWidth Q i) (by linarith)]

/-- Two norm bounds with one coefficient.
The Sobolev estimate acts only in height. Pull the density
difference outside that norm for the second estimate. -/
theorem ProductBounds.bounds (h : u.ProductBounds H f γ K C p)
    (hf : SobolevLine f) (hs : hf.normH1 ≤ C*Real.exp (C*p))
    (hq : 0 ≤ Q) (i : ℕ) :
    let D := K * Recovery.coefficient C p i ‖hf.finite.toLp f‖
    (∀ x, HeightBound ((u.scaleInput Q i).value x) D) ∧
    ∀ x z, HeightBound (fun s =>
      (u.scaleInput Q i).value x s - (u.scaleInput Q i).value z s) (D*dist x z ^ γ) := by
  let b := Recovery.coefficient C p i ‖hf.finite.toLp f‖
  have hb : HeightBound (heightInput Q i f) b :=
    (hf.input_bound hq i).mono (min_le_min le_rfl
      (mul_le_mul_of_nonneg_left hs (by positivity)))
  constructor
  · intro x
    rw [h.input]
    exact hb.scale (mul_le_mul_of_nonneg_right (h.bound x) hb.1)
  intro x z
  simp only [h.input,← sub_mul]
  exact hb.scale ((mul_le_mul_of_nonneg_right (h.variation x z) hb.1).trans_eq
    (mul_right_comm _ _ _))

end Profile
end
end Flows.Framework
