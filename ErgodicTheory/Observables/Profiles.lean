module

public import ErgodicTheory.Suspension.BorelFlow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Profiles on unstable plaques

Height is measured from the unstable origin. Bounds on the
square integral include integrability of the square so that the
real integral cannot hide divergence.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}

/-- Height norm bound. The measure in the
height coordinate is Lebesgue measure on the real line. -/
def HeightBound (u : ℝ → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ Integrable (fun s => u s ^ 2) ∧ (∫ s, u s ^ 2) ≤ K ^ 2

/-- Profile. A single past specifies the
plaque. One interval and one norm bound apply to every future. -/
structure Profile (X Y : Type*) [MeasurableSpace X] where
  past : Y
  value : X → ℝ → ℝ
  measurable : Measurable (uncurry value)
  bounded : ∃ R K : ℝ, 1 ≤ R ∧ 0 < K ∧
    (∀ x s, R ≤ |s| → value x s = 0) ∧ ∀ x, HeightBound (value x) K

/-- Regular profile. The same exponent controls
translation in height and variation along the unstable plaque. -/
structure Profile.Regular [MetricSpace X] (u : Profile X Y) (K α R : ℝ) : Prop where
  constant : 0 < K
  exponent : 0 < α ∧ α ≤ 1
  radius : 1 ≤ R
  support : ∀ x s, R ≤ |s| → u.value x s = 0
  height : ∀ x, HeightBound (u.value x) K
  translate : ∀ x v, |v| ≤ 1 →
    HeightBound (fun s => u.value x s - u.value x (s-v)) (K * |v| ^ α)
  future : ∀ x z, HeightBound (fun s => u.value x s - u.value z s) (K * dist x z ^ α)

/-- Observation. Integrate first in height
at a fixed future and then over the future marginal. -/
noncomputable def Profile.observe (u : Profile X Y) (ψ : BorelFlow M)
    (o : X × Y → M) (ν : Measure X) (t : ℝ) (g : M → ℝ) : ℝ :=
  ∫ x, ∫ s, u.value x s * g (ψ.act (t+s) (o (x,u.past))) ∂volume ∂ν

/-- Test functions. The two Lipschitz bounds
refer to the phase metric and elapsed time respectively. -/
structure FlowTest [MetricSpace M] (ψ : BorelFlow M) (L : ℝ) (g : M → ℝ) : Prop where
  constant : 1 ≤ L
  bound : ∀ p, |g p| ≤ 1
  space : ∀ p q, |g p - g q| ≤ L * dist p q
  time : ∀ p s, |g (ψ.act s p) - g p| ≤ L * |s|

variable {g : M → ℝ}

/-- Borel tests. The spatial estimate suffices
for measurability. -/
theorem FlowTest.measurable [MetricSpace M] [BorelSpace M] (h : FlowTest ψ L g) :
    Measurable g := by
  have hl : LipschitzWith ⟨L,zero_le_one.trans h.constant⟩ g :=
    LipschitzWith.of_dist_le_mul fun p q => by rw [Real.dist_eq]; exact h.space p q
  exact hl.continuous.measurable

end Flows.Framework
