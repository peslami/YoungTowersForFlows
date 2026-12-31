module

public import Flows.Framework.Suspension.RectangleGibbs
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Positive weights and the strip law

A null arrival image would force zero mass on the departure strip.
The uniform lower bound on the density thus gives strictly positive
weights at every future coordinate.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.RectangleLaw
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {B : BranchData X Y ι} {F : X → X} {A : ι → Set X}
    {R : X × Y → X × Y} {μ : Measure X} {ν : Measure Y} {m : Measure (X × Y)}
    {H : X × Y → ℝ} (D : RectangleLaw B F A R μ ν m H)
include D
variable [IsFiniteMeasure ν] {C a : ℝ}

/-- Measurability of the weights. The past measure
is restricted to a fixed image for each label. -/
theorem weight_measurable (i : ι) : Measurable (weight B ν H i) :=
  (D.measurable.stronglyMeasurable.integral_prod_right'
    (ν := ν.restrict (range (B.stable i)))).measurable

/-- Lower bound. Integrate the constant lower
bound against the same restricted measure. -/
theorem weight_lower (hu : ∀ p, H p ≤ C) (hl : ∀ p, a ≤ H p) (i : ι) (x : X) :
    ν.real (range (B.stable i)) * a ≤ weight B ν H i x := by
  have he := integral_mono (integrable_const a) (D.fiber hu x (range (B.stable i)))
    (fun y => hl (x,y))
  rwa [integral_const,measureReal_restrict_apply_univ,smul_eq_mul] at he

variable [Countable ι] [StandardBorelSpace Y]

/-- Positive image mass. Use the constant test
in the Gibbs identity. -/
theorem image_mass (hu : ∀ p, H p ≤ C) (i : ι) : ν (range (B.stable i)) ≠ 0 := by
  intro h
  have he := D.change hu i (fun _ => 1) measurable_const
  apply D.mass i
  simpa [weight,Measure.restrict_eq_zero.mpr h] using he

/-- Pointwise positivity. The lower bound is
strictly positive for every image. -/
theorem weight_positive (hu : ∀ p, H p ≤ C) (ha : 0 < a) (hl : ∀ p, a ≤ H p)
    (i : ι) (x : X) : 0 < weight B ν H i x :=
  lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos (D.image_mass hu i) (measure_ne_top _ _)) ha)
    (D.weight_lower hu hl i x)

/-- Strip law of a rectangle. The future marginal
and the integrated weights satisfy the strip law used to construct
the natural extension. -/
theorem strips (hu : ∀ p, H p ≤ C) (ha : 0 < a) (hl : ∀ p, a ≤ H p) :
    StripLaw B (weight B ν H) F A μ :=
  ⟨D.sets,D.cover,D.disjoint,D.inverse,D.inside,D.right,D.left,D.future_invariant,
    D.weight_positive hu ha hl,D.weight_measurable,D.change hu⟩

end Flows.Framework.RectangleLaw
