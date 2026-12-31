module

public import Flows.Framework.InvariantDensity.TransferInvariant

/-! # Normalization of the future measure

A positive fixed density changes the initial reference law into
an invariant strip law. Neither the contraction rate nor the Hölder
exponent changes. The comparison of measures also transfers the
integrability condition on the roof.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}

/-- Distortion after normalization. The numerator
and denominator have the same logarithmic bound. -/
theorem Past.Distortion.adjusted (d : Distortion B q lam ζ C)
    (v : RegularDensity μ f ζ (distortionBound lam ζ C)) :
    Distortion B (adjustedWeight B q f) lam ζ (2 * distortionBound lam ζ C) := by
  refine ⟨d.diameter,fun i x => div_pos ((d.weighted v.toLogRegular i).pos x) (v.pos x),
    d.factor,d.strict,d.exponent,mul_nonneg (by norm_num) d.geometric.1,d.contracts,?_⟩
  intro i x y
  have hu := d.weighted v.toLogRegular i
  rw [adjustedWeight,adjustedWeight,Real.log_div (hu.pos x).ne' (v.pos x).ne',
    Real.log_div (hu.pos y).ne' (v.pos y).ne',sub_sub_sub_comm,two_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add (hu.logs x y) (v.logs x y))

/-- Lemma 2.3a (Invariant density). The new measure has full
support, mass one and the same null sets as the reference measure.
The same bound preserves every integrable real observable. -/
theorem ReferenceLaw.normalize [Countable ι] [TopologicalSpace.SeparableSpace X]
    [μ.IsOpenPosMeasure] (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C) :
    ∃ h : X → ℝ, RegularDensity μ h ζ (distortionBound lam ζ C) ∧ transfer B q h = h ∧
      adjustedMeasure μ h univ = 1 ∧ (adjustedMeasure μ h).IsOpenPosMeasure ∧
      μ ≪ adjustedMeasure μ h ∧ adjustedMeasure μ h ≪ μ ∧
      StripLaw B (adjustedWeight B q h) F A (adjustedMeasure μ h) ∧
      Past.Distortion B (adjustedWeight B q h) lam ζ (2 * distortionBound lam ζ C) ∧
      (∀ x, ∑' i, ENNReal.ofReal (adjustedWeight B q h i x) = 1) ∧
      ∀ r : X → ℝ, Integrable r μ → Integrable r (adjustedMeasure μ h) := by
  obtain ⟨h,v,he⟩ := g.fixed_density d
  exact ⟨h,v,he,v.adjusted_mass,v.equivalent.isOpenPosMeasure,v.equivalent,
    withDensity_absolutelyContinuous _ _,g.adjusted_strips d v he,d.adjusted v,
    g.adjusted_total d v he,fun _ => v.adjusted_integrable d.diameter d.exponent
      d.geometric.1 g.mass⟩

end Flows.Framework
