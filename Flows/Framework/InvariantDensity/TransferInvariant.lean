module

public import Flows.Framework.InvariantDensity.DensityChange

/-! # Invariance after normalization

The transfer equation makes the adjusted weights sum to one.
Apply the strip identity to a function of the next future and
use the right inverse on each branch.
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
namespace ReferenceLaw
variable {h : X → ℝ} [Countable ι]
variable (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C)
variable (v : RegularDensity μ h ζ (distortionBound lam ζ C))
include g d v

/-- Normalized weights. The sum is exactly one at
every future, including futures outside the departure strips. -/
theorem adjusted_total (he : transfer B q h = h) (x : X) :
    ∑' i, ENNReal.ofReal (adjustedWeight B q h i x) = 1 := by
  have hs := g.summable_transfer d v.pos
    (fun x => (v.bounds d.diameter d.exponent d.geometric.1 g.mass v.mass x).2) x
  have hp (i : ι) : 0 ≤ adjustedWeight B q h i x :=
    (div_pos (mul_pos (d.positive _ _) (v.pos _)) (v.pos _)).le
  rw [← ENNReal.ofReal_tsum_of_nonneg hp (hs.div_const (h x))]
  simp only [adjustedWeight,tsum_div_const]
  change ENNReal.ofReal (transfer B q h x / h x) = _
  rw [he,div_self (v.pos _).ne',ENNReal.ofReal_one]

omit [Countable ι] in
/-- New reference law. Equivalence preserves the
cover and null intersections. The underlying branches are unchanged. -/
theorem adjusted_reference :
    ReferenceLaw B (adjustedWeight B q h) F A (adjustedMeasure μ h) := by
  have ha : adjustedMeasure μ h ≪ μ := withDensity_absolutelyContinuous _ _
  exact ⟨v.adjusted_mass,g.sets,ha.ae_le g.cover,fun _ _ hij => ha (g.disjoint hij),
    g.inverse,g.inside,g.right,g.left,g.future,g.adjusted_measurable v,
    g.adjusted_change v d.positive⟩

/-- Invariant future measure. Test against
indicators pulled back under the future map. -/
theorem adjusted_invariant (he : transfer B q h = h) :
    MeasurePreserving F (adjustedMeasure μ h) (adjustedMeasure μ h) := by
  refine ⟨g.future,Measure.ext fun s hs => ?_⟩
  let u := s.indicator (fun _ => (1 : ℝ≥0∞))
  have hu : Measurable u := measurable_const.indicator hs
  have ha := (g.adjusted_reference d v).sum_integral (u ∘ F) (hu.comp g.future)
  have hb (x : X) : (∑' i, ENNReal.ofReal (adjustedWeight B q h i x) *
      (u ∘ F) (B.inverse i x)) = u x := by
    simp_rw [comp_apply,g.right,ENNReal.tsum_mul_right,g.adjusted_total d v he,one_mul]
  simp_rw [hb] at ha
  simp only [comp_apply] at ha
  rw [← lintegral_map hu g.future] at ha
  simpa [u,lintegral_indicator hs] using ha.symm

/-- Invariant strip law. The normalized weights
remain positive on every branch. -/
theorem adjusted_strips (he : transfer B q h = h) :
    StripLaw B (adjustedWeight B q h) F A (adjustedMeasure μ h) := by
  have a := g.adjusted_reference d v
  exact ⟨a.sets,a.cover,a.disjoint,a.inverse,a.inside,a.right,a.left,
    g.adjusted_invariant d v he,fun i x =>
      div_pos (mul_pos (d.positive i x) (v.pos _)) (v.pos x),a.measurable,a.change⟩

end ReferenceLaw
end Flows.Framework
