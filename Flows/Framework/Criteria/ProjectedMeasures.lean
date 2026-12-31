module

public import Flows.Framework.Criteria.PrefixEstimate
public import Mathlib.MeasureTheory.Group.Arithmetic

/-! # Transfer of the estimates to symbolic pasts

The two endpoint bounds involve only the future coordinates. For the
lower bound we project the two stable coordinates with the same map,
using a product of two copies of the stable marginal.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Flows.Framework

variable {X Y H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]
    {s : X → Y → ℝ} {π : H → Y} {νI : Measure X} {νJ : Measure Y} {νH : Measure H}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ ρ M : ℝ} {σ : TripleMeasures X}

omit [MeasurableSpace H] in
/-- Measurable displacement test. The factor in the triple
does not enter this test. -/
theorem measurable_displacement_test (hs : Measurable (Function.uncurry s)) (a : ℝ) :
    MeasurableSet {p : Triple X × Y × Y |
      a ≤ |displacement s p.1.1 p.1.2.1 p.2.1 p.2.2|} := by
  have h (f : Triple X × Y × Y → X) (g : Triple X × Y × Y → Y)
      (hf : Measurable f) (hg : Measurable g) : Measurable fun p => s (f p) (g p) :=
    hs.comp (hf.prodMk hg)
  apply measurableSet_le measurable_const
  unfold displacement
  refine (continuous_abs.measurable.comp ?_)
  refine (((h _ _ ?_ ?_).sub (h _ _ ?_ ?_)).sub (h _ _ ?_ ?_)).add (h _ _ ?_ ?_)
  all_goals first
    | exact measurable_fst.fst
    | exact measurable_fst.snd.fst
    | exact measurable_snd.fst
    | exact measurable_snd.snd

/-- Two projected coordinates. No inverse to the coding
map is required. The measure of triples may depend on the initial future. -/
theorem projected_lower_mass [IsFiniteMeasure νH]
    (hs : Measurable (Function.uncurry s)) (hp : Measurable π) (hm : νH.map π = νJ)
    (μ : Measure (Triple X)) (a : ℝ) :
    (μ.prod (νH.prod νH)) {p | a ≤
      |displacement (projectedShift s π) p.1.1 p.1.2.1 p.2.1 p.2.2|} =
    (μ.prod (νJ.prod νJ)) {p | a ≤
      |displacement s p.1.1 p.1.2.1 p.2.1 p.2.2|} := by
  have hmp : Measurable (Prod.map π π) := hp.prodMap hp
  have eq : μ.prod (νJ.prod νJ) = (μ.prod (νH.prod νH)).map (Prod.map id (Prod.map π π)) := by
    rw [← hm, Measure.map_prod_map νH νH hp hp,
      ← Measure.map_prod_map μ (νH.prod νH) measurable_id hmp, Measure.map_id]
  rw [eq, Measure.map_apply (measurable_id.prodMap hmp) (measurable_displacement_test hs a)]
  rfl

/-- Preservation of the marginal bounds. The upper constant
can be enlarged while the lower constant and the tail exponent stay fixed. -/
theorem EndpointBounds.project [IsFiniteMeasure νH]
    (he : EndpointBounds s νI νJ Z W C c γ ρ σ) (hs : Measurable (Function.uncurry s))
    (hp : Measurable π) (hm : νH.map π = νJ) (hM : C ≤ M) :
    EndpointBounds (projectedShift s π) νI νH Z W M c γ ρ σ where
  measurable := he.measurable
  mass := he.mass
  lower := by
    apply he.lower.mono
    intro z hz
    rw [projected_lower_mass hs hp hm]
    exact hz
  first := by
    intro w hw A hA t ht
    refine (he.first w hw A hA t ht).trans (mul_le_mul_left ?_ _)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hM
      (Real.rpow_nonneg (zero_le_one.trans ht) _))
  second := by
    intro w hw A hA
    exact (he.second w hw A hA).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hM) _)

end Flows.Framework
