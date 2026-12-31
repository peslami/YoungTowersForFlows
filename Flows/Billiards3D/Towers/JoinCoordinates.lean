import Flows.Billiards3D.Towers.JoinInverse
import Flows.Billiards3D.Exchange.Exchange
import Flows.Billiards3D.Geometry.Offset

/-! # Return to the block in section coordinates -/

open Set Billiard3D MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Block
open Visit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} (A : Block S) {f g : M → M}

/-- First return in block coordinates. -/
def hit (f : M → M) (p : A.I × A.J) := Visit.first f A.Q (A.point p)

/-- Revisit. -/
def revisit (f : M → M) (p : A.I × A.J) : A.I × A.J :=
  A.chart.symm ⟨induced f A.Q (A.point p),maps f A.Q (A.chart p).property⟩

/-- Hit meas. -/
theorem hit_meas (hf : Measurable f) : Measurable (A.hit f) :=
  (measurable_first hf A.measurable).comp A.embedded.measurable

/-- Revisit meas. -/
theorem revisit_meas (hf : Measurable f) : Measurable (A.revisit f) :=
  A.chart.symm.measurable.comp
    (((measurable_induced hf A.measurable).comp A.embedded.measurable).subtype_mk)

/-- Point revisit. -/
theorem point_revisit (f : M → M) (p : A.I × A.J) :
    A.point (A.revisit f p) = induced f A.Q (A.point p) :=
  congrArg Subtype.val (A.chart.apply_symm_apply _)

/-- On mass. -/
theorem on_mass {P : M → Prop} (h : ∀ᵐ x ∂(flat S).restrict A.Q, P x) :
    ∀ᵐ p ∂A.mass, P (A.point p) := by
  apply ae_of_ae_map A.embedded.measurable.aemeasurable
  rw [A.mass_map]
  exact Measure.ae_smul_measure h _

/-- The first return index is positive almost everywhere. -/
theorem hit_positive (hT : T.FiniteHorizon) (hf : MeasurePreserving f (flat S) (flat S)) :
    ∀ᵐ p ∂A.mass, 1 ≤ A.hit f p := by
  have : IsFiniteMeasure (flat S) := ⟨by rw [flat_one hT]; exact ENNReal.one_lt_top⟩
  refine A.on_mass (P := fun x => 1 ≤ Visit.first f A.Q x) ?_
  filter_upwards [ae_restrict_mem A.measurable,ae_restrict_of_ae (first_positive hf A.measurable)]
    with x hx hp
  exact hp hx

/-- The induced measure of mass one. -/
theorem revisit_preserves (hT : T.FiniteHorizon) (hf : MeasurePreserving f (flat S) (flat S)) :
    MeasurePreserving (A.revisit f) A.mass A.mass := by
  have : IsFiniteMeasure (flat S) := ⟨by rw [flat_one hT]; exact ENNReal.one_lt_top⟩
  have hm := A.revisit_meas hf.measurable
  have hp := preserves hf A.measurable
  refine ⟨hm,A.embedded.map_injective ?_⟩
  rw [Measure.map_map A.embedded.measurable hm,
    show A.point ∘ A.revisit f = induced f A.Q ∘ A.point from funext (A.point_revisit f),
    ← Measure.map_map hp.measurable A.embedded.measurable,A.mass_map,
    Measure.map_smul _ hp.measurable.aemeasurable,hp.map_eq]

/-- The return maps are inverse at returning points. -/
theorem revisit_inv (hs : MapsTo f (regular S) (regular S)) (hg : LeftInvOn g f (regular S))
    {p : A.I × A.J} (hp : 1 ≤ A.hit f p) :
    A.hit g (A.revisit f p) = A.hit f p ∧ A.revisit g (A.revisit f p) = p := by
  have hq : A.point p ∈ A.Q := (A.chart p).property
  have hh := Visit.reverse hs hg (A.inside hq) hq hp
  constructor
  · rw [hit,A.point_revisit]; exact hh.1
  apply A.embedded.injective
  rw [A.point_revisit,A.point_revisit,hh.2]

end Flows.Billiards3D.Section.Block
