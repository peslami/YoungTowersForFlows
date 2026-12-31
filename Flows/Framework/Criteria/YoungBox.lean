module

public import Flows.Framework.Towers.UniqueMeasure
public import Flows.Framework.Criteria.FullBox

/-! # The single-box criteria for a realized Young structure

Use the geometric marginal in the forward implication. In the converse
the symbolic domain carries its first-difference metric and the measure
induced by the symbolic marginal.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {β C c γ η b : ℝ}

/-- Single-box criterion on the tower. The two mass
identities supply full coverage and the clock relation supplies
coherence on every strip. -/
theorem singleBox (hη : 0 < η) (hβ : β < 1)
    (star : F5Star T.B.shift T.ν V.stableMeasure Z W η C c γ) :
    SingleBoxConclusion T.B T.ν V.stableMeasure Z W β C c γ
      (T.lam ^ η) (singleGauge T.B.shift η) := by
  let _ : BorelSpace X := T.future.1
  let _ : TopologicalSpace.SeparableSpace X := T.future.2.1
  exact singleBox_of_star T.strip_estimates hη T.mass V.stable_mass hβ star

/-- Symbolic measure on the coding domain.
The complement has zero symbolic measure. -/
noncomputable def symbolicMeasure : Measure V.good := V.E.m.snd.comap Subtype.val

/-- Inclusion of the coding domain. Mapping back to
the entire space of pasts restores the full marginal. -/
theorem inclusion : V.symbolicMeasure.map Subtype.val = V.E.m.snd := by
  rw [symbolicMeasure,(MeasurableEmbedding.subtype_coe V.borel).map_comap,
    Subtype.range_coe,Measure.restrict_eq_self_of_ae_mem V.full]

/-- Projection of the restricted marginal. The
resulting geometric measure is the original stable marginal. -/
theorem symbolic_image : V.symbolicMeasure.map (V.π ∘ Subtype.val) = V.stableMeasure := by
  rw [← Measure.map_map V.measurable measurable_subtype_coe,V.inclusion]
  rfl

variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

/-- Converse on the tower. The shift identity at every
point of the coding domain supplies the common prefixes. No injectivity
of the projection is required. -/
theorem symbolic (hb : b < 1) (hβ : 0 < β) (hC : 0 < C)
    (h : FullBoxBands T.B T.ν V.stableMeasure Z W β b C c γ) :
    ∃ L η : ℝ, C ≤ L ∧ 0 < η ∧
      F5Star (projectedShift T.B.shift (V.π ∘ Subtype.val)) T.ν V.symbolicMeasure Z W η L c γ := by
  have hm := V.E.mass
  rw [← V.inclusion, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ] at hm
  let _ : IsFiniteMeasure V.symbolicMeasure := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  have hn : V.stableMeasure ≠ 0 := by
    intro he
    have hh := V.stable_mass
    rw [he] at hh
    exact zero_ne_one hh
  exact symbolic_of_fullBox T.strip_estimates (zero_le_one.trans T.constant)
    T.future.2.2.2 T.distortion.contracts T.shift
    (commonPrefixes_subtype (V.π ∘ Subtype.val) (fun a => V.invariant a.property)
      (fun a => V.code a a.property))
    (V.measurable.comp measurable_subtype_coe) V.symbolic_image hn hb hβ hC h

end Flows.Framework.YoungStructure.Realization
