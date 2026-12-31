module

public import Flows.Framework.Criteria.Recoding

/-! # Equality of the phase measures after recoding

The projection from sequences to symbolic pasts is the identity on a
set of full measure. Its composition with the geometric projection
therefore gives the original past at almost every sequence. No inverse
of the geometric projection is used.
-/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework.YoungStructure.Realization
open Past
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
variable (W : V.recode.Realization)

/-- Agreement at symbolic pasts. Intersect the two
domains of convergence and use uniqueness of the symbolic limit. -/
theorem recode_projection :
    V.project ∘ W.π =ᵐ[V.E.m.snd] V.π := by
  have hw := W.full
  rw [V.symbolic_base W.E] at hw
  filter_upwards [V.full,hw] with a ha h
  let u : V.retained := ⟨a,0,ha⟩
  have he : W.π a = u := tendsto_nhds_unique (W.limit a h u) (V.symbolic_limit u u)
  rw [comp_apply,he]
  exact V.project_eq u ha

/-- Stable marginal after recoding. The geometric
marginal is the image under the projection from retained pasts. -/
theorem recode_stable : W.stableMeasure.map V.project = V.stableMeasure := by
  rw [stableMeasure,Measure.map_map V.project_measurable W.measurable,
    V.symbolic_base W.E,Measure.map_congr (V.recode_projection W)]
  rfl

/-- Identical tower measure. Both the symbolic base
measure and the stable clock agree before projection to phase space. -/
theorem recode_tower : W.towerMeasure = V.towerMeasure := by
  rw [towerMeasure,V.symbolic_base W.E]
  rfl

/-- Identical phase measure. Above almost every
base point the same stable origin is used at all heights. -/
theorem recode_phase : W.phaseMeasure = V.phaseMeasure := by
  have hs : MeasurePreserving Prod.snd V.E.m V.E.m.snd := ⟨measurable_snd,rfl⟩
  have ha : V.towerMeasure ≪ V.E.m.prod (volume : Measure ℝ) :=
    Measure.smul_absolutelyContinuous.trans (Measure.absolutelyContinuous_of_le
      Measure.restrict_le_self)
  change W.towerMeasure.map _ = V.towerMeasure.map _
  rw [V.recode_tower W]
  apply Measure.map_congr
  filter_upwards [ha.ae_le (Measure.quasiMeasurePreserving_fst.ae
      (hs.quasiMeasurePreserving.ae (V.recode_projection W)))] with p hp
  exact congrArg (fun y => ψ.act p.2 (T.b (p.1.1,y))) hp

/-- Common prefixes in the new structure. The
projection intertwines the removal of the head with a stable branch. -/
theorem project_prefixes : CommonPrefixes T.B V.project := by
  apply commonPrefixes_subtype V.project (fun a => V.tail_mem a.property)
  intro a
  exact (congrArg V.project (V.head_drop a)).trans (V.project_push _ _)

open scoped ENNReal

/-- Full-box converse for the recoded structure.
The conclusion uses the stable
measure and the time shift of the new Young structure. -/
theorem recode_star {Z : Set X} {U : Set (X → ℝ≥0∞)} {β b C c γ : ℝ}
    (hb : b < 1) (hβ : 0 < β) (hC : 0 < C)
    (h : FullBoxBands T.B T.ν V.stableMeasure Z U β b C c γ) :
    ∃ L η : ℝ, C ≤ L ∧ 0 < η ∧
      F5Star V.recode.B.shift V.recode.ν W.stableMeasure Z U η L c γ := by
  let _ : IsFiniteMeasure W.stableMeasure :=
    ⟨by rw [W.stable_mass]; exact ENNReal.one_lt_top⟩
  have hn : V.stableMeasure ≠ 0 := by
    intro e
    have hh := V.stable_mass
    rw [e] at hh
    exact zero_ne_one hh
  exact symbolic_of_fullBox (B := T.B) (π := V.project) T.strip_estimates (zero_le_one.trans T.constant)
    T.future.2.2.2 T.distortion.contracts T.shift V.project_prefixes
    V.project_measurable (V.recode_stable W) hn hb hβ hC h

end Flows.Framework.YoungStructure.Realization
