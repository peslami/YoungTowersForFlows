module

public import Flows.Framework.Criteria.SignedBlockBounds
public import Flows.Framework.Criteria.ContactMixing

/-! # Distance boxes for all sufficiently long signed blocks -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Contact
open Tower Past Boxes
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} {D : BlockData ψ X Y ι} {k n : ℕ}
    {hk : 0 < k} {L : D.Bounds k} (V : (D.group hk L).Realization)

/-- A common stable marginal.
Both block decoders take subsequences of the same convergent
sequence of prefixes. Neither block length must divide the other. -/
theorem grouped_stable {hn : 0 < n} {R : D.Bounds n} (W : (D.group hn R).Realization) :
    W.stableMeasure = V.stableMeasure := by
  let _ := D.countable
  let _ := D.symbols
  let _ : Nonempty ι := ⟨D.E.label (Classical.choose
    (nonempty_of_measure_ne_zero (D.mass.trans_ne one_ne_zero)))⟩
  let _ : IsFiniteMeasure D.ν := ⟨D.mass.trans_lt ENNReal.one_lt_top⟩
  have hp := D.E.blocks_past V.E hk
  have hq := D.E.blocks_past W.E hn
  unfold YoungStructure.Realization.stableMeasure
  rw [← hq.map_eq,← hp.map_eq,Measure.map_map W.measurable hq.measurable,
    Measure.map_map V.measurable hp.measurable]
  apply Measure.map_congr
  filter_upwards [D.coding,hp.quasiMeasurePreserving.ae V.full,
    hq.quasiMeasurePreserving.ae W.full] with u hu hv hw
  obtain ⟨z,hz⟩ := hu
  have he : V.π (blocks k u) = z := tendsto_nhds_unique (V.limit _ hv D.start)
    (NaturalExtension.blocks_limit hk hz D.F)
  exact (tendsto_nhds_unique (W.limit _ hw D.start)
    (NaturalExtension.blocks_limit hn hz D.F)).trans he.symm

/-- Proposition 4.5 (Distance boxes with signed one-step times).
One block with positive clocks and time estimates suffices for
all large lengths. The scale hypotheses refer to the stable
measure of that first block. -/
theorem signed_blocks {d : X → X → Y → ℝ} {C c α β K lam : ℝ}
    (h : Scales D.B.shift D.ν V.stableMeasure d C c α β) (hc : Contracts D.B d K lam) :
    ∀ᶠ n : ℕ in atTop, ∃ hn : 0 < n, ∃ R : D.Bounds n,
      ∀ W : (D.group hn R).Realization,
      Conditions (D.group hn R).B (D.group hn R).F D.ν W.stableMeasure univ
        (Visits.fullFamily (D.group hn R).F D.mass) (2*C) c 1 (1/2) β α := by
  let _ : IsFiniteMeasure V.stableMeasure := ⟨V.stable_mass.trans_lt ENNReal.one_lt_top⟩
  filter_upwards [h.blocks D.F D.mass D.shift hc,D.eventually_bounds L] with n hn he
  obtain ⟨R⟩ := he
  refine ⟨hn.1,R,fun W => ?_⟩
  rw [grouped_stable V W]
  exact hn.2

end Flows.Framework.Contact
