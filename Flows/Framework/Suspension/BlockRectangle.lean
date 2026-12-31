module

public import Flows.Framework.Towers.IterateMeasure
public import Flows.Framework.Suspension.RectangleExtension

/-! # The rectangle under grouped coding

The grouped decoder and the original decoder agree after regrouping
the symbols. Projecting the grouped realization therefore recovers
the original measure on the product of the two coordinates.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace ι] {ψ : BorelFlow M}
namespace BlockData
variable {D : BlockData ψ X Y ι} {R : X × Y → X × Y} {ν : Measure Y}
    {m : Measure (X × Y)} {H : X × Y → ℝ}
    (h : RectangleLaw D.B D.F D.A R D.ν ν m H)
    {k : ℕ} {hk : 0 < k} {d : D.Bounds k} (V : (D.group hk d).Realization)
include h

/-- Grouped coding measure. This identifies the
joint measure, so it also identifies each coordinate marginal. -/
theorem rectangle_projection :
    MeasurePreserving (fun p => (p.1,V.π p.2)) V.E.m m := by
  let _ := D.countable
  let _ := D.symbols
  obtain ⟨x,_⟩ := nonempty_of_measure_ne_zero (D.mass.trans_ne one_ne_zero)
  let _ : Nonempty ι := ⟨D.E.label x⟩
  let _ : IsFiniteMeasure D.ν := ⟨by rw [D.mass]; exact ENNReal.one_lt_top⟩
  have hc : StableContraction D.B D.lam :=
    ⟨D.distortion.factor.le,D.distortion.strict,D.past.2.2.2,D.contract⟩
  obtain ⟨π,hπ,hl,hp,_⟩ := h.coding D.future D.past D.mass D.E hc D.start
  have he := D.E.decoder_blocks V.E hk (π := π) (ρ := V.π) (y := D.start)
    (hl.mono fun _ hu => hu _) (V.full.mono fun u hu => V.limit u hu _)
  have hb := D.E.blocks_joint V.E hk
  have hm : Measurable (fun p : X × (ℕ → Fin k → ι) => (p.1,V.π p.2)) :=
    measurable_fst.prodMk (V.measurable.comp measurable_snd)
  refine ⟨hm,?_⟩
  rw [← hb.map_eq,Measure.map_map hm hb.measurable]
  exact (hp.congr (hm.comp hb.measurable) (he.mono fun _ e => Prod.ext rfl e.symm)).map_eq

/-- One-step orbit relation. Use the simultaneous
branch identities only on the covered set of full measure. -/
theorem rectangle_step :
    ∀ᵐ p ∂m, ψ.act (D.B.timeS p.1) (D.b p) = D.b (R p) := by
  let _ := D.countable
  filter_upwards [h.fst.quasiMeasurePreserving.ae h.cover,ae_all_iff.mpr h.branch] with p hp he
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  rw [he i hi]
  exact D.returnS i _ hi _

include d in
/-- Positive grouped time. All block departures
are defined almost everywhere for the future marginal. -/
theorem rectangle_positive :
    ∀ᵐ p ∂m, 0 < elapsed D.F D.B.timeS k p.1 :=
  h.fst.quasiMeasurePreserving.ae ((D.strips.block_cover k).mono fun x hx =>
    d.positive.trans_le (d.lower x hx))

end BlockData
end Flows.Framework
