module

public import Flows.Framework.Criteria.ConversePast

/-! # A pointwise majorant for the symbolic prefix argument -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {ι X Y M : Type*} [MeasurableSpace ι] [MetricSpace X] [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι} (V : T.Realization)
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace
variable (W : V.recode.Realization)
variable {D : Boxes.Data X Y} {C b β r : ℝ} {x z : X}

/-- Majorant on symbolic pasts.
Keep the projected gauge where it controls every second past.
The prefix estimate only needs numerical bounds on this majorant. -/
def pastMajorant (D : Boxes.Data X Y) (C : ℝ) (x z : X) (a : V.retained) : ℝ≥0∞ := by
  classical
  exact if ∀ v : V.retained, magnitude T.B.shift x z (V.project a) (V.project v) ≤
      ENNReal.ofReal C * D.gauge x z (V.project a) then D.gauge x z (V.project a) else ⊤

omit [TopologicalSpace ι] [DiscreteTopology ι] in
/-- Pointwise domination.
The replacement only increases the projected gauge. -/
theorem pastMajorant_ge (D : Boxes.Data X Y) (C : ℝ) (x z : X) (a : V.retained) :
    D.gauge x z (V.project a) ≤ V.pastMajorant D C x z a := by
  unfold pastMajorant
  split
  · exact le_rfl
  exact le_top

/-- Bound for all symbolic pairs.
No regularity of the original gauge in either past is assumed. -/
theorem pastMajorant_bound (D : Boxes.Data X Y) (hC : 0 < C) (x z : X)
    (a v : V.retained) : magnitude V.recode.B.shift x z a v ≤
      ENNReal.ofReal C * V.pastMajorant D C x z a := by
  unfold pastMajorant
  split
  · rename_i h
    exact h v
  rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
  exact le_top

/-- Agreement along a prescribed pair.
The exceptional set in the first past may depend on the two futures. -/
theorem pastMajorant_eq (hu : (univ,univ) ∈ D.boxes)
    (h : Boxes.Pair T.B V.stableMeasure D C b β r x z) :
    ∀ᵐ a ∂W.stableMeasure, V.pastMajorant D C x z a = D.gauge x z (V.project a) := by
  have hg := h.bound _ hu (mem_univ _) (mem_univ _)
  have he : ∀ᵐ y ∂V.stableMeasure, ∀ v : V.retained,
      magnitude T.B.shift x z y (V.project v) ≤ ENNReal.ofReal C * D.gauge x z y := by
    filter_upwards [hg] with y hy
    exact V.all_second_pasts W x z y ((hy (mem_univ _)).mono fun _ hv => hv (mem_univ _))
  rw [← V.recode_stable W] at he
  filter_upwards [ae_of_ae_map V.project_measurable.aemeasurable he] with a ha
  exact ite_eq_left ha

/-- Coherence on every continuation.
At the new pair the majorant agrees almost everywhere with the
projected gauge. At the old pair domination suffices. -/
theorem pastMajorant_along (hu : (univ,univ) ∈ D.boxes)
    (h : Boxes.Follows T.B V.stableMeasure D C b β r x z) :
    AlongPair V.recode.B (V.pastMajorant D C) W.stableMeasure b
      (C*r^(1+2*β)) x z := by
  intro w i
  have he := V.pastMajorant_eq W hu (h (w ++ [i]))
  rw [T.B.back_append,T.B.back_append] at he
  have ha := h.full hu w i
  rw [← V.recode_stable W] at ha
  filter_upwards [he,ae_of_ae_map V.project_measurable.aemeasurable ha] with a ha' hb
  filter_upwards [ae_of_ae_map V.project_measurable.aemeasurable hb] with v hv
  change V.pastMajorant D C (T.B.inverse i (T.B.back w x)) (T.B.inverse i (T.B.back w z)) a ≤ _
  rw [ha']
  exact hv.trans (add_le_add
    (mul_le_mul_right (V.pastMajorant_ge D C (T.B.back w x) (T.B.back w z) v) _) le_rfl)

end
end Flows.Framework.YoungStructure.Realization
