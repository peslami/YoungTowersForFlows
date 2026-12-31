module

public import Flows.Framework.Cancellation.EntryShifts
public import Flows.Framework.Displacement.BoxIteration

/-! # Full sets for a pair of futures followed backwards -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}

/-- Exchange with the old past fixed.
Interchange the two integrations in the change-of-past
inequality before choosing the common replacement. -/
theorem exchange_order (hg : Geometry T.ν V.stableMeasure Z W C α r D)
    (h : Pair T.B V.stableMeasure D C b β r x z)
    {P : Set X × Set Y} (hp : P ∈ D.boxes) (hx : x ∈ P.1) (hz : z ∈ P.1) (i : ι) :
    ∀ᵐ u ∂V.stableMeasure, ∀ᵐ s ∂V.stableMeasure,
      T.B.stable i s ∈ P.2 → u ∈ P.2 →
      D.gauge (T.B.inverse i x) (T.B.inverse i z) s ≤
        ENNReal.ofReal b * D.gauge x z u + ENNReal.ofReal (C * r ^ (1 + 2*β)) := by
  let _ : IsFiniteMeasure V.stableMeasure :=
    ⟨by rw [V.stable_mass]; exact ENNReal.one_lt_top⟩
  apply (Measure.ae_ae_comm (p := fun s u =>
    T.B.stable i s ∈ P.2 → u ∈ P.2 →
    D.gauge (T.B.inverse i x) (T.B.inverse i z) s ≤
      ENNReal.ofReal b * D.gauge x z u + ENNReal.ofReal (C * r ^ (1 + 2*β))) ?_).mp
  · filter_upwards [h.change i P hp hx hz] with s hs
    by_cases he : T.B.stable i s ∈ P.2
    · exact (hs he).mono fun _ hu _ => hu
    exact Eventually.of_forall fun _ ht => (he ht).elim
  have hm := (hg.measurable P hp).2
  have hw (a c : X) : Measurable (D.gauge a c) :=
    hg.gauge.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  exact MeasurableSet.imp (hm.preimage ((T.stable i).comp measurable_fst))
    (MeasurableSet.imp (hm.preimage measurable_snd)
      (measurableSet_le ((hw _ _).comp measurable_fst)
        ((measurable_const.mul ((hw _ _).comp measurable_snd)).add measurable_const)))

/-- Admissible past for a pair.
For the current past record the strip, separation and
displacement estimates. In a common box the new past is
integrated after the current past has been fixed. -/
structure PairPast (D : Boxes.Data X Y) (C b β r : ℝ) (x z : X) (y : ℕ → ι) : Prop where
  good : y ∈ V.good
  strip : D.gauge (T.B.inverse (y 0) x) (T.B.inverse (y 0) z) (V.π (tail y)) ≤
    ENNReal.ofReal b * D.gauge x z (V.π y) + ENNReal.ofReal (C * r ^ (1 + 2*β))
  separation : D.gauge x z (V.π y) ≤ ENNReal.ofReal (r ^ (1 - 2*β)) →
    (∃ P ∈ D.boxes, (x,V.π y) ∈ P.1 ×ˢ P.2 ∧ (z,V.π y) ∈ P.1 ×ˢ P.2) ∨
    ((x,V.π y) ∉ D.covered ∧ (z,V.π y) ∉ D.covered) ∨
      (x,V.π y) ∈ D.bad ∨ (z,V.π y) ∈ D.bad
  change : ∀ P ∈ D.boxes, x ∈ P.1 → z ∈ P.1 → V.π y ∈ P.2 →
    ∀ᵐ v ∂V.E.m.snd, V.π v ∈ P.2 →
      magnitude T.B.shift x z (V.π y) (V.π v) ≤ ENNReal.ofReal C * D.gauge x z (V.π y) ∧
      D.gauge (T.B.inverse (v 0) x) (T.B.inverse (v 0) z) (V.π (tail v)) ≤
        ENNReal.ofReal b * D.gauge x z (V.π y) + ENNReal.ofReal (C * r ^ (1 + 2*β))

/-- Full set for one pair.
Use the invariant marginal of the symbolic past both before
and after removing its first symbol. -/
theorem pairPast_ae (hg : Geometry T.ν V.stableMeasure Z W C α r D)
    (h : Pair T.B V.stableMeasure D C b β r x z) :
    ∀ᵐ y ∂V.E.m.snd, V.PairPast D C b β r x z y := by
  let _ := T.countable
  have hp : MeasurePreserving V.π V.E.m.snd V.stableMeasure := ⟨V.measurable,rfl⟩
  have ht := (hp.comp V.E.shift).quasiMeasurePreserving
  have hs := ht.ae (ae_all_iff.mpr h.strip)
  have hc : ∀ᵐ y ∂V.E.m.snd, ∀ P ∈ D.boxes, x ∈ P.1 → z ∈ P.1 → V.π y ∈ P.2 →
      ∀ᵐ v ∂V.E.m.snd, V.π v ∈ P.2 →
        magnitude T.B.shift x z (V.π y) (V.π v) ≤ ENNReal.ofReal C * D.gauge x z (V.π y) ∧
        D.gauge (T.B.inverse (v 0) x) (T.B.inverse (v 0) z) (V.π (tail v)) ≤
          ENNReal.ofReal b * D.gauge x z (V.π y) + ENNReal.ofReal (C * r ^ (1 + 2*β)) := by
    apply (ae_ball_iff hg.countable).mpr
    intro P hP
    by_cases ha : x ∈ P.1 ∧ z ∈ P.1
    · have he := ae_all_iff.mpr (fun i => V.exchange_order hg h hP ha.1 ha.2 i)
      filter_upwards [hp.quasiMeasurePreserving.ae (h.bound P hP ha.1 ha.2),
        hp.quasiMeasurePreserving.ae he] with y hy hy'
      intro _ _ hu
      filter_upwards [hp.quasiMeasurePreserving.ae (hy hu),
        ht.ae (ae_all_iff.mpr hy'),V.full] with v hv hv' hv''
      intro hw
      exact ⟨hv hw,hv' (v 0) (by rw [V.code v hv''] at hw; exact hw) hu⟩
    exact Eventually.of_forall fun _ hx hz => (ha ⟨hx,hz⟩).elim
  filter_upwards [V.full,hs,hp.quasiMeasurePreserving.ae h.separation,hc] with y hy hy' hz hc'
  refine ⟨hy,?_,hz,hc'⟩
  rw [V.code y hy]
  exact hy' (y 0)

end
end Flows.Framework.YoungStructure.Realization
