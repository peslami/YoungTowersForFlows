module

public import Flows.Framework.Cancellation.DominatedMean

/-! # Pulling the geometric boxes back to symbolic pasts -/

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

/-- Symbolic boxes.
Take inverse images only in the past coordinate, retaining
the given gauge and exceptional set under the same projection. -/
def symbolicBoxes (D : Boxes.Data X Y) : Boxes.Data X (ℕ → ι) where
  boxes := (fun P : Set X × Set Y => (P.1,V.π ⁻¹' P.2)) '' D.boxes
  gauge x z y := D.gauge x z (V.π y)
  bad := Prod.map id V.π ⁻¹' D.bad

/-- Covered points.
The union of the symbolic boxes is exactly the inverse image
of the geometric union. -/
theorem symbolic_covered (D : Boxes.Data X Y) :
    (V.symbolicBoxes D).covered = Prod.map id V.π ⁻¹' D.covered := by
  ext p
  constructor
  · intro h
    obtain ⟨Q,hQ,hp⟩ := mem_iUnion₂.mp h
    obtain ⟨P,hP,rfl⟩ := hQ
    exact mem_iUnion₂.mpr ⟨P,hP,hp⟩
  intro h
  obtain ⟨P,hP,hp⟩ := mem_iUnion₂.mp h
  exact mem_iUnion₂.mpr ⟨(P.1,V.π ⁻¹' P.2),⟨P,hP,rfl⟩,hp⟩

/-- Weighted inverse images.
The upper bound holds for arbitrary sets, so no additional
measurability of the exceptional set is needed. -/
theorem symbolic_preimage (ν : Measure X) (S : Set (X × Y)) :
    (ν.prod V.E.m.snd) (Prod.map id V.π ⁻¹' S) ≤ (ν.prod V.stableMeasure) S := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have he := Measure.map_prod_map ν V.E.m.snd measurable_id V.measurable
  rw [Measure.map_id] at he
  unfold stableMeasure
  rw [he]
  exact Measure.le_map_apply (measurable_id.prodMap V.measurable).aemeasurable _

/-- Geometry of symbolic boxes.
The same constants and visit weights work on the extension. -/
theorem symbolic_geometry (hg : Geometry T.ν V.stableMeasure Z W C α r D) :
    Geometry T.ν V.E.m.snd Z W C α r (V.symbolicBoxes D) := by
  refine ⟨hg.countable.image _,?_,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨P,hP,rfl⟩
    exact ⟨(hg.measurable P hP).1,(hg.measurable P hP).2.preimage V.measurable⟩
  · rintro _ ⟨P,hP,rfl⟩
    have hh := (hg.positive P hP).2
    rw [stableMeasure,Measure.map_apply V.measurable (hg.measurable P hP).2] at hh
    exact ⟨(hg.positive P hP).1,hh⟩
  · rintro _ ⟨P,hP,rfl⟩ _ ⟨Q,hQ,rfl⟩ hn
    have he : P ≠ Q := by rintro rfl; exact hn rfl
    exact Set.disjoint_left.mpr fun p hp hq =>
      Set.disjoint_left.mp (hg.disjoint hP hQ he)
        (show (p.1,V.π p.2) ∈ P.1 ×ˢ P.2 from hp) hq
  · exact hg.gauge.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (V.measurable.comp (measurable_snd.comp measurable_snd))))
  · intro w hw
    rw [V.symbolic_covered]
    exact (V.symbolic_preimage _ ((Z ×ˢ univ) \ D.covered)).trans (hg.uncovered w hw)
  · exact fun w hw => (V.symbolic_preimage _ D.bad).trans (hg.exceptional w hw)

end
end Flows.Framework.YoungStructure.Realization
