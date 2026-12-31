module

public import Flows.Anosov.Orientation.OrientationSheets
public import Flows.Anosov.Orientation.OrientationBounds

/-! # Finite labels on a double cover -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Double.Section
open Flow
variable {M N : Type} [MetricSpace M] [MetricSpace N] [MeasurableSpace M]
    [MeasurableSpace N] [BorelSpace M] [BorelSpace N] {p : Double M N}
    (s : p.Section)

open Classical in
/-- Sheet label.
Distinguish the two points of the fiber using the chosen section. -/
def mark (x : N) : Bool := if x = s.pick (p.proj x) then true else false

/-- Measurability of the sheet label.
Test equality with the measurable section. -/
theorem measurable_mark [CompactSpace N] : Measurable s.mark := by
  classical
  exact Measurable.ite
    (measurableSet_eq_fun measurable_id (s.regular.comp p.cont.measurable))
      measurable_const measurable_const

omit [BorelSpace M] [BorelSpace N] in
/-- First point of the fiber.
Recover the selected point from the first label. -/
theorem pick_of_true (x : N) (h : s.mark x = true) : s.pick (p.proj x) = x := by
  simpa [mark,eq_comm] using h

omit [BorelSpace M] [BorelSpace N] in
/-- Other point of the fiber.
Apply the exchange map to the selected point. -/
theorem pick_of_false (x : N) (h : s.mark x = false) : p.twin (s.pick (p.proj x)) = x := by
  have hh : x ≠ s.pick (p.proj x) := by simpa [mark] using h
  exact (((p.fiber _ _).mp (s.right (p.proj x)).symm).resolve_left hh).symm

variable [ChartedSpace Space N] (B : Flow N) (q : Partition N)

/-- Record on a sheet.
Record the current partition symbol and the next sheet label. -/
def record (x : N) := (q.code x,s.mark (B.act 1 x))

/-- Measurability of the record.
Combine the two measurable components. -/
theorem regular_record : Measurable (s.record B q) := by
  let := B.compact
  exact q.measurable.prodMk (s.measurable_mark.comp (B.spatial 1).continuous.measurable)

/-- Partition of the base.
Encode the two records over each base point by a finite label. -/
def code : Partition M where
  k := Fintype.card ((Fin q.k × Bool) × (Fin q.k × Bool))
  code x := Fintype.equivFin _ (s.record B q (s.pick x),s.record B q (p.twin (s.pick x)))
  measurable := (measurable_of_finite _).comp (((s.regular_record B q).comp s.regular).prodMk
    ((s.regular_record B q).comp (p.flip.measurable.comp s.regular)))

/-- One-step decoding.
Use the initial sheet and the code to determine the symbol and the next sheet. -/
theorem read {x y : N} (he : s.mark x = s.mark y)
    (hh : (s.code B q).code (p.proj x) = (s.code B q).code (p.proj y)) :
    q.code x = q.code y ∧ s.mark (B.act 1 x) = s.mark (B.act 1 y) := by
  have h : s.record B q x = s.record B q y := by
    have ht := (Fintype.equivFin ((Fin q.k × Bool) × (Fin q.k × Bool))).injective hh
    by_cases hm : s.mark y = false
    · have hv := congrArg Prod.snd ht
      simp only [s.pick_of_false x (he.trans hm),s.pick_of_false y hm] at hv
      exact hv
    have hm : s.mark y = true := by simpa using hm
    have hv := congrArg Prod.fst ht
    simp only [s.pick_of_true x (he.trans hm),s.pick_of_true y hm] at hv
    exact hv
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

end Flows.Anosov.Double.Section
