import Flows.Billiards3D.Exchange.Canonical
import Flows.Billiards3D.Exchange.Back
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # VisitAtoms -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter
open scoped ENNReal Pointwise
noncomputable section
namespace Flows.Billiards3D.Section
open Motion

/-- A singleton direction sweeps out a subset of a line
in the radial representation of spherical area. -/
theorem area_point (p : E3) : area {p} = 0 := by
  have hp : Submodule.span ℝ ({p} : Set E3) ≠ ⊤ := by
    intro h
    have hd := finrank_span_le_card (R := ℝ) ({p} : Set E3)
    rw [h] at hd
    simp at hd
  rw [area,Measure.map_apply measurable_subtype_coe (measurableSet_singleton _),
    Measure.toSphere_apply' _ (measurable_subtype_coe (measurableSet_singleton _))]
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (Measure.addHaar_submodule volume _ hp))
  rintro _ ⟨r,_,_,⟨x,hx,rfl⟩,rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

/-- The normalized outgoing measure assigns zero mass
to each single state. -/
theorem mu_point (T : Table) (p : E3 × E3) : T.mu {p} = 0 := by
  rw [Table.mu,smul_apply,cellMeasure,Measure.sum_apply _ (measurableSet_singleton _)]
  have h (i : Fin T.k) : T.outO (i,0) {p} = 0 := by
    apply withDensity_absolutelyContinuous
    refine measure_mono_null (t := (univ : Set E3) ×ˢ ({p.2} : Set E3)) ?_ ?_
    · exact singleton_subset_iff.mpr ⟨mem_univ _,rfl⟩
    rw [Measure.prod_prod,area_point,mul_zero]
  simp [h]

/-- The lifted preimage of a regular section point
uses only countably many lattice translates. -/
theorem flat_point {T : Table} (hT : T.FiniteHorizon) (u : Orbit T) :
    flat (periodic hT) {u.point (periodic hT) 0} = 0 := by
  rw [flat_apply hT (measurableSet_singleton _)]
  let B := ⋃ a : Fin 3 → ℤ, {(u.translate a).col 0}
  have hb : T.mu B = 0 := measure_iUnion_null fun _ => mu_point _ _
  refine le_zero_iff.mp ((measure_mono_ae (t := B) ?_).trans hb.le)
  filter_upwards [ae_orbit hT] with x hx h
  obtain ⟨w,rfl⟩ := hx
  change readPoint hT (w.col 0) = u.point (periodic hT) 0 at h
  rw [read_orbit] at h
  obtain ⟨a,ha⟩ := Orbit.lift_unique hT h.symm
  exact mem_iUnion.mpr ⟨a,congrFun ha.symm 0⟩

end Flows.Billiards3D.Section
