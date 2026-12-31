import Flows.Billiards3D.Rotation.SweepDiameter

/-! # Signed flight in a tube disjoint from the obstacles -/

open Billiard3D MeasureTheory Set Metric
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
open Motion

variable {T : Table} {q p : E3} {δ s t : ℝ}

/-- An open clearance throughout the signed flight. -/
def ClearSegment (T : Table) (q p : E3) (δ : ℝ) :=
  ∀ t : ℝ, |t| ≤ δ → ∀ i v, T.radius i < ‖q+t • p-T.ctr i v‖

/-- Every point of the segment avoids the closed scatterers. -/
theorem ClearSegment.free (hc : ClearSegment T q p δ) (ht : |t| ≤ δ) : q+t • p ∉ T.scatterers := by
  intro h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨v,hv⟩ := mem_iUnion.mp hi
  have he := mem_closedBall.mp hv
  rw [dist_eq_norm] at he
  exact (hc t ht i v).not_ge he

/-- Forward motion between arbitrary points of the segment. -/
theorem ClearSegment.forward (hc : ClearSegment T q p δ) (hT : T.FiniteHorizon) (hp : ‖p‖ = 1)
    (hs : |s| ≤ δ) (ht : |t| ≤ δ) (hle : s ≤ t) :
    (flow hT).act (t-s) (Motion.project hT (q+s • p,p)) = Motion.project hT (q+t • p,p) := by
  have hx : (q+s • p,p) ∈ T.Omega :=
    ⟨fun h => hc.free hs (interior_subset h),hp,fun i v he => ((hc s hs i v).ne he.symm).elim⟩
  have hn : ¬T.ColBy (q+s • p,p) (t-s) := by
    rw [Table.not_colBy_iff]
    intro i v u hu
    by_contra! h
    have hs' := (abs_le.mp hs).1
    have ht' := (abs_le.mp ht).2
    have he := hc (s+u) (abs_le.mpr ⟨hs'.trans (le_add_of_nonneg_right hu.1.le),
      by linarith⟩) i v
    rw [add_smul,← add_assoc] at he
    exact he.ne hu.2.1.symm
  rw [flow_lift hT _ hx,Motion.positive T (sub_nonneg.mpr hle),Table.flow_eq_flow0 hn]
  exact congrArg (Motion.project hT) (Prod.ext (show q+s • p+(t-s) • p = q+t • p by module) rfl)

/-- Negative offset before observation at arbitrary time. -/
theorem ClearSegment.observe (hc : ClearSegment T q p δ) (hT : T.FiniteHorizon) (hp : ‖p‖ = 1)
    (hs : |s| ≤ δ) (t : ℝ) :
    (flow hT).act t (Motion.project hT (q-s • p,p)) =
      (flow hT).act (t-s) (Motion.project hT (q,p)) := by
  have hz : |(0:ℝ)| ≤ δ := by rw [abs_zero]; exact (abs_nonneg s).trans hs
  have hn : |-s| ≤ δ := by rwa [abs_neg]
  rcases le_total 0 (-s) with h|h
  · have he := hc.forward hT hp hz hn h
    rw [sub_zero,zero_smul,add_zero,neg_smul,← sub_eq_add_neg] at he
    rw [← he,← (flow hT).add,sub_eq_add_neg]
  · have he := hc.forward hT hp hn hz h
    rw [zero_sub,neg_neg,zero_smul,add_zero,neg_smul,← sub_eq_add_neg] at he
    rw [← he,← (flow hT).add,sub_add_cancel]

end Flows.Billiards3D.Front.Rotation
