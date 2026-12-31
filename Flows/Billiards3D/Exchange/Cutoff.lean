import Flows.Billiards3D.Flow.Phase
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Cutoff -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table}

open Motion

namespace Cutoff
open Classical
variable {Y : Type*} [MetricSpace Y] {A : Set Y} {r : ℝ}

/-- Linear cutoff at distance r from a subset, including the empty set. -/
def ramp (A : Set Y) (r : ℝ) (x : Y) : ℝ :=
  if A.Nonempty then max 0 (1 - Metric.infDist x A / r) else 0

/-- Bounds on the cutoff and its nonzero set. -/
theorem bounds (hr : 0 < r) (x : Y) :
    ramp A r x ∈ Icc (0 : ℝ) 1 ∧ (x ∈ A → ramp A r x = 1) ∧
    (ramp A r x ≠ 0 → ∃ y ∈ A, dist x y < r) := by
  unfold ramp
  split
  next h =>
    refine ⟨⟨le_max_left _ _, max_le zero_le_one (sub_le_self _
      (div_nonneg Metric.infDist_nonneg hr.le))⟩, fun hx => ?_, fun hn => ?_⟩
    · simp [Metric.infDist_zero_of_mem hx]
    apply (Metric.infDist_lt_iff h).mp
    by_contra! he
    exact hn (max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr he)))
  next h => exact ⟨⟨le_rfl,zero_le_one⟩, fun hx => (h ⟨x,hx⟩).elim, fun hn => (hn rfl).elim⟩

/-- The Lipschitz constant is independent of the subset. -/
theorem lip (hr : 0 < r) (A : Set Y) (x y : Y) :
    |ramp A r x - ramp A r y| ≤ r⁻¹ * dist x y := by
  have hd := dist_nonneg (x := x) (y := y)
  unfold ramp
  split
  · apply abs_sub_le_iff.mpr
    have aux (a b : Y) : max 0 (1 - Metric.infDist a A / r) -
        max 0 (1 - Metric.infDist b A / r) ≤ r⁻¹ * dist a b := by
      rw [sub_le_iff_le_add]
      refine max_le (add_nonneg (by positivity) (le_max_left _ _)) ?_
      refine le_trans ?_ (add_le_add_right (le_max_right _ _) _)
      rw [← div_eq_inv_mul]
      have hh := div_le_div_of_nonneg_right
        (Metric.infDist_le_infDist_add_dist (x := b) (y := a) (s := A)) hr.le
      rw [dist_comm b a, add_div] at hh
      linarith
    exact ⟨aux x y, by rw [dist_comm]; exact aux y x⟩
  · rw [sub_self,abs_zero]; positivity

/-- A quotient ball lifts into the union of translated balls. -/
theorem near (hT : T.FiniteHorizon) {x y : E3 × E3}
    (hx : x ∈ physical T) (hy : y ∈ physical T)
    (h : dist (project hT x) (project hT y) < r) :
    ∃ v, dist x (tshift v y) < r := by
  rw [project_dist hT x hx y hy] at h
  by_contra! h'
  exact h.not_ge (le_ciInf h')

end Cutoff
end Flows.Billiards3D.Section
