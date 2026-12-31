import Flows.Billiards3D.Visits.VisitElapsed
import Flows.Billiards3D.Geometry.Reverse
import Flows.Billiards3D.Exchange.Metric
import Flows.Billiards3D.Flow.FlowVolume

/-! # Negative flight times read from an unstable origin -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
open Motion

variable {T : Table} {w u : Orbit T} {a b s t : ℝ}

/-- Past collision times in the observation variable.
For a reading at time s-t+a the collision numbered -n occurs at s given below. -/
def pastClock (w : Orbit T) (a t : ℝ) (n : ℕ) :=
  t - a - offset T - w.rev.elapsed n

/-- Past clock zero. -/
theorem pastClock_zero (w : Orbit T) (a t : ℝ) :
    w.pastClock a t 0 = t-a-offset T := by simp [pastClock,elapsed]

/-- Past clock succ. -/
theorem pastClock_succ (w : Orbit T) (a t : ℝ) (i : ℕ) :
    w.pastClock a t (i+1) = w.pastClock a t i - w.length (-(i:ℤ)-1) := by
  simp only [pastClock,elapsed_succ,length_rev,← sub_sub]

/-- The signed difference of past collision times. -/
theorem pastClock_sub (h : Summable (fun i : ℕ => diff w u (-(i:ℤ)-1)))
    (he : b-a = Section.backward w u 0) (t : ℝ) (n : ℕ) :
    u.pastClock b t n - w.pastClock a t n = -Section.backward w u n := by
  have hs := h.sum_add_tsum_nat_add n
  simp only [Section.backward,Nat.cast_zero,neg_zero,zero_sub,neg_neg] at he ⊢
  simp only [diff,Nat.cast_add,neg_add_rev,← sub_eq_add_neg,
    Finset.sum_sub_distrib] at hs
  unfold pastClock
  simp only [elapsed,length_rev,diff] at he ⊢
  linarith only [he,hs]

/-- A bounded list covers the unit interval.
The bound on the count can depend on the chosen origin and the observation time. -/
theorem pastClock_index (w : Orbit T) (d : Control T) (ha : a ≤ -offset T) (ht : 1 ≤ t) :
    ∃ N : ℕ, ∀ s ∈ Ioo (0:ℝ) 1, ∃ i < N,
      s ∈ Ico (w.pastClock a t (i+1)) (w.pastClock a t i) := by
  have hd := d.gap.1
  obtain ⟨N,hN⟩ := exists_nat_gt ((t-a-offset T)/d.δ)
  rw [div_lt_iff₀ hd] at hN
  refine ⟨N,?_⟩
  intro s hs
  have hl : w.pastClock a t N ≤ s := by
    unfold pastClock
    linarith only [(w.rev.elapsed_bounds d N).1,hN,hs.1]
  have h : ∃ n : ℕ, w.pastClock a t n ≤ s := ⟨N,hl⟩
  have hn := Nat.find_spec h
  have hu := Nat.find_min' h hl
  generalize he : Nat.find h = k at hn hu
  cases k with
  | zero => rw [pastClock_zero] at hn; linarith only [hn,hs.2,ht,ha]
  | succ i => exact ⟨i,by omega,hn,lt_of_not_ge (Nat.find_min h (by omega))⟩

/-- At past. -/
theorem at_past (w : Orbit T) (hT : T.FiniteHorizon) (n : ℕ) :
    evolve hT (-offset T-w.rev.elapsed n) (w.point (periodic hT) 0) =
      project hT (w.col (-(n:ℤ))) := by
  have hm (i : ℤ) := Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing i))
  induction n with
  | zero =>
    have hf : w.point (periodic hT) 0 = evolve hT (offset T) (project hT (w.col 0)) :=
      (evolve_nonneg hT (physical_omega (hm 0)) (offset_pos hT).le).symm
    rw [hf,evolve_add hT _ _ (project_mem hT (hm 0))]
    simp [elapsed,evolve_zero]
  | succ n ih =>
    let i := -(n:ℤ)-1
    have hh : evolve hT (w.length i) (project hT (w.col i)) = project hT (w.col (-(n:ℤ))) := by
      rw [evolve_nonneg hT (physical_omega (hm i)) (w.length_pos i).le,
        length,Motion.at_first (w.hit i),w.step,show i+1 = -(n:ℤ) by unfold i; ring]
    have h₁ : w.point (periodic hT) 0 ∈ domain T := project_mem hT
      (Table.flow_mem_Omega (hm 0) (offset_pos hT).le)
    rw [elapsed_succ,length_rev,Nat.cast_succ,neg_add_rev,show -(1:ℤ)+ -↑n = i by unfold i; ring,
      show -offset T-(w.rev.elapsed n+w.length i) = -w.length i+(-offset T-w.rev.elapsed n) by ring,
      ← evolve_add hT _ _ h₁,ih,← hh,evolve_add hT _ _ (project_mem hT (hm i)),
      neg_add_cancel,evolve_zero]

/-- Reading the outgoing flight at negative time. -/
theorem past_read (w : Orbit T) (hT : T.FiniteHorizon) {i : ℕ}
    (hs : s ∈ Ico (w.pastClock a t (i+1)) (w.pastClock a t i)) :
    let r := s-w.pastClock a t (i+1)
    let j := -(↑(i+1:ℕ):ℤ)
    0 ≤ r ∧ r < w.length j ∧
    evolve hT (s-t+a) (w.point (periodic hT) 0) = project hT (flow0 r (w.col j)) := by
  intro r j
  have hr : 0 ≤ r := sub_nonneg.mpr hs.1
  have hh : r < w.length j := by
    unfold r j
    rw [pastClock_succ,Nat.cast_succ,show -(↑i+1:ℤ) = -↑i-1 by ring]
    linarith only [hs.2]
  have hm (k : ℤ) := Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing k))
  have h₁ : w.point (periodic hT) 0 ∈ domain T := project_mem hT
    (Table.flow_mem_Omega (hm 0) (offset_pos hT).le)
  refine ⟨hr,hh,?_⟩
  rw [show s-t+a = r+(-offset T-w.rev.elapsed (i+1)) by unfold r pastClock; ring,
    ← evolve_add hT _ _ h₁,at_past,evolve_nonneg hT (physical_omega (hm j)) hr,
    Table.flow_eq_flow0 (fun h => hh.not_ge h.2)]

end Flows.Billiards3D.Section.Orbit
