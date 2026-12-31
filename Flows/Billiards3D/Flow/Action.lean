import Flows.Billiards3D.Flow.TimeReverse

/-! # Action -/

open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Motion

variable {T : Table} {x y : E3 × E3} {s t : ℝ}

/-- Extend positive motion by time reversal. -/
def act (T : Table) (t : ℝ) (x : E3 × E3) :=
  if 0 ≤ t then T.flow t x else rev T (T.flow (-t) (rev T x))

/-- Agreement on the entire positive half line. -/
theorem positive (T : Table) (ht : 0 ≤ t) (x : E3 × E3) : act T t x = T.flow t x :=
  ite_eq_left ht

/-- Invariance on the outgoing phase space. -/
theorem maps (hx : x ∈ T.Omega) (t : ℝ) : act T t x ∈ T.Omega := by
  unfold act
  split_ifs with h
  · exact flow_mem_Omega hx h
  · exact rev_mem (flow_mem_Omega (rev_mem hx) (by linarith))

/-- Reversal recovers the preimage. -/
theorem cancel (hT : T.FiniteHorizon) (ht : 0 ≤ t)
    (hx : x ∈ T.Omega) (hy : y ∈ T.Omega) (he : T.flow t x = T.flow t y) : x = y := by
  have h := reverse_flow hT hx ht
  rw [he, reverse_flow hT hy ht] at h
  rw [← rev_rev hx, ← h, rev_rev hy]

/-- Advance sufficiently far to express a signed displacement
by positive time on the initial orbit. -/
theorem later (hT : T.FiniteHorizon) (hx : x ∈ T.Omega)
    (hs : 0 ≤ s) (ht : 0 ≤ t + s) :
    T.flow s (act T t x) = T.flow (t+s) x := by
  unfold act
  split_ifs with h
  · exact (flow_add_of_finiteHorizon hT hx.2.1 h hs).symm
  have hn : 0 ≤ -t := by linarith
  have hy := rev_mem (flow_mem_Omega (rev_mem hx) hn)
  have hsum := flow_add_of_finiteHorizon hT hy.2.1 hn ht
  rw [show -t + (t + s) = s by ring, reverse_flow hT (rev_mem hx) hn, rev_rev hx] at hsum
  exact hsum

/-- The group law for arbitrary signed times on one
invariant domain, with the outgoing value at every collision. -/
theorem add (hT : T.FiniteHorizon) (hx : x ∈ T.Omega) (s t : ℝ) :
    act T s (act T t x) = act T (s+t) x := by
  let r := |s| + |t|
  have hr : 0 ≤ r := by unfold r; positivity
  have hs : 0 ≤ s + r := by unfold r; linarith [neg_le_abs s,abs_nonneg t]
  have hst : 0 ≤ s + t + r := by unfold r; linarith [neg_le_abs s,neg_le_abs t]
  apply cancel hT hr (maps (maps hx _) _) (maps hx _)
  rw [later hT (maps hx t) hr hs, later hT hx hs (show 0 ≤ t + (s + r) by linarith),
    later hT hx hr hst, show t + (s + r) = s + t + r by ring]

end Flows.Billiards3D.Motion
