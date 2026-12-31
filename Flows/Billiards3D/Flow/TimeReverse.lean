import Billiard3D.Setting.SingularMeasure

/-! # Two-sided motion at the level of the lift.
Reverse a point at a collision by reversing the incoming velocity.
Tangencies have unchanged velocity on the forward flight -/

noncomputable section
open Billiard3D Billiard3D.Table MeasureTheory Set RealInnerProductSpace
namespace Flows.Billiards3D.Motion

variable {T : Table} {x : E3 × E3} {t : ℝ}

open Classical in
/-- Reverse the velocity on a free segment and use the
reflected reverse at a transverse collision. -/
def rev (T : Table) (x : E3 × E3) : E3 × E3 :=
  if x ∈ T.MPos then T.star x else (x.1, -x.2)

/-- Rev pos. -/
theorem rev_pos (h : x ∈ T.MPos) : rev T x = T.star x := by
  unfold rev
  exact ite_eq_left h

/-- Rev off. -/
theorem rev_off (h : x ∉ T.MPos) : rev T x = (x.1,-x.2) := by
  unfold rev
  exact ite_eq_right h

/-- The collision convention is preserved by reversal. -/
theorem rev_mem (hx : x ∈ T.Omega) : rev T x ∈ T.Omega := by
  unfold rev
  split_ifs with h
  · exact M_subset_Omega (MPos_subset_M (star_mem_MPos h))
  refine ⟨hx.1, by simpa using hx.2.1, ?_⟩
  intro i z he
  change 0 ≤ ⟪-x.2, x.1 - T.ctr i z⟫
  rw [inner_neg_left, neg_nonneg]
  exact le_of_not_gt fun hp => h ⟨hx.2.1,i,z,he,hp⟩

/-- Reversing twice gives the starting state. -/
theorem rev_rev (hx : x ∈ T.Omega) : rev T (rev T x) = x := by
  by_cases h : x ∈ T.MPos
  · rw [rev_pos h, rev_pos (star_mem_MPos h), star_star (MPos_subset_M h)]
  have hn : (x.1,-x.2) ∉ T.MPos := by
    rintro ⟨-,i,z,he,hp⟩
    change 0 < ⟪-x.2, x.1 - T.ctr i z⟫ at hp
    rw [inner_neg_left] at hp
    exact (not_lt_of_ge (hx.2.2 i z he)) (neg_pos.mp hp)
  rw [rev_off h, rev_off hn, neg_neg]

/-- The endpoint of a free segment at positive elapsed time
is outside the transverse collision section. -/
theorem free_end (hx : x ∈ T.Omega) (ht : 0 < t) (hn : ¬ T.ColBy x t) :
    flow0 t x ∉ T.MPos := by
  rintro ⟨-,i,z,he,hp⟩
  exact (contact_tangent hx ht hn he).not_gt hp

/-- The state at the end of a straight segment with
velocity pointing back to the start. -/
def returning (x : E3 × E3) (t : ℝ) := (x.1 + t • x.2,-x.2)

/-- No transverse collision can occur strictly inside the
reversed segment. At the endpoint it forces a transverse start. -/
theorem inside (hx : x ∈ T.Omega) (hn : ∀ r < t, ¬ T.ColBy x r)
    {i : Fin T.k} {z : Fin 3 → ℤ} {s : ℝ} (hc : T.IsCol (returning x t) i z s)
    (hs : s ≤ t) : s = t ∧ x ∈ T.MPos := by
  obtain ⟨hs₀, he, hp⟩ := hc
  have eq : (returning x t).1 + s • (returning x t).2 = x.1 + (t-s) • x.2 := by
    simp only [returning]
    module
  rw [eq] at he hp
  change ⟪-x.2, _⟫ < 0 at hp
  rw [inner_neg_left, neg_lt_zero] at hp
  rcases hs.eq_or_lt with rfl | hlt
  · simp only [sub_self, zero_smul, add_zero] at he hp
    exact ⟨rfl,hx.2.1,i,z,he,hp⟩
  · exact False.elim ((contact_tangent hx (sub_pos.mpr hlt)
      (hn _ (sub_lt_self _ hs₀)) he).not_gt hp)

/-- At the first impact the value is the outgoing state. -/
theorem at_first (hc : T.HasCol x) : T.flow (T.tau1 x) x = T.F x := by
  have hs : T.Settled 0 (T.tau1 x - T.tau1 x) (T.post x) := by
    rw [sub_self]
    exact not_colBy_zero _
  rw [flow_of_colBy ⟨hc,le_rfl⟩ hs, sub_self, flow_zero]
  rfl

/-- The reversed flight ends at the prescribed reversed
state, including when the initial point was a transverse collision. -/
theorem back_to_start (hx : x ∈ T.Omega) (ht : 0 < t)
    (hn : ∀ r < t, ¬ T.ColBy x r) : T.flow t (returning x t) = rev T x := by
  have eq : (returning x t).1 + t • (returning x t).2 = x.1 := by
    simp only [returning]
    module
  unfold rev
  split_ifs with h
  · obtain ⟨-,i,z,he,hp⟩ := h
    have hc : T.IsCol (returning x t) i z t := by
      refine ⟨ht,by rwa [eq],?_⟩
      rw [eq]
      exact (inner_neg_left _ _).trans_lt (neg_neg_of_pos hp)
    have hh : T.HasCol (returning x t) := ⟨t,i,z,hc⟩
    obtain ⟨j,v,hj⟩ := isCol_tau1 hh
    have heq := (inside hx hn hj (tau1_le hc)).1
    have key := at_first hh
    rw [heq, F_eq hh, heq, eq] at key
    rw [key]
    refine Prod.ext rfl ?_
    simp only [returning, Table.star, inner_neg_left]
    module
  · have hc : ¬ T.ColBy (returning x t) t := by
      rw [not_colBy_iff]
      intro i z s hs
      exact lt_of_not_ge fun hle => h (inside hx hn hs hle).2
    rw [flow_eq_flow0 hc]
    exact Prod.ext eq rfl

/-- Reversal along one free segment, with an open terminal
collision count and the endpoint included in the time interval. -/
theorem reverse_free (hx : x ∈ T.Omega) (ht : 0 ≤ t) (hn : ¬ T.ColBy x t) :
    T.flow t (rev T (T.flow t x)) = rev T x := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [flow_zero,flow_zero]
  rw [flow_eq_flow0 hn, rev_off (free_end hx ht hn)]
  exact back_to_start hx ht fun _ hr hc => hn (hc.mono hr.le)

/-- Starting at the reflected velocity at impact gives the
same identity when the segment ends at its first transverse contact. -/
theorem reverse_hit (hx : x ∈ T.Omega) (hc : T.HasCol x) :
    T.flow (T.tau1 x) (rev T (T.post x)) = rev T x := by
  rw [rev_pos (post_mem_MPos hc hx.2.1)]
  change T.flow _ (T.star (T.F x)) = _
  rw [star_F hc]
  exact back_to_start hx (tau1_pos hc) fun _ hr h => hr.not_ge h.2

/-- At every time, reversal retraces the entire lift.
Induction counts the first impact even if it occurs at the terminal time. -/
theorem reverse_flow (hT : T.FiniteHorizon) (hx : x ∈ T.Omega) (ht : 0 ≤ t) :
    T.flow t (rev T (T.flow t x)) = rev T x := by
  obtain ⟨n, hn⟩ := exists_settled hT hx.2.1 t
  induction n generalizing t x with
  | zero => exact reverse_free hx ht hn
  | succ n ih =>
    by_cases hc : T.ColBy x t
    · have hp := M_subset_Omega (MPos_subset_M (post_mem_MPos hc.1 hx.2.1))
      have hr := sub_nonneg.mpr hc.2
      have he := ih hp hr (hn hc)
      rw [flow_of_colBy hc (hn hc)]
      have hm := rev_mem (flow_mem_Omega hp hr)
      have ha := flow_add_of_finiteHorizon hT hm.2.1 hr (tau1_pos hc.1).le
      rw [sub_add_cancel, he, reverse_hit hx hc.1] at ha
      exact ha
    · exact reverse_free hx ht hc

end Flows.Billiards3D.Motion
