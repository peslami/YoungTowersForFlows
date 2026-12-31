import Flows.Billiards3D.Towers.JoinSimultaneous

/-! # Recognition of an elapsed time between two section points -/

open Set MeasureTheory Filter Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {w u : Orbit T} {t : ℝ}

/-- Section evolve. -/
theorem section_evolve (w : Orbit T) (hT : T.FiniteHorizon) (n : ℕ) :
    evolve hT (w.elapsed n) (w.point (periodic hT) 0) = w.point (periodic hT) n := by
  have hp : w.point (periodic hT) 0 ∈ domain T :=
    project_mem hT (Table.sigma_subset_Omega (offset_pos hT).le (w.on_section 0))
  rw [← flow_eq hT _ hp,w.section_arrival]

/-- Outgoing omega. -/
theorem outgoing_omega (w : Orbit T) (j : ℤ) : w.col j ∈ T.Omega :=
  Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing j))

/-- Recognition of an actual collision.
A point of the outgoing collision section cannot be strictly inside a flight. -/
theorem collision_elapsed (hT : T.FiniteHorizon) (D : Control T) (ht : 0 ≤ t)
    (hp : T.flow t (w.col 0) ∈ T.MPos) : ∃ n : ℕ, t = w.elapsed n := by
  obtain ⟨n,hn⟩ := w.flight_index D ht
  refine ⟨n,le_antisymm (le_of_not_gt ?_) hn.1⟩
  intro h
  have hi := hn.2
  rw [w.elapsed_succ] at hi
  have he : t - w.elapsed n < w.length n := by linarith only [hi]
  have hf : ¬ T.ColBy (w.col n) (t-w.elapsed n) := fun hh => he.not_ge hh.2
  have hx := Table.flow_add_of_finiteHorizon hT (x := w.col 0) (w.v_unit 0)
    (w.elapsed_nonneg n) (sub_nonneg.mpr h.le)
  rw [add_sub_cancel,w.arrive hT,Table.flow_eq_flow0 hf] at hx
  exact free_end (w.outgoing_omega _) (sub_pos.mpr h) hf (hx ▸ hp)

/-- Collision from section. -/
theorem collision_from_section (w : Orbit T) (hT : T.FiniteHorizon) :
    evolve hT (-offset T) (w.point (periodic hT) 0) = project hT (w.col 0) := by
  have hx := w.outgoing_omega 0
  change evolve hT _ (project hT (T.flow (offset T) (w.col 0))) = _
  rw [← evolve_nonneg hT (physical_omega hx) (offset_pos hT).le,
    evolve_add hT _ _ (project_mem hT hx),neg_add_cancel,evolve_zero]

/-- Every nonnegative section return is a collision iterate.
No assumption about the period of the orbit is used. -/
theorem section_elapsed (D : Control T) (ht : 0 ≤ t)
    (he : evolve hT t (w.point (periodic hT) 0) = u.point (periodic hT) 0) :
    ∃ n : ℕ, t = w.elapsed n ∧ w.point (periodic hT) n = u.point (periodic hT) 0 := by
  have hm := Table.sigma_subset_Omega (offset_pos hT).le (w.on_section 0)
  have hx : w.point (periodic hT) 0 ∈ domain T := project_mem hT hm
  have hf : evolve hT t (project hT (w.col 0)) = project hT (u.col 0) := by
    rw [← w.collision_from_section hT,← u.collision_from_section hT,← he,
      evolve_add hT _ _ hx,evolve_add hT _ _ hx,add_comm]
  rw [evolve_nonneg hT (physical_omega (w.outgoing_omega 0)) ht] at hf
  have hg := congrArg Subtype.val hf
  rw [project_val hT (physical_omega (Table.flow_mem_Omega (w.outgoing_omega 0) ht)),
    project_val hT (physical_omega (u.outgoing_omega 0))] at hg
  obtain ⟨v,hv⟩ := same_proj hg.symm
  have hp : T.flow t (w.col 0) ∈ T.MPos := hv.symm ▸ Table.mem_MPos_tshift.mpr (u.outgoing 0)
  obtain ⟨n,rfl⟩ := collision_elapsed hT D ht hp
  exact ⟨n,rfl,(w.section_evolve hT n).symm.trans he⟩

end Flows.Billiards3D.Section.Orbit
