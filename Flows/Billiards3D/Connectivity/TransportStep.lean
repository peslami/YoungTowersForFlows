import Flows.Billiards3D.Connectivity.TransportOpen
/-! # A ray with no incoming mark follows the actual collision branch -/
open Set Billiard3D Real Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
local notation "X" => E3 × E3
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T}
  {y : X} {i : ℤ} {j n : ℕ}

/-- The limiting normal component is nonpositive. Its vanishing would give
an incoming mark at the terminal endpoint, so the collision is transverse. -/
theorem unmarked_step (hx : Converges a x z) (hp : state x i ∈ T.MPos)
    (h : ∀ b : Label T, ¬ IncomingMark T x i b) :
    T.NoTang (state x i) ∧ T.F (state x i) = state x (i+1) := by
  let b := z (i+1)
  have hs := hx.sphere (i+1)
  have hh : ⟪velocity x i,T.nrm (x (i+1))⟫ ≤ 0 := by
    apply le_of_tendsto' ((hx.direction i).inner (hx.normal (i+1)))
    intro n
    rw [(a n).incoming_cosine]
    exact neg_nonpos.mpr ((a n).cosine_pos _).le
  rw [Table.nrm_eq hs,real_inner_smul_right] at hh
  have hv := inv_pos.mpr (T.radius_pos b.1)
  have hle : ⟪velocity x i,x (i+1) - T.ctr b.1 b.2⟫ ≤ 0 :=
    nonpos_of_mul_nonpos_right hh hv
  have hc : T.IsCol (state x i) b.1 b.2 (length x i) := by
    have he : (state x i).1 + length x i • (state x i).2 = x (i+1) :=
      (flight (hx.positive i)).symm
    refine ⟨hx.positive i,by rw [he];exact hs,?_⟩
    rw [he]
    refine lt_of_le_of_ne hle ?_
    intro hz
    apply h b
    exact ⟨length x i,⟨hx.positive i,le_rfl⟩,
      by rw [← flight (hx.positive i)];exact hs,
      by rw [← flight (hx.positive i)];exact hz⟩
  have hn : T.NoTang (state x i) := by
    rintro t ht he ⟨m,d,hs',hp'⟩
    exact h (m,d) ⟨t,⟨ht,he.le.trans (Table.tau1_le hc)⟩,hs',hp'⟩
  exact ⟨hn,(regular_step hx ⟨hn,hp,⟨_,_,_,hc⟩⟩).1⟩

theorem clear_iterate (hT : T.FiniteHorizon) (hx : Converges a x z)
    (hp : state x 0 ∈ T.MPos) (hs : clearSide T x) (m : ℕ) :
    T.F^[m] (state x 0) = state x m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Table.iterate_mem_MPos hT hp m
    rw [ih] at h
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ]
    exact (unmarked_step hx h (hs _)).2

theorem clear_prefix (hT : T.FiniteHorizon) (hx : Converges a x z)
    (hp : state x 0 ∈ T.MPos) (hs : clearSide T x) (m : ℕ) :
    RegularPrefix T (state x 0) m := by
  apply (prefix_iff hT hp).mpr
  intro r _
  have h := Table.iterate_mem_MPos hT hp r
  rw [clear_iterate hT hx hp hs r] at h ⊢
  exact (unmarked_step hx h (hs _)).1
end Flows.Billiards3D.Section.Polygon.Passage
