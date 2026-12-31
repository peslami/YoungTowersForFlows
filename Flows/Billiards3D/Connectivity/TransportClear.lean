import Flows.Billiards3D.Connectivity.TransportStep

/-! # A uniformly transverse destination along the clear side -/
open Set Billiard3D Real Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
local notation "X" => E3 × E3
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T}
  {y : X} {i : ℤ} {j n : ℕ}

theorem reverse_prefix (hT : T.FiniteHorizon) (hp : y ∈ T.MPos) (hr : RegularPrefix T y j) :
    T.Fwd j (T.star (T.F^[j] y)) := by
  induction j with
  | zero => exact Table.fwd_zero _
  | succ j ih =>
    have hh := Table.iterate_mem_MPos hT hp j
    have hc := Table.hasCol_M hT (Table.MPos_subset_M hh)
    rw [Function.iterate_succ_apply',Table.fwd_succ,(Table.F_star_F hh hc).2.2]
    exact ⟨Table.noTang_star_F hh hc (hr j (by omega)).1,
      ih (fun k hk => hr k (by omega))⟩

/-- The incidence bound is fixed before the desired two-sided depth.
Every step to the destination is regular. The other side at the initial
state need not be regular. -/
theorem move_clear (hT : T.FiniteHorizon) :
    ∃ e : ℝ, 0 < e ∧ ∀ {a : ℕ → Orbit T} {x : Positions} {z : Word T}, Converges a x z →
      state x 0 ∈ T.MPos → clearSide T x → ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧
      2*e ≤ ⟪velocity x j,T.nrm (x j)⟫ ∧ state x j ∈ T.MPos ∧
      RegularPrefix T (state x j) n ∧ RegularPrefix T (T.star (state x j)) n ∧
      T.F^[j] (state x 0) = state x j ∧ ContinuousWithinAt (T.F^[j]) T.MPos (state x 0) := by
  obtain ⟨c,hc,_,M,hM⟩ := Table.mild_tangency hT
  refine ⟨c/2,half_pos hc,?_⟩
  intro a x z hx hp hs n
  obtain ⟨j,hj,_,b,d,hb,he⟩ := hM (state x 0) (Table.M_subset_Omega (Table.MPos_subset_M hp)) n
  have eq := clear_iterate hT hx hp hs j
  have hjp := Table.iterate_mem_MPos hT hp j
  rw [eq] at hjp hb he
  have hr := clear_prefix hT hx hp hs j
  refine ⟨j,hj.le,?_,hjp,?_,?_,eq,(regular_transport hT hp hr).2⟩
  · change ‖x j - T.ctr b d‖ = _ at hb
    rw [Table.nrm_eq hb,show 2*(c/2) = c by ring]
    exact he
  · apply (prefix_iff hT hjp).mpr
    intro i hi
    rw [← eq,← Function.iterate_add_apply]
    exact (clear_prefix hT hx hp hs (n+j) (i+j) (by omega)).1
  apply (prefix_iff hT (Table.star_mem_MPos hjp)).mpr
  rw [← eq]
  exact fun i hi => reverse_prefix hT hp hr i (hi.trans hj)

end Flows.Billiards3D.Section.Polygon.Passage
