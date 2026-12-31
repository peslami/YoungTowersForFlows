import Flows.Billiards3D.Tangencies.ContactSheet

/-! # Regular prefixes on the unshifted section -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

local notation "X" => E3 × E3

/-- The first n actual flights are free of intervening contacts. -/
def RegularPrefix (T : Table) (y : X) (n : ℕ) :=
  ∀ k : ℕ, k < n → T.NoTang (T.F^[k] y) ∧ (T.F^[k] y) ∈ T.MPos ∧ T.HasCol (T.F^[k] y)

theorem prefix_tshift (T : Table) (d : Fin 3 → ℤ) (y : X) (n : ℕ) :
    RegularPrefix T (tshift d y) n ↔ RegularPrefix T y n := by
  have hi (k : ℕ) : T.F^[k] (tshift d y) = tshift d (T.F^[k] y) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,Table.F_tshift,Function.iterate_succ_apply']
  simp only [RegularPrefix,hi,Table.noTang_tshift,Table.mem_MPos_tshift,Table.HasCol,Table.colSet_tshift]

/-- A transverse first collision cannot be skipped and a tangent insertion
would contradict the strict clearance of the actual open flight. -/
theorem regular_step (hx : Converges a x z)
    (hr : T.NoTang (state x i) ∧ state x i ∈ T.MPos ∧ T.HasCol (state x i)) :
    T.F (state x i) = state x (i+1) ∧ ∀ c : Label T, ¬ IncomingMark T x i c := by
  obtain ⟨j,v,hc⟩ := Table.isCol_tau1 hr.2.2
  have ht := hx.no_skip j v hc
  have eq : length x i = T.tau1 (state x i) := by
    refine ht.eq_or_lt.resolve_right fun hlt => ?_
    have he := hr.1.out (Table.M_subset_Omega (Table.MPos_subset_M hr.2.1))
      (hx.positive i) hlt (z (i+1)).1 (z (i+1)).2
    change _ < ‖x i + length x i • velocity x i - _‖ at he
    rw [← flight (hx.positive i),hx.sphere] at he
    exact (lt_irrefl _ he)
  have hq : (state x i).1 + T.tau1 (state x i) • (state x i).2 = x (i+1) := by
    rw [← eq]
    exact (flight (hx.positive i)).symm
  have hs := hc.2.1
  rw [hq] at hs
  constructor
  · apply Prod.ext
    · exact (Table.post_fst hr.2.2).trans hq
    · rw [Table.F,Table.post_eq hc]
      have he : (Table.hit hc).normal = T.nrm (x (i+1)) := by
        rw [Table.nrm_eq hs,Hit.normal,Hit.point,Table.hit_τ,hq]
      change (state x i).2 - (2*⟪(state x i).2,(Table.hit hc).normal⟫) •
        (Table.hit hc).normal = velocity x (i+1)
      rw [he]; exact (hx.reflection i).symm
  · rintro c ⟨t,ht',hs',hp⟩
    rw [eq] at ht'
    rcases ht'.2.eq_or_lt with h|h
    · subst t
      have hlabel : (j,v) = c := Table.obstacle_unique hc.2.1 hs'
      rw [← hlabel] at hp
      exact hc.2.2.ne hp
    exact hr.1 t ht'.1 h ⟨c.1,c.2,hs',hp⟩

theorem prefix_unmarked (hx : Converges a x z) {n : ℕ} (hr : RegularPrefix T (state x 0) n)
    (k : ℕ) (hk : k < n) (c : Label T) : ¬ IncomingMark T x k c := by
  have hi (l : ℕ) (hl : l ≤ n) : T.F^[l] (state x 0) = state x l := by
    induction l with
    | zero => simp
    | succ l ih =>
      have he := hr l hl
      rw [ih (by omega)] at he
      rw [Function.iterate_succ_apply',ih (by omega),Nat.cast_succ]
      exact (regular_step hx he).1
  have he := hr k hk
  rw [hi k hk.le] at he
  exact (regular_step hx he).2 c

end Flows.Billiards3D.Section.Polygon
end
