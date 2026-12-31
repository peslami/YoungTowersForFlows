import Flows.Billiards3D.GrazingLimits.ContactSync

/-! # From compactness on sequences to a whole neighborhood -/
open Set Billiard3D Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
variable {T : Table} {a : ℕ → Orbit T} {x : Positions} {z : Word T} {i : ℤ}

namespace Converges

theorem nonnegative_localize (h : Converges a x z) (hT : T.FiniteHorizon)
    (hp : state x 0 ∈ T.MPos) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (i : ℕ) :
    ∀ᶠ n in atTop, ¬ Margins (a n) i (s n) →
      ∃ j : ℕ, j ≤ i ∧ i ≤ j+1 ∧ ∃ b : Label T, IncomingMark T x j b ∧
        |tanH (T.ctr b.1 b.2) (T.radius b.1) ((a n).col j)| < s n := by
  cases i with
  | zero =>
    obtain ⟨_,k,v,hk,hv⟩ := hp
    simp only [Nat.cast_zero]
    filter_upwards [h.localize hT hs 0] with n hn
    intro hf
    obtain ⟨b,⟨t,ht,hh,he⟩,hl⟩ := hn hf
    have ht' : 0 < t := by
      rcases ht.1.eq_or_lt with h0|h0
      · subst t
        rw [zero_smul,add_zero] at hh he
        have heq : (k,v) = b := Table.obstacle_unique hk hh
        rw [← heq] at he
        exact (hv.ne he.symm).elim
      exact h0
    refine ⟨0,le_rfl,Nat.zero_le _,b,?_⟩
    rw [Nat.cast_zero]
    exact ⟨⟨t,⟨ht',ht.2⟩,hh,he⟩,hl⟩
  | succ i =>
    filter_upwards [h.incoming_localize hT hs (i+1)] with n hn
    intro hf
    rw [Nat.cast_succ] at hf
    obtain ⟨j,hj,hb⟩ := hn hf
    exact ⟨j.toNat,by omega,by omega,by rwa [show (j.toNat : ℤ) = j by omega]⟩

theorem labels_near {a' : ℕ → Orbit T} {y : Positions} {z' : Word T}
    (hx : Converges a x z) (hy : Converges a' y z')
    (h0 : state x 0 = state y 0) {j : ℕ}
    (hn : ∀ l : ℕ, l < j → ∀ c : Label T, ¬ IncomingMark T x l c) :
    ∀ᶠ n in atTop, ∀ l : ℕ, l ≤ j → (a' n).ball l = z l := by
  have hs := (hx.sync_clear hy h0 hn).2
  refine (eventually_all_finite (finite_Iic j)).mpr ?_
  intro l hl
  filter_upwards [hy.label l] with n h
  rw [h]
  have he : x l = y l := congrArg Prod.fst (hs l hl)
  have hsph := hx.sphere l
  rw [he] at hsph
  exact Table.obstacle_unique (hy.sphere l) hsph

end Converges

/-- A property holding eventually on every marked limit holds on a whole
neighborhood for all sufficiently small positive widths. -/
theorem near_of_marked (hT : T.FiniteHorizon) (x : Positions)
    (P : Orbit T → ℝ → Prop)
    (h : ∀ {d : ℕ → Orbit T} {y : Positions} {u : Word T}, Converges d y u →
      state x 0 = state y 0 → ∀ {s : ℕ → ℝ}, Tendsto s atTop (𝓝 0) →
      ∀ᶠ n in atTop, P (d n) (s n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Orbit T, dist (w.col 0) (state x 0) < δ →
      ∀ s : ℝ, 0 < s → s ≤ δ → P w s := by
  by_contra! hn
  let r (n : ℕ) := 1 / ((n:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose d hd s hs hle hbad using fun n => hn (r n) (by unfold r; positivity)
  have hs' : Tendsto s atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun n => (hs n).le) hle
  have h0 : Tendsto (fun n => (d n).col 0) atTop (𝓝 (state x 0)) :=
    tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hr (fun _ => dist_nonneg) (fun n => (hd n).le))
  have hb (n : ℕ) : ‖(d n).q 0‖ ≤ 1 + ‖x 0‖ := by
    have hq : dist ((d n).q 0) (x 0) ≤ r n :=
      (show dist ((d n).col 0).1 (state x 0).1 ≤ dist ((d n).col 0) (state x 0) from
        le_max_left _ _).trans (hd n).le
    have hr' : r n ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simp)
    simpa only [dist_zero_right] using
      (dist_triangle ((d n).q 0) (x 0) 0).trans (add_le_add (hq.trans hr') le_rfl)
  obtain ⟨y,u,φ,hφ,hy⟩ := contact_subseq hT hb
  have he := tendsto_nhds_unique (h0.comp hφ.tendsto_atTop) (hy.state_limit 0)
  obtain ⟨n,hgood⟩ := (h hy he (hs'.comp hφ.tendsto_atTop)).exists
  exact hbad _ hgood

end Flows.Billiards3D.Section.Polygon
end
