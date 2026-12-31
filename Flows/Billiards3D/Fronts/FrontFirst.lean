import Flows.Billiards3D.Fronts.FrontMove

/-! # Stopping at the step of the first collision

Adapted from Billiard3D Decay/SourceCollision.lean (Apache License 2.0),
the proof of Table.first_collision. The induction records a common
physical duration on every output chart and the corresponding inverse
transport of the original measure. -/

open Billiard3D Billiard3D.Table MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
variable {T : Table} {P : Params} {w : WParams} {θ C : ℝ}

/-- A step with a prescribed output condition.
Only children on the colliding part must satisfy the condition. -/
def SelectedStep (T : Table) (P : Params) (w : WParams) (θ C : ℝ) (R : StdPair → Prop) : Prop :=
  ∀ ℓ, T.IsPre P ℓ → ∃ (t : ℝ) (𝒢 : Coll),
    T.IsStep P.toTableConst ℓ.toStdGraph t ∧ P.IsGenFamily 𝒢 ∧
    (∀ j, P.IsStdPairOf T (𝒢.pair j) ∧ T.IsChild P ℓ t (𝒢.pair j)) ∧
    𝒢.meas = Measure.map (T.flow t) ℓ.meas ∧
    𝒢.W w ≤ ENNReal.ofReal θ * ENNReal.ofReal (w.pairW ℓ) + ENNReal.ofReal C ∧
    ∀ j, (∀ v ∈ (𝒢.pair j).D, ∀ u ∈ ℓ.D, (𝒢.pair j).phase v = T.flow t (ℓ.phase u) →
      T.ColBy (ℓ.phase u) t) → R (𝒢.pair j)

set_option maxHeartbeats 680000 in
/-- Timed first collision with a prescribed output condition.
Stop only those children which have had a collision. Each other
child needs at least one fewer free step than its parent. -/
theorem first_collision_selected {R : StdPair → Prop} (hT : T.Adm P) (hθ : θ ≤ 1)
    (hW : SelectedStep T P w θ C R) (g : ℕ) : ∀ ℓ, T.IsPre P ℓ →
      (∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) ≤ g * P.sf) →
      ∃ (H : Coll) (s : H.ι → ℝ), P.IsGenFamily H ∧ (∀ j, T.IsPair P (H.pair j)) ∧
        Spread T ℓ H s ∧
        (∀ j, s j ≤ g * P.τmax ∧ Move T P ℓ (H.pair j) 1 (s j) 1) ∧
        H.W w ≤ ENNReal.ofReal (w.pairW ℓ) + g * ENNReal.ofReal C ∧
        ∀ j, R (H.pair j) := by
  have hθ' : ENNReal.ofReal θ ≤ 1 := ENNReal.ofReal_le_one.2 hθ
  induction g with
  | zero =>
    intro ℓ h hg
    have h0 := h.std.graph.zero_mem
    have h1 := tau1_pos (hT.const.flight _ (h.mem_Omega hT h0)).1
    have h2 := hg 0 h0
    simp only [Nat.cast_zero, zero_mul] at h2
    linarith
  | succ g ih =>
    intro ℓ h hg
    obtain ⟨t, 𝒢, g0, g1, g2, g3, g4, g5⟩ := hW ℓ h
    have ht : t ≤ P.τmax := by obtain ⟨_,_,h'⟩ := g0; exact h'.t_le
    have key : ∀ j, ∃ (A : Coll) (s : A.ι → ℝ), P.IsGenFamily A ∧
        (∀ i, T.IsPair P (A.pair i)) ∧ Spread T (𝒢.pair j) A s ∧
        (∀ i, t + s i ≤ (↑(g+1 : ℕ) : ℝ) * P.τmax ∧
          Move T P ℓ (A.pair i) 1 (t+s i) 1) ∧
        A.W w ≤ ENNReal.ofReal (w.pairW (𝒢.pair j)) + g * ENNReal.ofReal C ∧
        ∀ i, R (A.pair i) := by
      intro j
      obtain ⟨hstd, hc⟩ := g2 j
      rcases hc.cases hT with hn | hcol
      · have hp := h.child hc hstd
        obtain ⟨A,s,ha,hp',hs,hm,hb,hr⟩ := ih (𝒢.pair j) hp fun ζ hζ => by
          obtain ⟨ξ, hξ, e⟩ := hc.origin hT hζ
          have k := hn ζ hζ ξ hξ e
          have ht' := hc.step_pos
          have h1 := hg ξ hξ
          push_cast at h1
          rw [e, flow_eq_flow0 k, tau1_flow0 (P.sf_pos.le.trans ht') k
            (hT.const.flight _ (h.mem_Omega hT hξ)).1]
          linarith
        refine ⟨A,s,ha,hp',hs,fun i => ⟨?_,?_⟩,hb,hr⟩
        · push_cast
          linarith only [ht,(hm i).1]
        simpa only [zero_add,one_mul] using
          Move.trans hT (move_free hT h hc hn) (hm i).2 zero_le_one
      have hp := h.child_col hT hc hstd hcol
      refine ⟨.single (𝒢.pair j), fun _ => 0, ⟨fun _ => hstd.toIsGenStdPair, ?_⟩,
        fun _ => hp,Spread.single _ _,fun _ => ⟨?_,?_⟩,?_,fun _ => g5 j hcol⟩
      · exact Coll.mass_eq_one_iff.1 (Coll.sum_single (𝒢.pair j) fun _ => 1)
      · push_cast
        have hpos := P.sf_pos.le.trans (hc.step_pos.trans ht)
        linarith only [ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) g) hpos]
      · rw [add_zero]
        exact move_hit hT h hc hcol
      rw [Coll.W_single]
      exact le_self_add
    choose A s b1 b2 b3 b4 b5 b6 using key
    refine ⟨𝒢.bind A,_,g1.bind b1,fun x => b2 x.1 x.2,
      Spread.step hT h g0 g3 A s b2 b3,fun x => b4 x.1 x.2,?_,fun x => b6 x.1 x.2⟩
    have hmass : ∑' j, ENNReal.ofReal (𝒢.p j) = 1 := by
      rw [← g1.mass_eq_one]
      exact tsum_congr fun j => (mul_one _).symm
    calc (𝒢.bind A).W w = ∑' j, ENNReal.ofReal (𝒢.p j) * (A j).W w := Coll.W_bind _ _
      _ ≤ ∑' j, ENNReal.ofReal (𝒢.p j) *
          (ENNReal.ofReal (w.pairW (𝒢.pair j)) + g * ENNReal.ofReal C) := by
        gcongr with j; exact b5 j
      _ = 𝒢.W w + g * ENNReal.ofReal C := by
        simp_rw [mul_add]
        rw [tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
        rfl
      _ ≤ _ := by
        refine (add_le_add_left (g4.trans
          (add_le_add_left (mul_le_of_le_one_left' hθ') _)) _).trans (le_of_eq ?_)
        push_cast
        ring

/-- Timed first collision. -/
theorem first_collision (hT : T.Adm P) (hθ : θ ≤ 1)
    (hW : T.StepPre P w θ C) (g : ℕ) : ∀ ℓ, T.IsPre P ℓ →
      (∀ ξ ∈ ℓ.D, T.tau1 (ℓ.phase ξ) ≤ g * P.sf) →
      ∃ (H : Coll) (s : H.ι → ℝ), P.IsGenFamily H ∧ (∀ j, T.IsPair P (H.pair j)) ∧
        Spread T ℓ H s ∧
        (∀ j, s j ≤ g * P.τmax ∧ Move T P ℓ (H.pair j) 1 (s j) 1) ∧
        H.W w ≤ ENNReal.ofReal (w.pairW ℓ) + g * ENNReal.ofReal C := by
  have hs : SelectedStep T P w θ C (fun _ => True) := by
    intro ℓ hℓ
    obtain ⟨t,G,h₁,h₂,h₃,h₄,h₅,_⟩ := hW ℓ hℓ
    exact ⟨t,G,h₁,h₂,h₃,h₄,h₅,fun _ _ => trivial⟩
  intro ℓ hℓ ht
  obtain ⟨H,s,h₁,h₂,h₃,h₄,h₅,_⟩ := first_collision_selected hT hθ hs g ℓ hℓ ht
  exact ⟨H,s,h₁,h₂,h₃,h₄,h₅⟩

end Flows.Billiards3D.Front
