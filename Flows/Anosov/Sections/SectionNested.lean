module

public import Flows.Anosov.Geometry.Model

/-! # Nested arcs and excluded returns -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] (A : Flow M)
    {T : ℝ} {B S : Set M}

/-- Choice of a nested sequence in Lemma 16.1.
Each step uses the image of the current arc, followed by a choice
on which the next entire time interval misses the closed ball. -/
theorem nested_arcs (P : Set M → Prop) (hS : P S)
    (h : ∀ U, P U → ∃ V, P V ∧ V ⊆ A.act T '' U ∧
      ∀ x ∈ V, ∀ t ∈ Icc 0 T, A.act t x ∉ B) :
    ∃ U : ℕ → Set M, U 0 = S ∧ (∀ i, P (U i)) ∧
      ∀ i, U (i+1) ⊆ A.act T '' U i ∧
        ∀ x ∈ U (i+1), ∀ t ∈ Icc 0 T, A.act t x ∉ B := by
  let next (u : {U // P U}) : {U // P U} :=
    ⟨(h u u.2).choose,(h u u.2).choose_spec.1⟩
  let U : ℕ → {U // P U} := Nat.rec (motive := fun _ => {U // P U}) ⟨S,hS⟩ (fun _ u => next u)
  refine ⟨fun i => (U i).1,rfl,fun i => (U i).2,?_⟩
  intro i
  have hi : U (i+1) = next (U i) := rfl
  dsimp only
  rw [hi]
  exact (h (U i).val (U i).property).choose_spec.2

/-- A starting point in every pulled-back arc.
The preimages are nested and closed in the compact manifold. -/
theorem nested_point (U : ℕ → Set M) (hc : ∀ i, IsCompact (U i))
    (hn : ∀ i, (U i).Nonempty) (h : ∀ i, U (i+1) ⊆ A.act T '' U i) :
    ∃ x, ∀ i : ℕ, A.act (i*T) x ∈ U i := by
  let V (i : ℕ) := A.act (i*T) ⁻¹' U i
  have hd (i : ℕ) : V (i+1) ⊆ V i := by
    intro x hx
    obtain ⟨y,hy,e⟩ := h i hx
    have he := congrArg (A.act (-T)) e
    rw [A.add,A.add,neg_add_cancel,A.zero,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm ((i:ℝ)*T),← add_assoc,neg_add_cancel,zero_add] at he
    change A.act (i*T) x ∈ U i
    rwa [← he]
  have hv (i : ℕ) : (V i).Nonempty := by
    obtain ⟨x,hx⟩ := hn i
    refine ⟨A.act (-(i*T)) x,?_⟩
    change A.act (i*T) _ ∈ U i
    rwa [A.add,add_neg_cancel,A.zero]
  have hf (i : ℕ) : IsClosed (V i) :=
    (hc i).isClosed.preimage ((A.spatial _).continuous)
  let _ : CompactSpace M := A.compact
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    V hd hv (hf 0).isCompact hf
  exact ⟨x,mem_iInter.mp hx⟩

/-- Avoidance for all elapsed times from the first step onward.
The choice of the next arc excludes visits even at the ends of a time step. -/
theorem avoid_late (hT : 0 < T) (P : Set M → Prop) (hS : P S)
    (hc : ∀ U, P U → IsCompact U ∧ U.Nonempty)
    (h : ∀ U, P U → ∃ V, P V ∧ V ⊆ A.act T '' U ∧
      ∀ x ∈ V, ∀ t ∈ Icc 0 T, A.act t x ∉ B) :
    ∃ x ∈ S, ∀ t, T ≤ t → A.act t x ∉ B := by
  obtain ⟨U,h0,hU,hstep⟩ := A.nested_arcs P hS h
  obtain ⟨x,hx⟩ := A.nested_point U (fun i => (hc _ (hU i)).1)
    (fun i => (hc _ (hU i)).2) (fun i => (hstep i).1)
  refine ⟨x,by simpa [h0,A.zero] using hx 0,?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.floor_pos.mpr ((one_le_div hT).mpr ht)).ne'
  have hl := (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg (hT.le.trans ht) hT.le))
  have hu := (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t/T))
  rw [hi] at hl hu
  have hmem : t - (↑(i+1 : ℕ) : ℝ)*T ∈ Icc 0 T := by
    rw [add_mul,one_mul] at hu
    exact ⟨sub_nonneg.mpr hl, (sub_le_iff_le_add'.mpr hu.le)⟩
  simpa only [A.add,sub_add_cancel] using (hstep i).2 _ (hx (i+1)) _ hmem

end Flows.Anosov.Flow
