import Flows.Billiards3D.Chains.GridRoute
import Flows.Billiards3D.Chains.DeletedCells
/-! # Adjacent retained cells and their common chain class -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {R : X → X → Prop} {A B S : Set X} {a b : X}
open Grid
variable {k : ℕ} {Q : Vertex k → Set X} {ε L U : ℝ}

theorem via_paths [Nonempty X]
    (sym : ∀ {x y}, R x y → R y x) (tr : ∀ {x y z}, R x y → R y z → R x z)
    {D G : Finset (Vertex k)}
    (hG : G ⊆ Dᶜ)
    (paths : ∀ i ∈ G, ∀ j ∈ G, Relation.ReflTransGen (Grid.step D) i j)
    (hA : ∀ i ∉ D, Full μ R (Q i \ B))
    (hadj : ∀ i j, Grid.step D i j → 0 < μ.real ((Q i \ B) ∩ (Q j \ B))) :
    ∃ a, ∀ i ∈ G, ∀ᵐ x ∂μ, x ∈ Q i \ B → R a x := by
  classical
  let x₀ := Classical.arbitrary X
  have he (i) : ∃ a, i ∉ D → ∀ᵐ x ∂μ, x ∈ Q i \ B → R a x := by
    by_cases h : i ∉ D
    · obtain ⟨a,ha⟩ := hA i h
      exact ⟨a,fun _ => ha⟩
    exact ⟨x₀,fun g => (h g).elim⟩
  choose f hf using he
  have hr {i j} (h : Relation.ReflTransGen (Grid.step D) i j) :
      f i = f j ∨ R (f i) (f j) := by
    induction h with
    | refl => exact Or.inl rfl
    | tail h hs ih =>
      rename_i p q
      have hm : R (f p) (f q) := merge (R:=R) (a:=f p) (b:=f q) sym tr (hf p hs.1) (hf q hs.2.1) (hadj p q hs)
      exact Or.inr (ih.elim (fun e => e.symm ▸ hm) (fun g => tr g hm))
  by_cases hh : G.Nonempty
  · obtain ⟨i,hi⟩ := hh
    refine ⟨f i,fun j hj => ?_⟩
    filter_upwards [hf j (Finset.mem_compl.mp (hG hj))] with x hx h
    exact (hr (paths i hi j hj)).elim (fun e => by rw [e];exact hx h) (fun g => tr g (hx h))
  exact ⟨x₀,fun i hi => (hh ⟨i,hi⟩).elim⟩

theorem overlap_good (hv : ε * U < L)
    (h : ∀ i, μ.real (Q i) ≤ U) (he : 0 < ε)
    (hd : ∀ i j, adj i j → L ≤ μ.real (Q i ∩ Q j))
    (i j : Vertex k) (ha : adj i j)
    (hi : μ.real (Q i ∩ B) < ε * μ.real (Q i)) :
    0 < μ.real ((Q i \ B) ∩ (Q j \ B)) := by
  have e : (Q i \ B) ∩ (Q j \ B) = (Q i ∩ Q j) \ (Q i ∩ B) := by ext; simp; tauto
  rw [e]
  exact remove (((hi.trans_le (mul_le_mul_of_nonneg_left (h i) he.le)).trans hv).trans_le (hd i j ha))

end Patch
end Flows.Billiards3D.Section.Polygon
end
