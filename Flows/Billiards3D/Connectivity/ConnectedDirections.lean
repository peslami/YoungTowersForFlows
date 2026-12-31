import Flows.Billiards3D.Connectivity.LocalConnection
/-! # Connectivity after deletion of the states with a grazing on both sides

The deleted sets are handled via the six-dimensional cones of the exceptional direction set.
Only the existence of a physical collision limit at each transverse state
is used in this step.
-/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

theorem preconnected_dense {E : Type*} [TopologicalSpace E] {A D : Set E}
    (ha : IsPreconnected A) (hd : D ⊆ A) (hc : A ⊆ closure D)
    (hl : ∀ x ∈ A, ∃ U, IsOpen U ∧ x ∈ U ∧ IsPreconnected (U ∩ D)) :
    IsPreconnected D := by
  rw [isPreconnected_iff_subset_of_disjoint_closed] at ha ⊢
  intro s t hs ht hst he
  have h₁ : A ⊆ closure (D ∩ s) ∪ closure (D ∩ t) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left hst]
    exact hc
  have h₂ : A ∩ (closure (D ∩ s) ∩ closure (D ∩ t)) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,hxs,hxt⟩
    obtain ⟨U,ho,hu,hp⟩ := hl x hx
    obtain ⟨y,hy,hyd,hys⟩ := _root_.mem_closure_iff.mp hxs U ho hu
    obtain ⟨z,hz,hzd,hzt⟩ := _root_.mem_closure_iff.mp hxt U ho hu
    have hh : U ∩ D ∩ (s ∩ t) = ∅ :=
      subset_empty_iff.mp ((inter_subset_inter_left _ inter_subset_right).trans he.subset)
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hp s t hs ht
      (inter_subset_right.trans hst) hh with h|h
    · exact (show z ∈ (∅ : Set E) from he ▸
        (show z ∈ D ∩ (s ∩ t) from ⟨hzd,h ⟨hz,hzd⟩,hzt⟩))
    exact (show y ∈ (∅ : Set E) from he ▸
      (show y ∈ D ∩ (s ∩ t) from ⟨hyd,hys,h ⟨hy,hyd⟩⟩))
  rcases ha _ _ isClosed_closure isClosed_closure h₁ h₂ with h|h
  · exact Or.inl (hd.trans (h.trans (closure_minimal inter_subset_right hs)))
  exact Or.inr (hd.trans (h.trans (closure_minimal inter_subset_right ht)))

theorem connected_good (_hT : T.FiniteHorizon) (m : Fin T.k) (hex : Witness T m) :
    IsConnected (good T m) ∧ Ω ⊆ closure (good T m) := by
  obtain ⟨v,_,hv⟩ := good_exists hex open_Ω connected_Ω.nonempty (Subset.refl _)
  refine ⟨⟨⟨v,hv⟩,preconnected_dense connected_Ω.isPreconnected (fun _ h => h.1)
    (dense_good hex) ?_⟩,dense_good hex⟩
  intro u hu
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp open_Ω u hu
  exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hε,
    convex_good hex Metric.isOpen_ball (convex_ball _ _) hs⟩
end Flows.Billiards3D.Section.Polygon.Passage
end
