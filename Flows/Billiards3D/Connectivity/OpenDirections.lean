import Flows.Billiards3D.Connectivity.OutgoingParameters
import Mathlib.Analysis.Normed.Module.Connected
/-! # Connectivity of the radial extension of the outgoing bundle -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

theorem diag_Ω {p : E3} (hp : p ≠ 0) : (p,p) ∈ Ω := by
  change 0 < ⟪p,p⟫
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hp)

theorem segment_diag (hu : u ∈ Ω) : _root_.segment ℝ u (u.1,u.1) ⊆ Ω := by
  rintro _ ⟨a,b,ha,hb,he,rfl⟩
  change 0 < ⟪a • u.1 + b • u.1, a • u.2 + b • u.1⟫
  rw [← add_smul,he,one_smul,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have hp : 0 < ⟪u.1,u.1⟫ := diag_Ω (nonzero hu).1
  change 0 < ⟪u.1,u.2⟫ at hu
  rcases ha.eq_or_lt with e|h
  · rw [← e] at he ⊢
    rw [zero_add] at he
    simpa only [zero_mul,zero_add,he,one_mul] using hp
  exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hp.le)

theorem connected_Ω : IsConnected Ω := by
  have hr : 1 < Module.rank ℝ E3 :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [E3])
  have hd := isConnected_compl_singleton_of_one_lt_rank hr (0:E3)
  obtain ⟨p,hp⟩ := hd.nonempty
  refine ⟨⟨_,diag_Ω hp⟩,isPreconnected_of_forall (p,p) ?_⟩
  intro u hu
  let D := (fun v : E3 => (v,v)) '' ({0}ᶜ : Set E3)
  have hs : D ⊆ Ω := by
    rintro _ ⟨v,hv,rfl⟩
    exact diag_Ω hv
  have hc : IsPreconnected D :=
    hd.isPreconnected.image _ (continuous_id.prodMk continuous_id).continuousOn
  exact ⟨D ∪ _root_.segment ℝ u (u.1,u.1),union_subset hs (segment_diag hu),
    Or.inl ⟨p,hp,rfl⟩,Or.inr (left_mem_segment _ _ _),
    hc.union (u.1,u.1) ⟨u.1,(nonzero hu).1,rfl⟩ (right_mem_segment _ _ _)
      (convex_segment _ _).isPreconnected⟩
end Flows.Billiards3D.Section.Polygon.Passage
end
