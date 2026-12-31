import Flows.Billiards3D.Visibility.SimpleNull
/-! # Connectedness after deletion of multiply tangent first flights

Apply the two-segment proof from Passage to a different exceptional set.
The ambient connected bundle and dense-set transfer are unchanged.
-/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Curvature Pencil Passage
local notation "X" => E3 × E3
variable {T : Table} {b c : Label T} {m : Fin T.k} {u v w x : X} {s t : ℝ}

open Metric

theorem segment_retained (hu : u ∈ retained T m) (hv : ∀ y ∈ Ω, ∀ s : ℝ, ray u s y = v → y ∈ retained T m)
    (hs : _root_.segment ℝ u v ⊆ Ω) : _root_.segment ℝ u v ⊆ retained T m := by
  intro y hy
  have ho := hs hy
  rw [segment_eq_image] at hy
  obtain ⟨r,hr,rfl⟩ := hy
  rcases hr.1.eq_or_lt with e|h
  · simp only [← e,zero_smul,sub_zero,one_smul,add_zero]
    exact hu
  apply hv _ ho r⁻¹
  rw [ray,show (1-r) • u + r • v - u = r • (v-u) by module,inv_smul_smul₀ h.ne']
  abel

theorem retained_exists (m : Fin T.k) {U : Set (X)} (h : IsOpen U) (hne : U.Nonempty)
    (hu : U ⊆ Ω) : (U ∩ retained T m).Nonempty := by
  obtain ⟨v,hv,h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (h.measure_pos vol6 hne).ne'
    (ae_restrict_of_ae (avoid_double m 0))
  exact ⟨v,hv,h _ (hu hv) 1 (by simp [ray])⟩

theorem dense_retained (m : Fin T.k) : Ω ⊆ closure (retained T m) := by
  intro u hu
  apply _root_.mem_closure_iff.mpr
  intro U hU h
  obtain ⟨x,hx,hg⟩ := retained_exists m (hU.inter open_Ω) ⟨_,h,hu⟩ inter_subset_right
  exact ⟨x,hx.1,hg⟩

theorem convex_retained (m : Fin T.k) {U : Set (X)} (ho : IsOpen U) (hc : Convex ℝ U)
    (hs : U ⊆ Ω) : IsPreconnected (U ∩ retained T m) := by
  intro s t os ot h
  rintro ⟨x,⟨hx,hxg⟩,hxs⟩ ⟨y,⟨hy,hyg⟩,hyt⟩
  obtain ⟨v,hv,h₁,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ho.measure_pos vol6 ⟨x,hx⟩).ne'
    (ae_restrict_of_ae ((avoid_double m x).and (avoid_double m y)))
  have hsub : _root_.segment ℝ x v ∪ _root_.segment ℝ y v ⊆ U ∩ retained T m := by
    exact union_subset (subset_inter (hc.segment_subset hx hv)
      (segment_retained hxg h₁ ((hc.segment_subset hx hv).trans hs)))
      (subset_inter (hc.segment_subset hy hv)
      (segment_retained hyg h₂ ((hc.segment_subset hy hv).trans hs)))
  have hp := (convex_segment x v (𝕜:=ℝ)).isPreconnected.union v (right_mem_segment _ _ _)
    (right_mem_segment ℝ y v) (convex_segment _ _).isPreconnected
  obtain ⟨z,hz,hst⟩ := hp s t os ot (hsub.trans h)
    ⟨x,Or.inl (left_mem_segment _ _ _),hxs⟩ ⟨y,Or.inr (left_mem_segment _ _ _),hyt⟩
  exact ⟨z,hsub hz,hst⟩
theorem connected_retained (m : Fin T.k) :
    IsConnected (retained T m) ∧ Ω ⊆ closure (retained T m) := by
  obtain ⟨v,_,hv⟩ := retained_exists m open_Ω connected_Ω.nonempty (Subset.refl _)
  refine ⟨⟨⟨v,hv⟩,preconnected_dense connected_Ω.isPreconnected (fun _ h => h.1)
    (dense_retained m) ?_⟩,dense_retained m⟩
  intro u hu
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp open_Ω u hu
  exact ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hε,
    convex_retained m Metric.isOpen_ball (convex_ball _ _) hs⟩
end Flows.Billiards3D.Section.Polygon.Visibility
end
