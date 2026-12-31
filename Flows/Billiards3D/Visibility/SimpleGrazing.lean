import Flows.Billiards3D.Visibility.SimpleAway
/-! # Existence of a ray with a single grazing before its first transverse hit -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Visibility
open Curvature Pencil Passage
local notation "X" => E3 × E3
variable {T : Table} {b c : Label T} {m : Fin T.k} {u v w x : X} {s t : ℝ}

theorem retained_grazing (hT : T.FiniteHorizon) (m : Fin T.k) :
    ∃ u ∈ retained T m, ¬ T.NoTang (out T m u) := by
  by_contra! h
  let A := out T m '' retained T m
  have ha : A ⊆ T.MPos := by
    rintro _ ⟨u,hu,rfl⟩
    exact (out_mem T m hu.1).1
  have hc : ContinuousOn T.F A := by
    rintro _ ⟨u,hu,rfl⟩
    have hp := (out_mem T m hu.1).1
    have hr : RegularPrefix T (out T m u) 1 :=
      (prefix_iff hT hp).mpr (Table.fwd_succ.mpr ⟨h _ hu, Table.fwd_zero _⟩)
    have hh := (regular_transport hT hp hr).2.mono ha
    rwa [Function.iterate_one] at hh
  have hv := (connected_retained m).1.image (out T m)
    ((out_cont T m).mono (fun _ h => h.1))
  have hs := hv.image T.F hc
  have ht : T.F '' A ⊆ T.MPos := by
    rintro _ ⟨y,hy,rfl⟩
    exact Table.F_mem_MPos' hT (Table.M_subset_Omega (Table.MPos_subset_M (ha hy)))
  obtain ⟨v,hv'⟩ := hs.nonempty
  obtain ⟨_,i,d,hi,_⟩ := ht hv'
  have he := lifts_split (b:=(i,d)) hT ht hs.isPreconnected hv' hi
  obtain ⟨u,hu,ho⟩ := away m (T.ctr i d)
  let x := out T m u
  have hm : x ∈ T.MPos := (out_mem T m hu.1).1
  have hf : T.F x ∈ T.onO (i,d) := he (mem_image_of_mem _ (mem_image_of_mem _ hu))
  have hh := Table.hasCol_M hT (Table.MPos_subset_M hm)
  obtain ⟨j,e,hj⟩ := Table.isCol_tau1 hh
  change ‖(T.post x).1 - T.ctr i d‖ = T.radius i at hf
  rw [Table.post_fst hh] at hf
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Table.obstacle_unique hj.2.1 hf)
  have hn := hj.2.2
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hm.1,one_pow,mul_one] at hn
  exact hn.not_ge (add_pos ho hj.1).le

theorem simple_ray (hT : T.FiniteHorizon) (m : Fin T.k) :
    ∃ (x : E3 × E3) (b c : Label T) (s : ℝ), x ∈ T.MPos ∧ x ∈ T.onO (m,0) ∧
      T.IsCol x b.1 b.2 (T.tau1 x) ∧ 0 < s ∧ s < T.tau1 x ∧
      ‖x.1+s • x.2 - T.ctr c.1 c.2‖ = T.radius c.1 ∧
      ⟪x.2,x.1+s • x.2 - T.ctr c.1 c.2⟫ = 0 ∧
      ∀ t ∈ Set.Ioo 0 (T.tau1 x), ∀ d : Label T,
        ‖x.1+t • x.2 - T.ctr d.1 d.2‖ = T.radius d.1 → t = s ∧ d = c := by
  obtain ⟨u,hu,h⟩ := retained_grazing hT m
  have hp := out_mem T m hu.1
  obtain ⟨i,d,hi⟩ := Table.isCol_tau1 (Table.hasCol_M hT (Table.MPos_subset_M hp.1))
  unfold Table.NoTang at h
  push Not at h
  obtain ⟨s,h₀,h₁,j,e,hj,ht⟩ := h
  refine ⟨_,(i,d),(j,e),s,hp.1,hp.2,hi,h₀,h₁,hj,ht,?_⟩
  intro t hu' c hc
  have hs : touches T (out T m u) s (j,e) := ⟨⟨h₀,h₁⟩,hj⟩
  have hg : touches T (out T m u) t c := ⟨hu',hc⟩
  have he : t = s := le_antisymm (le_of_not_gt (hu.2 _ _ _ _ hs hg))
    (le_of_not_gt (hu.2 _ _ _ _ hg hs))
  subst t
  exact ⟨rfl,Table.obstacle_unique hc hs.2⟩
end Flows.Billiards3D.Section.Polygon.Visibility
end
