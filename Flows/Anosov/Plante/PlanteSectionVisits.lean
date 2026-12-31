module

public import Flows.Anosov.Plante.PlanteSupport

/-! # Visits to open subsets of the section -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}

/-- Open tube.
Project nearby points onto the given open subset by short times. -/
theorem tube {U : Set (G.level 0)} (hu : IsOpen U) (hn : U.Nonempty) :
    ∃ V : Set M, IsOpen V ∧ V.Nonempty ∧
      ∀ p ∈ V, ∃ s : ℝ, |s| < 1 ∧ ∃ x ∈ U, A.act s p = x.val := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,hi⟩ := F.covers x.val
  have hh : ∀ᶠ p in 𝓝 x.val, ∃ s : ℝ, |s| < 1 ∧ ∃ y ∈ U, A.act s p = y.val := by
    have h₁ : |G.shift x i x.val| < 1 := by rw [shift,sub_self,G.time_zero,abs_zero]; norm_num
    have h₂ : G.project hi x.val ∈ U := by rwa [G.project_self hi]
    filter_upwards [(F.openU i).mem_nhds hi,
      (G.shift_continuous x hi).abs (gt_mem_nhds h₁),
      (G.project_continuous hi hi) (hu.mem_nhds h₂)] with p hp hs hy
    exact ⟨_,hs,_,hy,(G.project_eq hi hp).symm⟩
  obtain ⟨V,hV,ho,hx'⟩ := _root_.mem_nhds_iff.mp hh
  exact ⟨V,ho,⟨_,hx'⟩,fun _ hp => hV hp⟩

/-- Long forward visits.
Use mixing between tubes and adjust the endpoints to the section. -/
theorem forward_visits (ht : A.TopMixing) {U V : Set (G.level 0)}
    (hu : IsOpen U) (hn : U.Nonempty) (hv : IsOpen V) (hm : V.Nonempty) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ x ∈ U, G.moveInt n x ∈ V := by
  obtain ⟨U',ho,h₁,h₂⟩ := tube hu hn
  obtain ⟨V',hp,h₃,h₄⟩ := tube hv hm
  obtain ⟨T,hT⟩ := ht U' V' ho h₁ hp h₃
  let t := max T (N+2:ℝ)
  obtain ⟨p,hp',hq⟩ := hT t (le_max_left _ _)
  obtain ⟨s,hs,x,hx,he⟩ := h₂ p hp'
  obtain ⟨u,hu',y,hy,hf⟩ := h₄ _ hq
  have ha : (N:ℝ) ≤ u+t-s := by
    rw [abs_lt] at hs hu'
    linarith [show (N:ℝ)+2 ≤ t from le_max_right _ _]
  have hb : A.act (u+t-s) x.val = y.val := by rw [← he,A.add,sub_add_cancel,← A.add,hf]
  obtain ⟨n,he'⟩ := (G.return_iff x.property (u+t-s)).mp (hb.symm ▸ y.property)
  have h := (G.elapsed_bounds x.val ((Nat.cast_nonneg N).trans ha)).1
  rw [he',G.elapsed_zero,sub_zero,sub_zero] at h
  have hn' : (N:ℤ) ≤ n := by exact_mod_cast ha.trans h
  have hk : G.time x.val n = u+t-s :=
    (G.elapsed_strict x.val).injective ((G.time_spec x.val n).trans he'.symm)
  refine ⟨n.toNat,by omega,x,hx,?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  have hxy : G.moveInt n x = y := by
    apply Subtype.ext
    change A.act (G.time x.val n) x.val = y.val
    rwa [hk]
  rwa [hxy]

/-- Long visits in both directions.
Reverse the roles of the two open sets for backward visits. -/
theorem section_visits (a : Axis) (ht : A.TopMixing) {U V : Set (G.level 0)}
    (hu : IsOpen U) (hn : U.Nonempty) (hv : IsOpen V) (hm : V.Nonempty) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ x ∈ U, G.moveInt (a.step n) x ∈ V := by
  cases a
  · exact forward_visits ht hu hn hv hm N
  obtain ⟨n,h,x,hx,hy⟩ := forward_visits ht hv hm hu hn N
  refine ⟨n,h,_,hy,?_⟩
  rwa [Axis.step,moveInt_add,neg_add_cancel,moveInt_zero]

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
