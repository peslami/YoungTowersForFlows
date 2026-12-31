module

public import Flows.Anosov.Plante.PlanteGrowth

/-! # Divergence of the total count -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

section
open Square
variable (Q : G.Square)

/-- Plaque contraction.
Apply uniform contraction on the closed coordinate ball. -/
theorem Square.contract (a : Axis) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ Q.region, ∀ y ∈ Q.region, Q.coord a x = Q.coord a y →
      dist (G.moveInt (a.step n) x) (G.moveInt (a.step n) y) < ε := by
  filter_upwards [Q.d.contraction a (isCompact_closedBall _ _) Q.inside
    (convex_closedBall _ _) he] with n hn x hx y hy h
  have ht := hn _ hx.2 _ hy.2 h
  rw [show Q.d.point (Q.d.chart x) = _ from Q.d.chart.left_inv hx.1,
    show Q.d.point (Q.d.chart y) = _ from Q.d.chart.left_inv hy.1] at ht
  exact ht

/-- Separation of two distinct points.
Use contraction to separate their inverse images by labels. -/
theorem Square.separate (a : Axis) (x y : G.level 0) :
    ∀ᶠ n : ℕ in atTop,
      let f := G.moveInt (-(a.step n))
      f x ∈ Q.region → f y ∈ Q.region → Q.coord a (f x) = Q.coord a (f y) → x = y := by
  by_cases h : x = y
  · exact Eventually.of_forall (fun _ _ _ _ => h)
  filter_upwards [Q.contract a (dist_pos.mpr h)] with n hn f hx hy h₁
  have ht := hn _ hx _ hy h₁
  simp only [f,moveInt_add,add_neg_cancel,moveInt_zero] at ht
  exact (lt_irrefl _ ht).elim

end

section
open Cover
variable (B : G.Cover)

/-- Lower bound from a finite subset.
Count preimages of distinct points in the central plaque. -/
theorem Cover.lower (a : Axis) {K : Set (G.level 0)} (hk : K.Finite) (hs : K ⊆ B.base.plaque a) :
    ∀ᶠ n in atTop, K.ncard ≤ B.total a n := by
  have h (Q : G.Square) := (hk.eventually_all).mpr
    (fun x _ => (hk.eventually_all).mpr (fun y _ => Q.separate a x y))
  filter_upwards [(eventually_all_finset B.pieces).mpr (fun Q _ => h Q)]
    with n hn
  let f := G.moveInt (-(a.step n))
  let S := fun Q : G.Square => K ∩ f ⁻¹' Q.region
  have h₁ : K ⊆ ⋃ Q ∈ B.pieces, S Q := by
    intro x hx
    obtain ⟨Q,hQ,hy⟩ := B.full (f x)
    exact mem_iUnion₂.mpr ⟨Q,hQ,hx,Q.core_sub hy⟩
  have h₂ : (⋃ Q ∈ B.pieces, S Q).Finite :=
    B.pieces.finite_toSet.biUnion (fun _ _ => hk.subset inter_subset_left)
  refine ((ncard_le_ncard h₁ h₂).trans (B.pieces.set_ncard_biUnion_le S)).trans
    ((Finset.sum_le_sum ?_).trans (Nat.le_add_left _ _))
  intro Q hQ
  refine ncard_le_ncard_of_injOn (Q.coord a ∘ f) ?_ ?_ (B.base.labels_finite Q a n univ)
  · rintro x ⟨hx,he⟩
    exact ⟨f x,⟨he,by
      change G.moveInt _ (G.moveInt _ x) ∈ B.base.plaque a
      rw [moveInt_add,add_neg_cancel,moveInt_zero]
      exact hs hx,mem_univ _⟩,rfl⟩
  exact fun x hx y hy => hn Q hQ x hx.1 y hy.1 hx.2 hy.2

/-- Divergence of the total count.
Take arbitrarily large finite subsets of the central plaque. -/
theorem Cover.diverges (a : Axis) : Tendsto (B.total a) atTop atTop := by
  apply Filter.tendsto_atTop.2
  intro k
  obtain ⟨K,hs,hk,he⟩ := (B.base.plaque_infinite a).exists_subset_ncard_eq k
  rw [← he]
  exact B.lower a hk hs

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
