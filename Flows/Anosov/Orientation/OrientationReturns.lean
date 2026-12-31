module

public import Flows.Anosov.Orientation.OrientationDouble

/-! # Returns on a double cover -/

@[expose] public section
open Set Filter Real Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Double.Lifts
open Flow.Plante
variable {M N : Type} [MetricSpace M] [MetricSpace N]
    [ChartedSpace Space M] [ChartedSpace Space N] {A : Flow M} {B : Flow N}
    {p : Double M N} {U V : Set N}

/-- Passage to one of the two sheets.
Lift a late passage between the projections of the given open sets. -/
theorem passage (h : p.Lifts A B) (ht : A.TopMixing)
    (hu : IsOpen U) (hn : U.Nonempty) (hv : IsOpen V) (hm : V.Nonempty) :
    ∀ᶠ t in atTop, Hit B U V t ∨ Hit B U (p.twin '' V) t := by
  obtain ⟨T,hT⟩ := ht _ _ (p.opened U hu) (hn.image p.proj) (p.opened V hv)
    (hm.image p.proj)
  filter_upwards [eventually_ge_atTop T] with t ht'
  obtain ⟨_,⟨x,hx,rfl⟩,y,hy,he⟩ := hT t ht'
  rw [← h] at he
  rcases (p.fiber _ _).mp he.symm with e|e
  · exact .inl ⟨x,hx,e.symm ▸ hy⟩
  exact .inr ⟨x,hx,y,hy,e.symm⟩

/-- Arbitrarily late returns.
Combine passages using the two possible terminal sheets. -/
theorem returns (h : p.Lifts A B) (ht : A.TopMixing)
    (hu : IsOpen U) (hn : U.Nonempty) (T : ℝ) :
    ∃ t, T ≤ t ∧ Hit B U U t := by
  obtain ⟨s,hs,h₁⟩ := ((eventually_ge_atTop (max T 0)).and (h.passage ht hu hn hu hn)).exists
  rcases h₁ with h₁|⟨x,hx,hx'⟩
  · exact ⟨s,(le_max_left _ _).trans hs,h₁⟩
  let W := U ∩ B.act s ⁻¹' (p.twin '' U)
  have ho : IsOpen W := hu.inter ((p.swap.isOpenMap U hu).preimage (B.spatial s).continuous)
  have hw : W.Nonempty := ⟨x,hx,hx'⟩
  obtain ⟨t,ht',h₂⟩ := ((eventually_ge_atTop T).and (h.passage ht hu hn ho hw)).exists
  rcases h₂ with ⟨y,hy,hy'⟩|⟨y,hy,z,hz,he⟩
  · exact ⟨t,ht',y,hy,hy'.1⟩
  obtain ⟨w,hw',hw''⟩ := hz.2
  refine ⟨s+t,by linarith [le_max_right T 0],y,hy,?_⟩
  rwa [← B.add,← he,h.twin,← hw'',p.twice]

end Flows.Anosov.Double.Lifts
