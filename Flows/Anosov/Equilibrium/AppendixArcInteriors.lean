module

public import Flows.Anosov.Equilibrium.AppendixHolonomyFormula

/-! # Interior and endpoints of an arc -/

@[expose] public section
open Set Real Metric Filter MeasureTheory Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {f : ℝ → ℝ} {W V : Set ℝ}

/-- Interior labels.
A continuous injection carries each two-sided interval across its middle point. -/
theorem map_interiors (hf : MapsTo f W V) (hc : ContinuousOn f W) (hi : InjOn f W) :
    MapsTo f (interior W) (interior V) := by
  intro x hx
  obtain ⟨a,b,hm,hb,h⟩ := exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)
  rw [← mem_interior_iff_mem_nhds,interior_Icc] at hb
  obtain ⟨ha,hb⟩ := hb
  have hab := ha.le.trans hb.le
  have h₁ := left_mem_Icc.mpr hab
  have h₂ := right_mem_Icc.mpr hab
  have hs : f '' Icc a b ⊆ V := (hf.mono_left h).image_subset
  rw [mem_interior_iff_mem_nhds]
  rcases (hc.mono h).strictMonoOn_of_injOn_Icc' hab (hi.mono h) with k|k
  · exact mem_of_superset (Icc_mem_nhds (k h₁ hm ha) (k hm h₂ hb))
      ((intermediate_value_Icc hab (hc.mono h)).trans hs)
  exact mem_of_superset (Icc_mem_nhds (k hm h₂ hb) (k h₁ hm ha))
    ((intermediate_value_Icc' hab (hc.mono h)).trans hs)

/-- Endpoint labels.
Each omitted label is either the least or the greatest element. -/
theorem countable_endpoints (h : OrdConnected W) : (W \ interior W).Countable := by
  have hl : {x | IsLeast W x}.Subsingleton := fun _ hx _ hy => IsLeast.unique hx hy
  have hr : {x | IsGreatest W x}.Subsingleton := fun _ hx _ hy => IsGreatest.unique hx hy
  apply (hl.countable.union hr.countable).mono
  rintro x ⟨hx,he⟩
  change IsLeast W x ∨ IsGreatest W x
  by_cases ha : ∃ a ∈ W, a < x
  · obtain ⟨a,ha,hax⟩ := ha
    refine Or.inr ⟨hx,fun b hb => le_of_not_gt fun hxb => he ?_⟩
    exact mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (Icc_mem_nhds hax hxb) (h.out ha hb))
  exact Or.inl ⟨hx,fun a h' => le_of_not_gt fun h'' => ha ⟨a,h',h''⟩⟩

end Flows.Anosov.Flow.LeafDistance
