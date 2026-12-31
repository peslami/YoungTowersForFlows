module

public import Flows.Anosov.Plante.PlantePlaneRigid
public import Mathlib.Tactic.Abel

/-! # Continuation of coincident parametrizations -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane
variable {X : Type} [MetricSpace X] {x y : E} {s : Sign}

/-- Translation from zero.
A vanishing displacement preserves the limit. -/
theorem add_zero_limit (x : E) : Tendsto (fun t => x + t) (𝓝 (0:E)) (𝓝 x) := by
  simpa only [add_zero,id_eq] using (tendsto_id (α := E) (x := 𝓝 0)).const_add x

/-- Subtraction of the center.
Subtract the limiting value from a convergent variable. -/
theorem sub_self_limit (x : E) : Tendsto (fun t => t-x) (𝓝 x) (𝓝 0) := by
  simpa only [sub_self,id_eq] using (tendsto_id (x := 𝓝 x)).sub_const x

/-- Identity sign.
A reflection fixing an open neighborhood preserves both signs. -/
theorem equal_sign (h : ∀ᶠ z in 𝓝 y, z = x + flip s (z-x)) : s = unit := by
  apply sign_eq
  have he := h.self_of_nhds
  filter_upwards [(add_zero_limit y).eventually h] with t ht
  rw [show y+t-x = (y-x)+t by abel,flip_add,← add_assoc,← he] at ht
  exact (add_left_cancel ht).symm

/-- Continuation of coincidence.
Propagate equality of local charts across a connected common domain. -/
theorem extend {f g : E → X} {S : Set E} (hs : IsPreconnected S)
    (hf : ∀ x ∈ S, ContinuousAt f x) (hg : ∀ x ∈ S, ContinuousAt g x)
    (hi : ∀ x ∈ S, ∃ U ∈ 𝓝 x, InjOn g U)
    (h : ∀ x ∈ S, f x = g x →
      ∃ s : Sign, ∀ᶠ t in 𝓝 (0:E), f (x+t) = g (x+flip s t))
    (h₀ : ∃ x ∈ S, f =ᶠ[𝓝 x] g) : ∀ x ∈ S, f =ᶠ[𝓝 x] g := by
  let V := {x | f =ᶠ[𝓝 x] g}
  have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hx =>
    EventuallyEq.eventuallyEq_nhds hx
  obtain ⟨u,hu,he⟩ := h₀
  refine fun _ hx => hs.subset_of_closure_inter_subset hv ⟨u,hu,he⟩ ?_ hx
  rintro x ⟨hc,hx'⟩
  have hw := mem_closure_iff_frequently.mp hc
  have hh := tendsto_nhds_unique_of_frequently_eq (hf x hx').tendsto (hg x hx').tendsto
    (hw.mono fun _ hv => EventuallyEq.eq_of_nhds hv)
  obtain ⟨s,hs⟩ := h x hx' hh
  obtain ⟨U,hU,hg'⟩ := hi x hx'
  have hz : ∀ᶠ y in 𝓝 x, f y = g (x+flip s (y-x)) ∧ y ∈ U ∧ x+flip s (y-x) ∈ U := by
    filter_upwards [(sub_self_limit x).eventually hs,hU,
      ((add_zero_limit x).comp ((tendsto_flip s).comp (sub_self_limit x))) hU]
      with y hy h₁ h₂
    rw [add_sub_cancel] at hy
    exact ⟨hy,h₁,h₂⟩
  obtain ⟨y,hy,hh⟩ := (hw.and_eventually hz.eventually_nhds).exists
  have hv' : ∀ᶠ z in 𝓝 y, z = x+flip s (z-x) := by
    have hh' : f =ᶠ[𝓝 y] g := hy
    filter_upwards [hh,hh'] with z h₁ h₂
    exact hg' h₁.2.1 h₁.2.2 (h₂.symm.trans h₁.1)
  rw [equal_sign hv'] at hs
  change f =ᶠ[𝓝 x] g
  filter_upwards [(sub_self_limit x).eventually hs] with y hy
  simpa only [flip_unit,add_sub_cancel] using hy

end Flows.Anosov.Plane
