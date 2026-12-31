module

public import Flows.Anosov.Plante.PlantePlaneExtend

/-! # Signed inverse charts -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane.Centered
variable {X : Type} [MetricSpace X]

variable (D : Centered X)

/-- Frame.
Pair a point with a sign choice for its centered chart. -/
abbrev Frame (X : Type) := X × Sign

/-- Signed chart.
Precompose the inverse chart with the reflection. -/
def tile (p : Frame X) : OpenPartialHomeomorph E X :=
  (turn p.2).transOpenPartialHomeomorph (D.chart p.1)

/-- Signed coordinates.
Evaluate the composite map. -/
theorem tile_apply (p : Frame X) (u : E) :
    D.tile p u = D.chart p.1 (flip p.2 u) := rfl

/-- Common radius.
Reflections preserve the centered ball. -/
theorem inside (p : Frame X) : ball 0 D.r ⊆ (D.tile p).source := by
  intro u hu
  apply D.domain
  change flip p.2 u ∈ ball 0 D.r
  rwa [mem_ball,dist_zero_right,norm_flip,← dist_zero_right,← mem_ball]

/-- Origin in the domain.
Use the positive radius. -/
theorem zero_mem (p : Frame X) : (0:E) ∈ (D.tile p).source :=
  D.inside p (mem_ball_self D.pos)

/-- Base point.
The origin maps to the center of the chart. -/
@[simp] theorem tile_zero (p : Frame X) : D.tile p 0 = p.1 := by
  rw [D.tile_apply,flip_zero,D.origin]

/-- Local injectivity.
Restrict injectivity to the common ball. -/
theorem injective (p : Frame X) : InjOn (D.tile p) (ball 0 D.r) :=
  (D.tile p).injOn.mono (D.inside p)

/-- Signed overlap.
Combine reflection signs with the original transition. -/
theorem tile_change {p q : Frame X} {u v : E} (hu : u ∈ (D.tile p).source)
    (hv : v ∈ (D.tile q).source) (he : D.tile p u = D.tile q v) :
    ∃ s : Sign, ∀ᶠ t in 𝓝 (0:E), D.tile p (u+t) = D.tile q (v+flip s t) := by
  obtain ⟨s,hs⟩ := D.overlap p.1 q.1 (flip p.2 u) (flip q.2 v) hu hv he
  refine ⟨times q.2 (times s p.2),?_⟩
  filter_upwards [(tendsto_flip p.2).eventually hs] with t ht
  rw [tile_apply,tile_apply,flip_add,flip_add,flip_times,flip_flip,flip_times]
  exact ht

/-- Uniqueness of the frame.
Compare base points and then the two signs near zero. -/
theorem frame_eq {p q : Frame X} (h : D.tile p =ᶠ[𝓝 (0:E)] D.tile q) : p = q := by
  have he := h.eq_of_nhds
  rw [tile_zero,tile_zero] at he
  refine Prod.ext he (sign_eq ?_)
  have hx : (0:E) ∈ (D.chart q.1).source := D.domain _ (mem_ball_self D.pos)
  have hu := (D.chart q.1).open_source.mem_nhds hx
  filter_upwards [h,(tendsto_flip p.2) hu,(tendsto_flip q.2) hu] with t ht h₁ h₂
  exact (D.chart q.1).injOn h₁ h₂ (by rwa [tile_apply,tile_apply,he] at ht)

end Flows.Anosov.Plane.Centered
