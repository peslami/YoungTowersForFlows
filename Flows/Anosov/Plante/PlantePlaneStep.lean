module

public import Flows.Anosov.Plante.PlantePlaneTile
public import Mathlib.Analysis.Normed.Module.Convex

/-! # Continuation by a short translation -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane.Centered
variable {X : Type} [MetricSpace X] (D : Centered X)
    {p q : Frame X} {u v : E}

/-- Continuation at a nearby point.
Choose the signs that keep the translated coordinates unchanged. -/
theorem continuation (p : Frame X) (hu : u ∈ ball 0 D.r) :
    ∃ q : Frame X, ∀ᶠ t in 𝓝 (0:E), D.tile p (u+t) = D.tile q t := by
  let x := D.tile p u
  obtain ⟨s,hs⟩ := D.overlap p.1 x (flip p.2 u) 0 (D.inside p hu)
    (D.domain x (mem_ball_self D.pos)) (D.origin x).symm
  refine ⟨(x,times s p.2),?_⟩
  filter_upwards [(tendsto_flip p.2).eventually hs] with t ht
  rw [tile_apply,flip_add,ht,zero_add,tile_apply]
  exact congrArg (D.chart x) (flip_times s p.2 t).symm

open scoped Classical in
/-- Short translation.
Select a compatible frame at the translated point. -/
def step (u : E) (p : Frame X) :=
  if h : u ∈ ball 0 D.r then (D.continuation p h).choose else p

/-- Agreement near the new center.
Use the specification of continuation. -/
theorem step_spec (p : Frame X) (hu : u ∈ ball 0 D.r) :
    ∀ᶠ t in 𝓝 (0:E), D.tile p (u+t) = D.tile (D.step u p) t := by
  rw [step,dite_eq_left hu]
  exact (D.continuation p hu).choose_spec

/-- Translated base point.
Evaluate the agreement at zero. -/
theorem step_base (p : Frame X) (hu : u ∈ ball 0 D.r) :
    (D.step u p).1 = D.tile p u := by
  have h := (D.step_spec p hu).self_of_nhds
  rwa [add_zero,tile_zero,eq_comm] at h

/-- Zero translation.
Determine the frame by local coincidence. -/
@[simp] theorem step_zero (p : Frame X) : D.step 0 p = p := by
  apply D.frame_eq
  filter_upwards [D.step_spec p (mem_ball_self D.pos)] with t h
  rwa [zero_add,eq_comm] at h

/-- Agreement on a common ball intersection.
Extend local agreement through a convex domain. -/
theorem step_agreement (p : Frame X) (hu : u ∈ ball 0 D.r)
    (hv : v ∈ ball 0 D.r) (hw : u+v ∈ ball 0 D.r) :
    (fun z => D.tile p (u+z)) =ᶠ[𝓝 v] D.tile (D.step u p) := by
  let S := ball (0:E) D.r ∩ ball (-u) D.r
  have he (x : E) : x ∈ ball (-u) D.r ↔ u+x ∈ ball 0 D.r := by
    rw [mem_ball,dist_eq_norm,sub_neg_eq_add,add_comm,mem_ball,dist_zero_right]
  have h₀ : (0:E) ∈ S := ⟨mem_ball_self D.pos,(he _).mpr (by rwa [add_zero])⟩
  have hs : IsPreconnected S :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  refine Plane.extend (f := fun z => D.tile p (u+z)) (g := D.tile (D.step u p)) hs
    ?_ ?_ ?_ ?_ ⟨0,h₀,D.step_spec p hu⟩ v ⟨hv,(he _).mpr hw⟩
  · intro x hx
    exact ((D.tile p).continuousAt (D.inside _ ((he _).mp hx.2))).comp
      (f := fun z => u+z) (continuousAt_const.add continuousAt_id)
  · intro x hx
    exact (D.tile _).continuousAt (D.inside _ hx.1)
  · intro x hx
    exact ⟨_,isOpen_ball.mem_nhds hx.1,D.injective _⟩
  intro x hx h
  obtain ⟨s,hs⟩ := D.tile_change (D.inside p ((he _).mp hx.2))
    (D.inside (D.step u p) hx.1) h
  refine ⟨s,?_⟩
  simpa only [add_assoc] using hs

/-- Composition of short translations.
Use coincidence of translated charts near their new centers. -/
theorem step_add (p : Frame X) (hu : u ∈ ball 0 D.r)
    (hv : v ∈ ball 0 D.r) (hw : u+v ∈ ball 0 D.r) :
    D.step (u+v) p = D.step v (D.step u p) := by
  apply D.frame_eq
  filter_upwards [D.step_spec p hw,D.step_spec (D.step u p) hv,
    (add_zero_limit v).eventually (D.step_agreement p hu hv hw)] with t h₁ h₂ h₃
  rw [← h₁,← h₂,add_assoc]
  exact h₃

end Flows.Anosov.Plane.Centered
