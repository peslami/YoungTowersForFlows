module

public import Flows.Anosov.Orientation.OrientationDistance
public import Mathlib.Topology.Homotopy.Lifting

/-! # Lifting the entire action -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Orientation.Sheet
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [IsManifold I₃ 1 M]
    (A : Flow M)

/-- Orbit homotopy.
Run the projected orbit up to a variable fraction of the given time. -/
def track : C(unitInterval × (ℝ × Sheet M),M) :=
  ⟨fun u => A.act (u.1.val * u.2.1) u.2.2.base,A.joint.comp
    (((continuous_subtype_val.comp continuous_fst).mul continuous_snd.fst).prodMk
      (projection.continuous.comp continuous_snd.snd))⟩

/-- Initial map.
Retain the initial point of the lifted orbit. -/
def start : C(ℝ × Sheet M,Sheet M) := ⟨Prod.snd,continuous_snd⟩

/-- Initial projection.
Use the action at zero. -/
theorem begins (p : ℝ × Sheet M) : track A (0,p) = base (start p) := by
  change A.act (0*p.1) p.2.base = p.2.base
  rw [zero_mul,A.zero]

/-- Lifted homotopy.
Lift all orbit segments continuously from the initial sheet. -/
def tracks : C(unitInterval × (ℝ × Sheet M),Sheet M) :=
  letI := A.compact
  covering.liftHomotopy (track A) start (begins A)

/-- Projection of lifted segments.
Use the defining equation for the lifted homotopy. -/
theorem tracks_proj (t : unitInterval) (p : ℝ × Sheet M) :
    base (tracks A (t,p)) = A.act (t.val*p.1) p.2.base := by
  let := A.compact
  exact congrFun (covering.liftHomotopy_lifts (track A) start (begins A)) (t,p)

/-- Lifted action.
Take the final point of the lifted segment. -/
def act (t : ℝ) (x : Sheet M) := tracks A (1,t,x)

/-- Intertwining.
Evaluate the projection identity at the terminal parameter. -/
theorem act_proj (t : ℝ) (x : Sheet M) : base (act A t x) = A.act t x.base := by
  unfold act
  rw [tracks_proj]
  exact congrArg (fun u => A.act u x.base) (one_mul _)

/-- Joint continuity.
Restrict the continuous lift to the terminal parameter. -/
theorem joint : Continuous (Function.uncurry (act A)) :=
  (tracks A).continuous.comp (continuous_const.prodMk continuous_id)

/-- Action at zero.
Use uniqueness of the lift of a constant curve. -/
theorem zero (x : Sheet M) : act A 0 x = x := by
  let := A.compact
  have hc : Continuous (fun s => tracks A (s,0,x)) :=
    (tracks A).continuous.comp (continuous_id.prodMk continuous_const)
  have he : base ∘ (fun s => tracks A (s,0,x)) = base ∘ (fun _ => x) := by
    funext s
    simp only [Function.comp_apply,tracks_proj,mul_zero,A.zero]
  exact congrFun (covering.eq_of_comp_eq hc continuous_const he 0
    (covering.liftHomotopy_zero (track A) start (begins A) (0,x))) 1

/-- Action law.
Use uniqueness of lifts with common starting point. -/
theorem add (s t : ℝ) (x : Sheet M) : act A s (act A t x) = act A (s+t) x := by
  let := A.compact
  have hc : Continuous (fun u => act A u (act A t x)) :=
    (joint A).comp (continuous_id.prodMk continuous_const)
  have hd : Continuous (fun u => act A (u+t) x) :=
    (joint A).comp (f := fun u : ℝ => (u+t,x)) (by fun_prop)
  have he : base ∘ (fun u => act A u (act A t x)) = base ∘ (fun u => act A (u+t) x) := by
    funext u
    simp only [Function.comp_apply,act_proj,A.add]
  exact congrFun (covering.eq_of_comp_eq hc hd he 0 (by rw [zero,zero_add])) s

end Flows.Anosov.Orientation.Sheet
