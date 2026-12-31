module

public import Flows.Anosov.Plante.PlantePlaneRefine

/-! # Development from a single frame -/

@[expose] public section
open Set Filter Metric Function
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane.Centered
variable {X : Type} [MetricSpace X] (D : Centered X)
    {p q : Frame X} {u v : E} {m n : ℕ}

/-- Commutation of short translations.
Combine the two steps in either order. -/
theorem step_commute (hu : u ∈ ball 0 D.r) (hv : v ∈ ball 0 D.r)
    (hw : u+v ∈ ball 0 D.r) : Function.Commute (D.step v) (D.step u) := by
  intro p
  rw [← D.step_add p hu hv hw,add_comm,D.step_add p hv hu (by rwa [add_comm])]

/-- Identity displacement.
Reduce to a short step. -/
@[simp] theorem move_zero (p : Frame X) : D.move 0 p = p := by
  rw [D.short (mem_ball_self D.pos),D.step_zero]

/-- Translation action.
Use a common subdivision with commuting short steps. -/
theorem move_add (u v : E) (p : Frame X) :
    D.move (u+v) p = D.move v (D.move u p) := by
  obtain ⟨n,hu,hv,hw⟩ := ((D.small u).and ((D.small v).and (D.small (u+v)))).exists
  rw [D.move_eq hu,D.move_eq hv,D.move_eq hw,subdivide,part_add]
  rw [part_add] at hw
  have he : D.step (part n u + part n v) = D.step (part n v) ∘ D.step (part n u) :=
    funext fun p => D.step_add p hu hv hw
  rw [he,(D.step_commute hu hv hw).comp_iterate]
  rfl

/-- Development.
Read the base point reached by translating a frame. -/
def develop (p : Frame X) (u : E) := (D.move u p).1

/-- Development at zero.
Use the identity displacement. -/
@[simp] theorem dev_zero (p : Frame X) : D.develop p 0 = p.1 := by
  rw [develop,move_zero]

/-- Translation of the initial frame.
Apply the action identity. -/
theorem dev_shift (p : Frame X) (u v : E) :
    D.develop p (u+v) = D.develop (D.move u p) v := by
  rw [develop,move_add,develop]

/-- Local formula on a ball.
Use the signed chart for short displacements. -/
theorem dev_short (p : Frame X) (hu : u ∈ ball 0 D.r) :
    D.develop p u = D.tile p u := by
  rw [develop,D.short hu,D.step_base p hu]

/-- Local formula at zero.
Restrict to the neighborhood of the origin. -/
theorem dev_mem (p : Frame X) :
    ∀ᶠ u in 𝓝 (0:E), D.develop p u = D.tile p u :=
  (isOpen_ball.eventually_mem (mem_ball_self D.pos)).mono fun _ h => D.dev_short p h

/-- Local formula at any point.
Translate the initial frame to the prescribed point. -/
theorem dev_local (p : Frame X) (u : E) :
    ∀ᶠ v in 𝓝 u, D.develop p v = D.tile (D.move u p) (v-u) := by
  filter_upwards [(sub_self_limit u).eventually (D.dev_mem (D.move u p))] with v hv
  rwa [← dev_shift,add_sub_cancel] at hv

/-- Continuity of development.
Use the local chart formula. -/
theorem dev_continuous (p : Frame X) : Continuous (D.develop p) := by
  rw [continuous_iff_continuousAt]
  intro u
  have h : ContinuousAt (fun v => D.tile (D.move u p) (v-u)) u := by
    exact ((D.tile _).continuousAt (by rw [sub_self]; exact D.zero_mem _)).comp
      (f := fun v => v-u) (continuousAt_id.sub continuousAt_const)
  exact h.congr (EventuallyEq.symm (D.dev_local p u))

/-- Injectivity on small balls.
Translate each ball to the common chart domain. -/
theorem dev_injective (p : Frame X) (u : E) : InjOn (D.develop p) (ball u D.r) := by
  intro v hv w hw he
  rw [mem_ball,dist_eq_norm,← dist_zero_right,← mem_ball] at hv hw
  have h (v : E) (hv : v-u ∈ ball 0 D.r) :
      D.develop p v = D.tile (D.move u p) (v-u) := by
    rw [← D.dev_short _ hv,← dev_shift,add_sub_cancel]
  rw [h v hv,h w hw] at he
  exact sub_left_injective (D.injective _ hv hw he)

end Flows.Anosov.Plane.Centered
