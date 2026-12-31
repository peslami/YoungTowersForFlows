module

public import Flows.Anosov.Geometry.Bridge
public import Flows.Anosov.Geometry.CurveSolve

/-! # Flow from a transverse coordinate disk -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Normal
open Flows.Anosov.Charts
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {p : M} {x : Coordinates} {η t : ℝ}

/-- Generator in coordinates.
Express the generator in the chart tangent space. -/
def velocity (A : Flow M) (b : Chart M) (y : Coordinates) : Coordinates :=
  coords b (b.symm y) (A.X (b.symm y))

/-- Trajectory in coordinates.
Start at the point with the prescribed coordinates. -/
def trajectory (A : Flow M) (b : Chart M) (y : Coordinates) (t : ℝ) :=
  b (A.act t (b.symm y))

/-- Flow from a disk.
Fix the initial height and vary the two disk coordinates and time. -/
def diskFlow (A : Flow M) (b : Chart M) (h : ℝ) (y : Coordinates) :=
  trajectory A b (y.1,h) y.2

/-- Regularity of the generator in coordinates.
Use the tangent map of the chart. -/
theorem velocity_regular (A : Flow M) (hb : Smooth b) (hx : x ∈ b.target) :
    ContDiffAt ℝ 2 (velocity A b) x := by
  have hv := generator_regular A hb hb (z := (x,0)) (t := 0) hx
    (by simpa only [A.zero] using b.map_target hx)
  have h₁ := hv.comp x (f := fun y => (y,(0:ℝ))) (contDiffAt_id.prodMk contDiffAt_const)
  apply h₁.congr_of_eventuallyEq
  exact Eventually.of_forall fun y => congrArg (fun q : M =>
    (show Coordinates from coords b q (A.X q))) (A.zero (b.symm y)).symm

/-- Derivative of a trajectory.
Apply the chain rule to the integral curve of the generator. -/
theorem trajectory_deriv (A : Flow M) (hb : Smooth b) (ht : A.act t p ∈ b.source) :
    HasDerivAt (fun s => b (A.act s p))
      (show Coordinates from coords b (A.act t p) (A.X (A.act t p))) t := by
  have h := A.trajectories p t
  have h₀ := (hb.1.contMDiffAt (b.open_source.mem_nhds ht)).mdifferentiableAt (by decide)
  have hd := h₀.comp t h.mdifferentiableAt
  have he := mfderiv_comp_apply t h₀ h.mdifferentiableAt 1
  rw [mfderiv_eq_fderiv,h.mfderiv] at he
  have he' : fderiv ℝ (b ∘ fun t => A.act t p) t 1 =
      (show Coordinates from coords b (A.act t p) (A.X (A.act t p))) := by
    refine he.trans ?_
    change mfderiv I₃ Iᶜ b _ ((1:ℝ) • A.X _) = _
    rw [one_smul]
    rfl
  rw [← he']
  exact (mdifferentiableAt_iff_differentiableAt.mp hd).hasFDerivAt.hasDerivAt

/-- Local family in coordinates.
Restrict the time and initial point so the images stay in the chart. -/
theorem trajectories (A : Flow M) (hb : Smooth b) (hx : x ∈ b.target) :
    LocalFlow.IntegralCurves (velocity A b) (trajectory A b) x := by
  have hc : ContinuousAt (fun z : Coordinates × ℝ => A.act z.2 (b.symm z.1)) (x,0) :=
    A.joint.continuousAt.comp (f := fun z : Coordinates × ℝ => (z.2,b.symm z.1))
      (continuousAt_snd.prodMk ((b.symm.continuousAt hx).comp continuousAt_fst))
  have hs : A.act 0 (b.symm x) ∈ b.source := by rw [A.zero]; exact b.map_target hx
  refine ⟨(b.continuousAt hs).comp (f := fun z : Coordinates × ℝ => A.act z.2 (b.symm z.1)) hc,?_⟩
  filter_upwards [hc.eventually (b.open_source.mem_nhds hs),
    continuousAt_fst (b.open_target.mem_nhds hx)] with z hz hz'
  constructor
  · rw [trajectory,A.zero,b.right_inv hz']
  · unfold trajectory velocity
    rw [b.left_inv hz]
    exact trajectory_deriv A hb hz

/-- Regularity of the flow from a disk.
Apply the joint regularity estimate for integral curves at the initial time. -/
theorem disk_regular (A : Flow M) (hb : Smooth b) (hx : x ∈ b.target)
    (he : 0 < η) (he' : η ≤ 1) :
    HolderDerivative η (diskFlow A b x.2) (x.1,0) := by
  have h := (trajectories A hb hx).regular
    (HolderDerivative.of_two he.le he' (velocity_regular A hb hx)) he he'
  have h₁ : ContDiffAt ℝ 2 (fun z : Coordinates => ((z.1,x.2),z.2)) (x.1,0) :=
    (contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd
  exact HolderDerivative.comp (f := fun z : Coordinates => ((z.1,x.2),z.2))
    (g := Function.uncurry (trajectory A b)) h
    (HolderDerivative.of_two he.le he' h₁) he.le

end Flows.Anosov.Flow.Normal
