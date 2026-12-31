module

public import Flows.Anosov.Passages.PassageJoint
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.Ring

/-! # Difference quotients projected along the unstable direction -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
variable {u v b : ℝ × ℝ → ℝ} {x y z : ℝ}

/-- Projected quotient.
Remove the first component multiplied by the horizontal slope. -/
def projected (u v b : ℝ × ℝ → ℝ) (y z x : ℝ) :=
  quotient v y z x - b (x,y) * quotient u y z x

/-- Derivative of the projected quotient.
Use the slope difference and the derivative of the projection. -/
def projectedDx (u b : ℝ × ℝ → ℝ) (y z x : ℝ) :=
  quotient b y z x * dx u (x,z) - dx b (x,y) * quotient u y z x

/-- Horizontal differentiation.
Cancel the terms using the horizontal slope equations. -/
theorem projected_deriv (hu : ContDiffAt ℝ 1 u (x,y)) (hu' : ContDiffAt ℝ 1 u (x,z))
    (hv : ContDiffAt ℝ 1 v (x,y)) (hv' : ContDiffAt ℝ 1 v (x,z))
    (hb : ContDiffAt ℝ 1 b (x,y))
    (hy : dx v (x,y) = b (x,y) * dx u (x,y)) (hz : dx v (x,z) = b (x,z) * dx u (x,z)) :
    HasDerivAt (projected u v b y z) (projectedDx u b y z x) x := by
  have ha := ((partials hu').1.sub (partials hu).1).div_const (z-y)
  have hc := ((partials hv').1.sub (partials hv).1).div_const (z-y)
  have he := hc.sub ((partials hb).1.mul ha)
  rw [hy,hz] at he
  convert he using 1 <;> try rfl
  simp only [projectedDx,quotient,Pi.sub_apply]
  ring

/-- Pointwise limit.
Apply convergence of both difference quotients. -/
theorem projected_limit (hu : ContDiffAt ℝ 1 u (x,y)) (hv : ContDiffAt ℝ 1 v (x,y))
    (b : ℝ × ℝ → ℝ) :
    Tendsto (fun z => projected u v b y z x) (𝓝[>] y)
      (𝓝 (dy v (x,y) - b (x,y) * dy u (x,y))) :=
  (quotient_limit hv).sub ((quotient_limit hu).const_mul _)

end Flows.Anosov.Passage.Mixed
