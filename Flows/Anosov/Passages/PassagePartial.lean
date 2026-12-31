module

public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Directional derivatives in the label plane -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
variable {f : ℝ × ℝ → ℝ} {x y : ℝ}

/-- Horizontal partial derivative.
Evaluate the differential in the first coordinate direction. -/
def dx (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ f p (1,0)
/-- Vertical partial derivative.
Evaluate the differential in the second coordinate direction. -/
def dy (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) := fderiv ℝ f p (0,1)

/-- Partial derivatives along coordinate lines.
Restrict the differential to each unit direction. -/
theorem partials (hf : ContDiffAt ℝ 1 f (x,y)) :
    HasDerivAt (fun t => f (t,y)) (dx f (x,y)) x ∧
    HasDerivAt (fun t => f (x,t)) (dy f (x,y)) y ∧
    ContinuousAt (dx f) (x,y) ∧ ContinuousAt (dy f) (x,y) := by
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hc := hf.continuousAt_fderiv one_ne_zero
  refine ⟨?_,?_,hc.clm_apply continuousAt_const,hc.clm_apply continuousAt_const⟩
  · exact hd.comp_hasDerivAt x ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y))
  exact hd.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id' y))

/-- Vertical difference quotient.
Vary the second coordinate at the given first coordinate. -/
def quotient (f : ℝ × ℝ → ℝ) (y v x : ℝ) := (f (x,v)-f (x,y))/(v-y)

/-- Limit at a fixed first coordinate.
Apply the one-sided derivative identity. -/
theorem quotient_limit (hf : ContDiffAt ℝ 1 f (x,y)) :
    Tendsto (fun v => quotient f y v x) (𝓝[>] y) (𝓝 (dy f (x,y))) := by
  apply ((partials hf).2.1.tendsto_slope.mono_left (nhdsGT_le_nhdsNE y)).congr'
  exact Eventually.of_forall fun v => slope_def_field _ _ _

end Flows.Anosov.Passage.Mixed
