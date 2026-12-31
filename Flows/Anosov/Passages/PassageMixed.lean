module

public import Flows.Anosov.Passages.PassageProjectedLimit
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Tactic.FieldSimp

/-! # Recovering a mixed derivative from transverse slopes -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
variable {u v a b : ℝ × ℝ → ℝ} {x y : ℝ}

/-- Slope equations.
Relate the two coordinate derivatives by transverse stable and unstable slopes. -/
structure Slopes (u v a b : ℝ × ℝ → ℝ) (x y : ℝ) : Prop where
  first : ContDiffAt ℝ 1 u (x,y)
  second : ContDiffAt ℝ 1 v (x,y)
  stable : ContDiffAt ℝ 1 a (x,y)
  unstable : ContDiffAt ℝ 1 b (x,y)
  transverse : 1 - b (x,y)*a (x,y) ≠ 0
  vertical : ∀ᶠ p in 𝓝 (x,y), dy u p = a p * dy v p
  horizontal : ∀ᶠ p in 𝓝 (x,y), dx v p = b p * dx u p

/-- Mixed derivative formula.
Divide the expression in first derivatives by the transversality factor. -/
def value (u v a b : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  (dy b p * dx u p + b p * dx a p * dy v p) / (1 - b p * a p)

/-- Derivative of the vertical partial.
Differentiate the projected vertical tangent and divide by the nonzero factor. -/
theorem Slopes.second_mixed (h : Slopes u v a b x y) :
    HasDerivAt (fun t => dy v (t,y)) (value u v a b (x,y)) x := by
  have hb := (partials h.unstable).1
  have ha := (partials h.stable).1
  have hg := (hasDerivAt_const x (1:ℝ)).sub (hb.mul ha)
  have hp := projected_tangent h.first h.second h.unstable h.horizontal
  have hd := hp.div hg h.transverse
  have he : (fun t => dy v (t,y)) =ᶠ[𝓝 x]
      (fun t => dy v (t,y)-b (t,y)*dy u (t,y)) /
      ((fun _ => (1:ℝ)) - (fun t => b (t,y)) * (fun t => a (t,y))) := by
    have ht : Tendsto (fun t => (t,y)) (𝓝 x) (𝓝 (x,y)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually h.vertical,hg.continuousAt.eventually_ne h.transverse]
      with t hv hn
    simp only [Pi.div_apply,Pi.sub_apply,Pi.mul_apply] at hn ⊢
    rw [hv,eq_div_iff hn]
    ring
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert hd using 1
  simp only [value,Pi.sub_apply,Pi.mul_apply,h.vertical.self_of_nhds]
  have hn := h.transverse
  field_simp
  ring

end Flows.Anosov.Passage.Mixed
