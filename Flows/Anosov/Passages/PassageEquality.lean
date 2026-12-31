module

public import Flows.Anosov.Passages.PassageSymmetry

/-! # Equality of the two mixed partial derivatives -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
variable {u v a b : ℝ × ℝ → ℝ} {x y : ℝ}

/-- Derivative of the horizontal partial of the first component.
Apply the projected tangent argument with exchanged axes. -/
theorem Slopes.first_mixed (h : Slopes u v a b x y) :
    HasDerivAt (fun t => dx u (x,t))
      ((dx a (x,y)*dy v (x,y) + a (x,y)*dy b (x,y)*dx u (x,y)) /
        (1-b (x,y)*a (x,y))) y := by
  have he := h.swap_axes.second_mixed
  rw [value,(swap h.stable).2.2,(swap h.second).2.1,(swap h.unstable).2.1,
    (swap h.first).2.2,Function.comp_apply,Function.comp_apply,Prod.swap_prod_mk,
    mul_comm (a (x,y)) (b (x,y))] at he
  apply he.congr_of_eventuallyEq
  have ht : Tendsto (fun t => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (h.first.eventually (by simp))] with t hu
  exact (swap hu).2.2.symm

/-- Equality for the second component.
Differentiate the horizontal slope relation using the first component identity. -/
theorem Slopes.equal (h : Slopes u v a b x y) :
    HasDerivAt (fun t => dy v (t,y)) (value u v a b (x,y)) x ∧
    HasDerivAt (fun t => dx v (x,t)) (value u v a b (x,y)) y := by
  refine ⟨h.second_mixed,?_⟩
  have he := (partials h.unstable).2.1.mul h.first_mixed
  have ht : Tendsto (fun t => (x,t)) (𝓝 y) (𝓝 (x,y)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hh : (fun t => dx v (x,t)) =ᶠ[𝓝 y] (fun t => b (x,t)) * fun t => dx u (x,t) :=
    ht.eventually h.horizontal
  apply HasDerivAt.congr_of_eventuallyEq _ hh
  convert he using 1
  have hn := h.transverse
  unfold value
  field_simp
  ring

end Flows.Anosov.Passage.Mixed
