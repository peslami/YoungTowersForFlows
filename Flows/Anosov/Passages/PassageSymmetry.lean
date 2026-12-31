module

public import Flows.Anosov.Passages.PassageMixed

/-! # Exchange of coordinates and slopes -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage.Mixed
variable {u v a b : ℝ × ℝ → ℝ} {x y : ℝ}

/-- Interchanged derivatives.
Apply the chain rule for the coordinate exchange. -/
theorem swap (h : ContDiffAt ℝ 1 u (x,y)) :
    ContDiffAt ℝ 1 (u ∘ Prod.swap) (y,x) ∧
    dx (u ∘ Prod.swap) (y,x) = dy u (x,y) ∧ dy (u ∘ Prod.swap) (y,x) = dx u (x,y) := by
  have ht : ContDiffAt ℝ 1 (u ∘ Prod.swap) (y,x) :=
    h.comp (f := Prod.swap) (y,x) (contDiff_snd.prodMk contDiff_fst).contDiffAt
  exact ⟨ht,(partials ht).1.unique (partials h).2.1,(partials ht).2.1.unique (partials h).1⟩

/-- Interchanged slope equations.
Swap both components and both coordinate directions. -/
theorem Slopes.swap_axes (h : Slopes u v a b x y) :
    Slopes (v ∘ Prod.swap) (u ∘ Prod.swap) (b ∘ Prod.swap) (a ∘ Prod.swap) y x := by
  refine ⟨(swap h.second).1,(swap h.first).1,(swap h.unstable).1,(swap h.stable).1,?_,?_,?_⟩
  · simpa only [Function.comp_apply,Prod.swap_prod_mk,mul_comm] using h.transverse
  · have ht : Tendsto Prod.swap (𝓝 (y,x)) (𝓝 (x,y)) := continuous_swap.continuousAt
    filter_upwards [ht.eventually h.horizontal,ht.eventually (h.first.eventually (by simp)),
      ht.eventually (h.second.eventually (by simp))] with ⟨s,t⟩ he hu hv
    rw [(swap hv).2.2,(swap hu).2.2]
    exact he
  have ht : Tendsto Prod.swap (𝓝 (y,x)) (𝓝 (x,y)) := continuous_swap.continuousAt
  filter_upwards [ht.eventually h.vertical,ht.eventually (h.first.eventually (by simp)),
    ht.eventually (h.second.eventually (by simp))] with ⟨s,t⟩ he hu hv
  rw [(swap hu).2.1,(swap hv).2.1]
  exact he

end Flows.Anosov.Passage.Mixed
