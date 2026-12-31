module

public import Flows.Anosov.Equilibrium.AppendixWeakSlices

/-! # Reading the integral on each translated transversal -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Multiplication of three exponential factors. -/
theorem three_weights {c : ℝ} (hc : 0 < c) (a b d : ℝ) :
    ENNReal.ofReal (exp a) * (ENNReal.ofReal (exp b) * ENNReal.ofReal (c * exp d)) =
      ENNReal.ofReal (c * exp (a+d+b)) := by
  simp only [exp_add,mul_assoc,ENNReal.ofReal_mul hc.le,ENNReal.ofReal_mul (exp_pos _).le]
  ac_rfl

/-- Independence of the first label.
At fixed time integrate the conditional unstable weight and then the stable
measure. After changing to center labels the integrand is the strong density. -/
theorem weak_integral (hj : j ∈ labels U) {c : ℝ} (hc : 0 < c) (t : ℝ) (S : Set Coordinates)
    (E : A.backward.LiftedArc H.G.a (labels U) (fun y => A.act t ((outer_origin U).oS j y)))
    {ν : ℝ → Measure ℝ} (hν : H.WeakSlices U j t ν) :
    weakIntegral U φ P c j t S (E.mass H.G.ha φ P H.G.r) ν =
      ∫⁻ y, ∫⁻ x, S.indicator (fun z => ENNReal.ofReal (strongDensity U φ P c z))
        ((x,y),t) ∂H.first U ∂H.second U := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  unfold weakIntegral
  dsimp only
  rw [H.weak_vertical hj t E]
  apply lintegral_congr_ae
  have hm : MeasurableSet (labels U) := measurableSet_closedBall
  filter_upwards [(H.axes U).E.supported hm H.G.ha φ P H.G.r] with y hy
  obtain ⟨D,hd⟩ := hν y hy
  rw [hd,H.F.horizontal_integral H.forward hφ hα H.unstable H.stable hy (H.axes U).D D,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [(H.axes U).D.supported hm H.F.ha φ P H.F.r] with x hx
  by_cases hz : ((x,y),t) ∈ S
  · rw [indicator_of_mem hz,indicator_of_mem hz,three_weights hc,
      strong_eq_weight (U := U) hφ hα ⟨hx,hy⟩,weak_cost hj hx hy hφ hα P t]
  rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero,mul_zero]

end ProductFamilies
end Flows.Anosov.Equilibrium
