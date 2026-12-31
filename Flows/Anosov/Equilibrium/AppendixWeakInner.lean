module

public import Flows.Anosov.Equilibrium.AppendixWeakHolonomy

/-! # Integration over one horizontal plaque -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flows.Anosov.Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A} {a t x y j k : ℝ}

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- Inner unstable integral.
The stable label and time specify the reference point. Restrict the varying
first label to the prescribed slice of the coordinate set. -/
def innerPlaque (U : Passage.Box A) (φ : M → ℝ) (P j : ℝ)
    (ν : ℝ → ℝ → Measure ℝ) (S : Set Coordinates) (z : ℝ × ℝ) :=
  ∫⁻ x, S.indicator (fun w : Coordinates => ENNReal.ofReal
    (exp (A.omegaMinus φ P (A.act w.2 ((outer_origin U).oS j w.1.2)) (plaquePoint U j w) 0)))
    ((x,z.1),z.2) ∂ν z.2 z.1

/-- The inner integral in center labels.
Absorb the stable density at fixed stable label and time. -/
theorem inner_change (hj : j ∈ labels U) {ν : ℝ → ℝ → Measure ℝ}
    (hν : ∀ t, H.WeakSlices U j t (ν t)) {S : Set Coordinates}
    (hl : MapsTo Prod.fst S (labels U ×ˢ labels U)) (z : ℝ × ℝ) :
    weakDensity U φ P j z * innerPlaque U φ P j ν S z =
      ∫⁻ x, S.indicator (fun w => ENNReal.ofReal (strongDensity U φ P 1 w))
        ((x,z.1),z.2) ∂H.first U := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  by_cases hy : z.1 ∈ labels U
  · obtain ⟨D,hD⟩ := hν z.2 z.1 hy
    have hz : z ∈ labels U ×ˢ (univ : Set ℝ) := ⟨hy,mem_univ _⟩
    rw [weakDensity,indicator_of_mem hz,innerPlaque,hD,
      H.F.horizontal_integral H.forward hφ hα H.unstable H.stable hy (H.axes U).D D,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    by_cases hx : ((x,z.1),z.2) ∈ S
    · rw [indicator_of_mem hx,indicator_of_mem hx,← ENNReal.ofReal_mul (exp_pos _).le,
        ← ENNReal.ofReal_mul (exp_pos _).le,
        ← mul_assoc,mul_right_comm,← exp_add,← exp_add,
        strong_eq_weight (U := U) hφ hα (hl hx),one_mul]
      exact congrArg (fun b => ENNReal.ofReal (exp b)) (weak_cost hj (hl hx).1 hy hφ hα P z.2)
    rw [indicator_of_notMem hx,indicator_of_notMem hx,mul_zero,mul_zero]
  have hz : z ∉ labels U ×ˢ (univ : Set ℝ) := fun h => hy h.1
  rw [weakDensity,indicator_of_notMem hz,zero_mul]
  symm
  rw [← lintegral_zero (μ := H.first U)]
  exact lintegral_congr (fun x => indicator_of_notMem
    (show ((x,z.1),z.2) ∉ S from fun h => hy (hl h).2) _)

end ProductFamilies
end Flows.Anosov.Equilibrium
