module

public import Flows.Anosov.Equilibrium.AppendixWeakCost

/-! # Measuring the strong arcs through a weak stable plaque -/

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

/-- Stable center to translated stable arc.
Transport the second center measure to the requested transversal
by the negative variable time in the reversed flow. -/
theorem weak_vertical (hj : j ∈ labels U) (t : ℝ)
    (E : A.backward.LiftedArc H.G.a (labels U) (fun y => A.act t ((outer_origin U).oS j y)))
    (w : ℝ → ℝ≥0∞) :
    let R := outer_origin U
    (∫⁻ y, w y ∂E.mass H.G.ha φ P H.G.r) =
      ∫⁻ y, ENNReal.ofReal (exp (A.omegaMinus φ P (R.oU 0 y) (A.act t (R.oS j y))
        (plaqueTime U j t y))) * w y ∂H.second U := by
  intro R
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  have hm := H.G.mass
  rw [H.reverse] at hm
  have hu : ∀ b : ℝ, 0 ≤ b → ∀ z, A.un (-b) z ≤ exp (-H.G.a*b) := by
    rw [H.same]
    exact H.unstable
  obtain ⟨L,hL,h⟩ := transverse_tracking hj hu H.backward t
  have hl (y) (hy : y ∈ labels U) : -plaqueTime U j t y ≤ 4-t := by
    unfold plaqueTime
    linarith [(abs_le.mp (outer_times hj hy).2).1]
  exact (H.axes U).E.integral E hm hφ hα H.G.hr H.backward H.G.hτ
    (convex_iff_ordConnected.mp (convex_closedBall _ _)) (isCompact_closedBall _ _)
    (plaqueTime_continuous hj t).neg hl hL h w

/-- Unstable measures on the translated transversal.
Hold the second label fixed and use the strong unstable arc through the
point of the translated stable arc at that label. -/
def WeakSlices (U : Passage.Box A) (j t : ℝ) (ν : ℝ → Measure ℝ) :=
  ∀ y ∈ labels U, ∃ D : A.LiftedArc H.F.a (labels U)
    (fun x => A.act (plaqueTime U j t y) ((outer_origin U).oU x y)),
      ν y = D.mass H.F.ha φ P H.F.r

/-- Existence of unstable measures at all slice times. -/
theorem weak_slices (U : Passage.Box A) (j t : ℝ) : ∃ ν, H.WeakSlices U j t ν := by
  choose m hm using slice_measures H.F U H.unstable
  exact ⟨fun y => m (plaqueTime U j t y) y,fun y hy => hm _ y hy⟩

/-- Integral on the translated strong stable arc.
The point of the stable arc is the reference for the unstable weight. -/
def weakIntegral (U : Passage.Box A) (φ : M → ℝ) (P c j t : ℝ) (S : Set Coordinates)
    (σ : Measure ℝ) (ν : ℝ → Measure ℝ) : ℝ≥0∞ :=
  let R := outer_origin U
  ∫⁻ y, ∫⁻ x, S.indicator (fun z : Coordinates =>
    ENNReal.ofReal (c * exp (A.omegaMinus φ P (A.act z.2 (R.oS j z.1.2))
      (A.act (plaqueTime U j z.2 z.1.2) (R.oU z.1.1 z.1.2)) 0))) ((x,y),t) ∂ν y ∂σ

end ProductFamilies
end Flows.Anosov.Equilibrium
