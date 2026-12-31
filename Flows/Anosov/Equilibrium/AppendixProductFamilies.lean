module

public import Flows.Anosov.Equilibrium.AppendixPatchTransition

/-! # The two center measures on each box -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

/-- The two conformal families.
Use the same rate of contraction and the same pressure parameter in both
directions. The two covering radii need not coincide. -/
structure ProductFamilies (A : Flow M) (φ : M → ℝ) (P : ℝ) where
  F : PlaqueFamily A φ P
  G : PlaqueFamily A.backward φ P
  forward : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine}
  reverse : G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine}
  same : G.a = F.a
  unstable : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t)
  stable : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t)
  regular : ∃ α K, 0 < α ∧ HolderControl φ α K

namespace ProductFamilies
variable (H : ProductFamilies A φ P)

/-- The two lifts on a box.
Their arclength coordinates are continuous injections on the closed label interval. -/
structure Axes (H : ProductFamilies A φ P) (U : Passage.Box A) where
  D : A.LiftedArc H.F.a (labels U) (fun x => (outer_origin U).oU x 0)
  E : A.backward.LiftedArc H.G.a (labels U) (fun y => (outer_origin U).oU 0 y)

/-- The exponent of the reverse family. -/
theorem backward (t : ℝ) (ht : 0 ≤ t) (x : M) :
    A.backward.un (-t) x ≤ exp (-H.G.a*t) := by rw [H.same]; exact H.stable t ht x

/-- Choice of complete center lines.
For each chart the two parametrizations are fixed before comparing measures. -/
def axes (U : Passage.Box A) : H.Axes U := by
  apply Classical.choice
  obtain ⟨D,E,p,q,hD,hE,hp,hq,he,hk,⟨_,_,hl⟩,⟨_,_,hm⟩⟩ :=
    center_measures U H.unstable H.backward
  exact ⟨⟨D,p,hD,hp,hl.inj,he⟩,⟨E,q,hE,hq,hm.inj,hk⟩⟩

/-- Unstable center measure in the first label. -/
def first (U : Passage.Box A) := (H.axes U).D.mass H.F.ha φ P H.F.r

/-- Stable center measure in the second label. -/
def second (U : Passage.Box A) := (H.axes U).E.mass H.G.ha φ P H.G.r

/-- Finite unstable center measure. -/
instance first_finite (U : Passage.Box A) : IsFiniteMeasure (H.first U) := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  exact finite_center H.F H.forward hφ hα (H.axes U).D

/-- Finite stable center measure. -/
instance second_finite (U : Passage.Box A) : IsFiniteMeasure (H.second U) := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  let E := (H.axes U).E
  obtain ⟨l,L,hl⟩ := second_chart E.line E.cont E.eq
  have he : E.D ∈ H.G.C := H.reverse.symm ▸ E.line
  exact (H.G.mass.projection hφ hα H.G.hr H.G.translated H.G.hτ he
    (E.line.arc H.G.ha) hl).1

end ProductFamilies
end Flows.Anosov.Equilibrium
