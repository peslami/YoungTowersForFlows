module

public import Flows.Anosov.Equilibrium.AppendixStrongDensity

/-! # Lifting the strong plaques through a fixed time slice -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A}

/-- Stable lifts on the slice.
Translate a stable center lift by the opposite time in the reversed flow. -/
theorem stable_lift (G : PlaqueFamily A.backward φ P)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-G.a*t))
    (D : A.backward.LiftedArc G.a (labels U) (fun y => (outer_origin U).oU 0 y)) (t : ℝ) :
    Nonempty (A.backward.LiftedArc G.a (labels U)
      (fun y => A.act t ((outer_origin U).oU 0 y))) := by
  obtain ⟨E,hE,e,he,_⟩ := translated_lines hs D.D D.line (-t)
  refine ⟨E,e ∘ D.p,hE,e.continuous.comp_continuousOn D.cont,
    e.injective.injOn.comp D.inj (mapsTo_univ _ _),fun y hy => ?_⟩
  rw [comp_apply,he,D.eq _ hy,backward_act,neg_neg]

/-- Strong unstable measures on a slice.
At each stable label the measure is read on the translated strong unstable arc. -/
def SliceMeasures (F : PlaqueFamily A φ P) (U : Passage.Box A) (t : ℝ)
    (ν : ℝ → Measure ℝ) :=
  ∀ y ∈ labels U, ∃ D : A.LiftedArc F.a (labels U)
    (fun x => A.act t ((outer_origin U).oU x y)), ν y = D.mass F.ha φ P F.r

/-- Existence of the slice measures.
Values outside the label interval never enter the integral. -/
theorem slice_measures (F : PlaqueFamily A φ P) (U : Passage.Box A)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t)) (t : ℝ) :
    ∃ ν, SliceMeasures F U t ν := by
  classical
  have h (y : ℝ) (hy : y ∈ labels U) : Nonempty (A.LiftedArc F.a (labels U)
      (fun x => A.act t ((outer_origin U).oU x y))) := by
    obtain ⟨D,p,hd,hp,hj,he⟩ := shifted_line hy hu t
    exact ⟨D,p,hd,hp,hj,he⟩
  refine ⟨fun y => if hy : y ∈ labels U then (h y hy).some.mass F.ha φ P F.r else 0,?_⟩
  intro y hy
  exact ⟨(h y hy).some,by simp [hy]⟩

/-- Finite measure of the unstable center.
The center arclength coordinate has two-sided distance bounds on the closed interval. -/
theorem finite_center (F : PlaqueFamily A φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (D : A.LiftedArc F.a (labels U) (fun x => (outer_origin U).oU x 0)) :
    IsFiniteMeasure (D.mass F.ha φ P F.r) := by
  obtain ⟨l,L,hl⟩ := D.line.first_chart D.cont D.eq
  have hd : D.D ∈ F.C := hf.symm ▸ D.line
  exact (F.mass.projection hφ hα F.hr F.translated F.hτ hd (D.line.arc F.ha) hl).1

end Flows.Anosov.Equilibrium
