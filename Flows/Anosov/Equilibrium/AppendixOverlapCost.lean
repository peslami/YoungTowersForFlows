module

public import Flows.Anosov.Equilibrium.AppendixBoxOverlap

/-! # Cancellation of the overlap costs -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}



/-- Logarithmic density in the label square.
Both strong centers are measured from their common origin. -/
def boxLog (U : Passage.Box A) (φ : M → ℝ) (P x y : ℝ) :=
  let H := outer_origin U
  A.omegaMinus φ P (H.oU 0 y) (H.oU x y) 0 +
    A.omegaPlus φ P (H.oU x 0) (H.oU x y) (-H.D x y)

/-- Change in the unstable center measure. -/
def LabelChange.forward (X : LabelChange U V) (φ : M → ℝ) (P x : ℝ) :=
  A.omegaPlus φ P ((outer_origin U).oU x 0) ((outer_origin V).oU (X.f x) 0) (X.s x)

/-- Change in the stable center measure.
Use the reversed action and the reversed time shift. -/
def LabelChange.reverse (Y : LabelChange U V) (φ : M → ℝ) (P y : ℝ) :=
  A.backward.omegaPlus φ P ((outer_origin U).oU 0 y) ((outer_origin V).oU 0 (Y.f y)) (Y.s y)

/-- Density under a change of labels.
The two logarithmic costs between the common orbit points have opposite signs. -/
theorem BoxOverlap.cost (B : BoxOverlap U V) (hφ : HolderControl φ α K) (hα : 0 < α)
    {a : ℝ} (ha : 0 < a)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-a*t))
    (P : ℝ) {x y : ℝ} (hx : x ∈ B.X.I) (hy : y ∈ B.Y.I) :
    B.X.forward φ P x + B.Y.reverse φ P y + boxLog V φ P (B.X.f x) (B.Y.f y) =
      boxLog U φ P x y := by
  obtain ⟨R,S,hR,hS,hk,hl⟩ := B.tracks hu hs
  obtain ⟨r,hr,h⟩ := adapted_tracking U hu hs
  obtain ⟨s,hs',g⟩ := adapted_tracking V hu hs
  have hh := h _ (B.X.inside hx) _ (B.Y.inside hy)
  have hg := g _ (B.X.into hx) _ (B.Y.into hy)
  have he := B.point x hx y hy
  have hp := hk x hx
  rw [B.circuit x hx y hy] at hp
  have hp' := overlap_cost hφ hα ha hr.le hs'.le hR hh.1 hg.1 he hp P
  rw [← B.circuit x hx y hy] at hp'
  have hq := overlap_cost (A := A.backward) (t := B.Y.s y) hφ hα ha hr.le hs'.le hS
    hh.2 hg.2 he (by simpa using hl y hy) P
  rw [zero_add,sub_zero] at hq
  rw [← he] at hp' hq
  obtain ⟨h₁,h₂⟩ := A.omega_flow φ P ((outer_origin U).oU x y) (-B.Y.s y)
  unfold omegaMinus at h₂
  rw [neg_neg] at h₂
  unfold LabelChange.forward LabelChange.reverse boxLog omegaMinus
  simp only [neg_zero,← he]
  linarith only [hp',hq,h₁,h₂]

end Flows.Anosov.Equilibrium
