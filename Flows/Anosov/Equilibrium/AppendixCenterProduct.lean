module

public import Flows.Anosov.Equilibrium.AppendixSliceProduct

/-! # Transverse plaque data from the weak stable center -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U : Passage.Box A}


/-- Injectivity of a bi-Lipschitz label.
The embedding of the restricted domain retains both endpoints. -/
theorem _root_.Flows.Anosov.Flow.LeafDistance.LabelArc.inj {p : ℝ → ℝ} {I : Set ℝ} {l L : ℝ} (h : LabelArc p I l L) :
    InjOn p I := by
  intro x hx y hy he
  exact congrArg Subtype.val (h.embedding.2.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) he)

/-- Transverse data from the center plaque.
Only the weak stable center of each sufficiently small box is needed. -/
theorem plaques_of_center [MeasurableSpace M] {μ : Measure M}
    (F : PlaqueFamily A φ P)
    (G : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {D : LeafDistance A.backward ℝ G.a | D.UnitLine})
    (hφ : HolderControl φ α K) (hα : 0 < α)
    (hu : ∀ t : ℝ, 0 ≤ t → ∀ x, A.un (-t) x ≤ exp (-F.a*t))
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-F.a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ x, A.backward.un (-t) x ≤ exp (-G.a*t))
{c : ℝ} (hc : 0 < c)
    (h : ∀ W, A.Adapted W → (0 : Coordinates) ∈ W.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = W → 2*U.r < δ → CenterProduct μ U F G c) :
    PlaqueFormula A μ φ P := by
  apply plaques_of_identity F G hf hg hu hb hc
  intro W hw hz
  obtain ⟨δ,hd,g⟩ := h W hw hz
  refine ⟨δ,hd,?_⟩
  intro U hu' hr D E p q hD hE hp hq hl hm
  obtain ⟨_,_,hl⟩ := hl
  obtain ⟨_,_,hm⟩ := hm
  exact (center_product_iff μ F G hf hg hφ hα hu hs hb
    ⟨D,p,hD,hl.embedding.1,hl.inj,hp⟩ ⟨E,q,hE,hm.embedding.1,hm.inj,hq⟩ hc).mp (g U hu' hr)

end Flows.Anosov.Equilibrium
