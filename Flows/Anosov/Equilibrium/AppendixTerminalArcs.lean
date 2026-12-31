module

public import Flows.Anosov.Equilibrium.AppendixLineMeasures
public import Flows.Anosov.Conformal.AppendixChord

/-! # Comparing the lengths of nearby terminal arcs -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r η : ℝ} {C : Set (LeafDistance A ℝ a)}

/-- Sharp short chords.
The uniform geometric comparison gives arbitrary accuracy at small scales. -/
theorem unit_chords (A : Flow M) :
    Chords {D : LeafDistance A ℝ a | D.UnitLine} := by
  intro k hk
  obtain ⟨δ,hδ,g⟩ := line_chord_at (a := a) A hk
  refine ⟨δ,hδ,?_⟩
  intro D hD x y hxy
  simpa only [D.initial,A.zero] using g D hD 0 x y (by rwa [D.initial])

/-- Comparison in two time coordinates.
Translate both lines into arclength at their respective terminal times before subdividing. -/
theorem Chords.terminal (h : Chords C) (hc : Translated C) (hr : 0 < r) (hη : 0 < η) :
    ∃ ε > 0, ∀ D ∈ C, ∀ E ∈ C, ∀ f : ℝ → ℝ, ∀ t u p q,
      ContinuousOn f (uIcc p q) → D.d t p q < r →
      (∀ z ∈ uIcc p q, dist (A.act t (D.point z)) (A.act u (E.point (f z))) < ε) →
      E.d u (f p) (f q) ≤ r + η := by
  obtain ⟨ε,he,g⟩ := h.length hr hη
  refine ⟨ε,he,?_⟩
  intro D hD E hE f t u p q hf hd ht
  obtain ⟨D',hD',e,hp,hk⟩ := hc D hD t
  obtain ⟨E',hE',l,hq,hm⟩ := hc E hE u
  have hi : MapsTo e.symm (uIcc (e p) (e q)) (uIcc p q) := by
    intro z hz
    simpa using between_labels e.symm hz
  have hu : ContinuousOn (l ∘ f ∘ e.symm) (uIcc (e p) (e q)) :=
    l.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn hi)
  have hw := hk 0 p q
  rw [D'.initial,zero_add] at hw
  have hv := hm 0 (f p) (f q)
  rw [E'.initial,zero_add] at hv
  have hh := g D' hD' E' hE' _ _ _ hu (hw.trans_lt hd) (by
    intro z hz
    simpa only [Function.comp_apply,← hp,← hq,e.apply_symm_apply] using ht _ (hi hz))
  simpa only [Function.comp_apply,e.symm_apply_apply,hv] using hh

end Flows.Anosov.Flow.LeafDistance
