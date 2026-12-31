module

public import Flows.Anosov.Equilibrium.AppendixCenterLines
public import Flows.Anosov.Equilibrium.AppendixLiftFormula

/-! # Arclength lifts for the transverse product identity -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Equilibrium
open Flow LeafDistance Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P a b : ℝ}

/-- Arclength lifts in both directions.
The two adapted multiplier bounds give complete lines for the continuous covering measures.
The lifted coordinates are bi-Lipschitz on the whole closed label interval. -/
theorem center_measures (U : Passage.Box A)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-b*t)) :
    ∃ (D : LeafDistance A ℝ a) (E : LeafDistance A.backward ℝ b) (p q : ℝ → ℝ),
      D.UnitLine ∧ E.UnitLine ∧ ContinuousOn p (labels U) ∧ ContinuousOn q (labels U) ∧
      (∀ x ∈ labels U, D.point (p x) = (outer_origin U).oU x 0) ∧
      (∀ y ∈ labels U, E.point (q y) = (outer_origin U).oU 0 y) ∧
      (∃ l L, LabelArc p (labels U) l L) ∧ (∃ l L, LabelArc q (labels U) l L) := by
  obtain ⟨γ,p,hγ,hg,hp,he⟩ := center_line U
  obtain ⟨σ,q,hσ,hs,hq,hf⟩ := stable_center_line U
  let D := hγ.intrinsic hg ha
  let E := hσ.intrinsic hs hb
  have hd : D.UnitLine := ⟨hγ,hg,fun _ _ _ => rfl⟩
  have hk : E.UnitLine := ⟨hσ,hs,fun _ _ _ => rfl⟩
  exact ⟨D,E,p,q,hd,hk,hp,hq,he,hf,hd.first_chart hp he,second_chart hk hq hf⟩

variable [MeasurableSpace M] {μ : Measure M}

/-- Plaque estimates from an identity on arbitrary complete lifts.
Choose the two center arcs after fixing the common product normalization and chart width. -/
theorem plaques_of_identity (F : PlaqueFamily A φ P) (G : PlaqueFamily A.backward φ P)
    (hf : F.C = {D : LeafDistance A ℝ F.a | D.UnitLine})
    (hg : G.C = {E : LeafDistance A.backward ℝ G.a | E.UnitLine})
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ p, A.un (-t) p ≤ exp (-F.a*t))
    (hb : ∀ t : ℝ, 0 ≤ t → ∀ p, A.backward.un (-t) p ≤ exp (-G.a*t))
    {c : ℝ} (hc : 0 < c)
    (h : ∀ W, A.Adapted W → (0 : Coordinates) ∈ W.target →
      ∃ δ > 0, ∀ U : Passage.Box A, U.b = W → 2*U.r < δ →
        ∀ (D : LeafDistance A ℝ F.a) (E : LeafDistance A.backward ℝ G.a) (p q : ℝ → ℝ),
          D.UnitLine → E.UnitLine →
          (∀ x ∈ labels U, D.point (p x) = (outer_origin U).oU x 0) →
          (∀ y ∈ labels U, E.point (q y) = (outer_origin U).oU 0 y) →
          (∃ l L, LabelArc p (labels U) l L) → (∃ l L, LabelArc q (labels U) l L) →
          StrongProduct μ U φ P c (projected p (labels U) (D.leafMeasure F.ha φ P F.r))
            (projected q (labels U) (E.leafMeasure G.ha φ P G.r))) :
    PlaqueFormula A μ φ P := by
  apply LiftFormula.plaques _ hf hg
  refine ⟨c,hc,?_⟩
  intro W hw hz
  obtain ⟨δ,hd,g⟩ := h W hw hz
  refine ⟨δ,hd,?_⟩
  intro U hu hr
  obtain ⟨D,E,p,q,hD,hE,hp,hq,he,hk,hl,hm⟩ := center_measures U ha hb
  exact ⟨D,E,p,q,hD,hE,hp,hq,he,hk,g U hu hr D E p q hD hE he hk hl hm⟩

end Flows.Anosov.Equilibrium
