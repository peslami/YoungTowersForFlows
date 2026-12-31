module

public import Flows.Anosov.Scales.ScalesSRBData

/-! # Measured atlases in both directions -/

@[expose] public section
open Set Real MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {V : Volume M}
    [MeasurableSpace M] {μ : Measure M} {L : ℝ}

/-- Initial covering.
Select cores for the prescribed widths. -/
def InitialCover (P : Parameters A) (L : ℝ) :=
  ∀ p : M, ∃ U ∈ P.s, L ≤ U.r ∧ p ∈ U.core

/-- Measured atlas.
Collect the measured boxes and both transverse comparisons. -/
structure AtlasData (P : Parameters A) (μ : Measure M) (L : ℝ) : Prop where
  pos : 0 < L
  initial : InitialCover P L
  narrow : Narrow P.s L
  regular : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ U ∈ P.s, ∀ p ∈ U.outerBox, DiskAt A η U.b p
  measured : ∀ U ∈ P.s, Nonempty (MeasuredBox μ U)
  vertical : VerticalComparison P
  horizontal : HorizontalComparison P

/-- Reversing the atlas.
Exchange the horizontal and vertical comparisons. -/
theorem AtlasData.reverse (d : AtlasData P μ L) (h : Exchanged P P') :
    AtlasData P' μ L := by
  refine ⟨d.pos,?_,?_,?_,h.measured d.measured,h.vertical d.horizontal,?_⟩
  · intro p
    obtain ⟨U,hU,hL,hp⟩ := d.initial p
    exact ⟨exchange U,h.1 U hU,hL,(exchange_regions U).1.symm ▸ hp⟩
  · intro p
    obtain ⟨U,hU,hp,ht⟩ := d.narrow p
    refine ⟨exchange U,h.1 U hU,(exchange_regions U).1.symm ▸ hp,?_⟩
    change |-(U.b p).2| < L
    rwa [abs_neg]
  · obtain ⟨η,he,he',hd⟩ := d.regular
    refine ⟨η,he,he',?_⟩
    intro W hW
    obtain ⟨U,hU,rfl⟩ := h.2 W hW
    exact exchange_regular U (hd U hU) he.le he'
  obtain ⟨ρ,hp,he,hC⟩ := d.vertical
  refine ⟨ρ,fun t => hp (-t),backward_ergodic he,?_⟩
  intro W hW
  obtain ⟨U,hU,rfl⟩ := h.2 W hW
  obtain ⟨C,hc⟩ := hC U hU
  exact ⟨exchange_measured C,hc⟩

end Flows.Anosov.Scales
