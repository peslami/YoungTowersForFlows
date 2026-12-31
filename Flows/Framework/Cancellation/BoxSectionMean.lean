module

public import Flows.Framework.Sections.SectionMean

/-! # The partial average at a fixed stable height -/

@[expose] public section
open MeasureTheory Set Function
open scoped ENNReal
namespace Flows.Framework.Boxes
variable {X Y : Type*} [MeasurableSpace Y] (D : Data X Y)

/-- Section at a fixed future. Keep precisely
the pasts which place the point in the given box. -/
def Data.slice (x : X) (P : D.boxes) : Set Y :=
  {y | (x, y) ∈ P.val.1 ×ˢ P.val.2}

/-- Partial average at stable height. The
sum selects the single box containing the point when covered. -/
noncomputable def Data.plaqueMean (m : Measure Y) (x : X) (f : Y → ℝ) (y : Y) : ℝ :=
  D.coveredᶜ.indicator (fun p => f p.2) (x,y) +
    ∑' P : D.boxes, (P.val.1 ×ˢ P.val.2).indicator
      (fun _ => ∫ v, f v ∂pastMeasure m P.val.2) (x,y)

variable [MeasurableSpace X] {D} {ν : Measure X} {μ : Measure Y}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C α r : ℝ}

/-- Restriction to a plaque. The disjoint box
formula realizes the section mean for any finite past measure. -/
theorem Geometry.sectionMean (h : Geometry ν μ Z W C α r D)
    (m : Measure Y) [IsFiniteMeasure m] (x : X) (f : Y → ℝ) :
    SectionMean m (D.slice x) f (D.plaqueMean m x f) := by
  have hd : Pairwise (onFun Disjoint (D.slice x)) := by
    intro P Q hpq
    exact Set.disjoint_left.mpr fun y hy =>
      Set.disjoint_left.mp (h.disjoint P.property Q.property
        (fun e => hpq (Subtype.ext e))) (show (x,y) ∈ P.val.1 ×ˢ P.val.2 from hy)
  refine ⟨fun P => ((h.measurable P.val P.property).1.prod
    (h.measurable P.val P.property).2).preimage (measurable_const.prodMk measurable_id),
    hd, ?_, ?_⟩
  · intro P y hy
    have hc : (x,y) ∈ D.covered :=
      mem_iUnion₂.mpr ⟨P.val, P.property, hy⟩
    have he : D.slice x P = P.val.2 :=
      Set.ext fun _ => ⟨fun hv => hv.2, fun hv => ⟨hy.1, hv⟩⟩
    unfold Data.plaqueMean
    rw [indicator_of_notMem (notMem_compl_iff.mpr hc), zero_add, tsum_eq_single P,
      indicator_of_mem (show (x,y) ∈ P.val.1 ×ˢ P.val.2 from hy), he]
    intro Q hq
    exact indicator_of_notMem (show (x,y) ∉ Q.val.1 ×ˢ Q.val.2 from
      Set.disjoint_left.mp (hd hq.symm) hy) _
  · intro y hy
    have hn : ∀ P : D.boxes, (x,y) ∉ P.val.1 ×ˢ P.val.2 :=
      fun P hp => hy (mem_iUnion.mpr ⟨P, hp⟩)
    have hc : (x,y) ∈ D.coveredᶜ := by
      intro hc
      obtain ⟨P,hp,hv⟩ := mem_iUnion₂.mp hc
      exact hn ⟨P,hp⟩ hv
    unfold Data.plaqueMean
    rw [indicator_of_mem hc]
    simp only [indicator_of_notMem (hn _), tsum_zero, add_zero]

end Flows.Framework.Boxes
