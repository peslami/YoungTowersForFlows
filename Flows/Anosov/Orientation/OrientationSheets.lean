module

public import Flows.Anosov.Orientation.OrientationDouble
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # A measurable choice of one point over each base point -/

@[expose] public section
open Set Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Double
variable {M N : Type} [MetricSpace M] [MetricSpace N] [MeasurableSpace M]
    [MeasurableSpace N] [BorelSpace M] [BorelSpace N] (p : Double M N)

/-- Measurable section.
Select the first point of each fiber measurably. -/
structure Section where
  pick : M → N
  regular : Measurable pick
  right : ∀ x, p.proj (pick x) = x

/-- Existence of a section.
Order each pair by a Borel embedding and invert the projection on the smaller points. -/
theorem has_section [CompactSpace M] [CompactSpace N] : Nonempty p.Section := by
  obtain ⟨u,hu⟩ := exists_measurableEmbedding_real N
  let S := {x | u x < u (p.twin x)}
  have hm : MeasurableSet S :=
    measurableSet_lt hu.measurable (hu.measurable.comp p.flip.measurable)
  have : StandardBorelSpace S := hm.standardBorel
  let f := fun x : S => p.proj x.val
  have hf : Measurable f := p.cont.measurable.comp measurable_subtype_coe
  have hi : Function.Injective f := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    rcases (p.fiber x y).mp he with rfl|rfl
    · rfl
    exact ((show u y < u (p.twin y) from hy).not_ge
      (by simpa only [p.twice] using (show u (p.twin y) < u (p.twin (p.twin y)) from hx).le)).elim
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,rfl⟩ := p.onto y
    rcases (hu.injective.ne (p.other x)).lt_or_gt with h|h
    · exact ⟨⟨p.twin x,by change u (p.twin x) < u (p.twin (p.twin x)); rwa [twice]⟩,
        p.twin_proj _⟩
    exact ⟨⟨x,h⟩,rfl⟩
  have hk : Measurable (Function.surjInv hs) :=
    (hf.measurableEmbedding hi).measurable_comp_iff.mp (by
      rw [(Function.rightInverse_surjInv hs).comp_eq_id]
      exact measurable_id)
  exact ⟨Subtype.val ∘ Function.surjInv hs,measurable_subtype_coe.comp hk,
    Function.rightInverse_surjInv hs⟩

end Flows.Anosov.Double
