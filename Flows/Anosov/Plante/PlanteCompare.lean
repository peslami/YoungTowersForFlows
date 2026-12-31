module

public import Flows.Anosov.Plante.PlanteEnds

/-! # Comparison by transverse projection -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
    {a : Axis} {x y z : G.level 0}

section
open Square
variable (P Q : G.Square)

/-- Extra labels.
Each additional label is witnessed by an inverse image of an endpoint. -/
theorem Square.labels_extra (a : Axis) :
    ∀ᶠ n in atTop, ∀ U V : Set (G.level 0),
      Q.coord a '' (Q.region ∩ U) ⊆ Q.coord a '' (Q.region ∩ V) →
      P.labels Q a n U ⊆ P.labels Q a n V ∪
        ((Q.coord a ∘ G.moveInt (-(a.step n))) '' P.ends a) := by
  filter_upwards [P.discrepancy Q a] with n hn U V h
  rintro _ ⟨x,⟨hx,hp,hu⟩,rfl⟩
  obtain ⟨y,⟨hy,hv⟩,he⟩ := h (mem_image_of_mem (Q.coord a)
    (show x ∈ Q.region ∩ U from ⟨hx,hu⟩))
  by_cases hq : y ∈ P.pre a n
  · exact Or.inl ⟨y,⟨hy,hq,hv⟩,he⟩
  obtain ⟨z,hz,h₁⟩ := hn x hx hp y ⟨hy,he⟩ hq
  refine Or.inr ⟨_,h₁,?_⟩
  rw [Function.comp_apply,moveInt_add,neg_add_cancel,moveInt_zero]
  exact hz.2

/-- Uniform count comparison.
At most two labels can be gained at the endpoints. -/
theorem Square.compare (a : Axis) :
    ∀ᶠ n in atTop, ∀ U V : Set (G.level 0),
      Q.coord a '' (Q.region ∩ U) ⊆ Q.coord a '' (Q.region ∩ V) →
      P.count Q a n U ≤ P.count Q a n V + 2 := by
  filter_upwards [P.labels_extra Q a] with n hn U V h
  have hf : (P.ends a).Finite := (finite_singleton _).insert _
  have he : (P.ends a).ncard ≤ 2 :=
    (ncard_insert_le _ {_}).trans (by rw [ncard_singleton])
  exact (ncard_le_ncard (hn U V h) ((P.labels_finite Q a n V).union (hf.image _))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_left ((ncard_image_le hf).trans he) _))

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
