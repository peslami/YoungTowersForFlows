module

public import Flows.Anosov.Plante.PlanteDescent

/-! # Obstruction from torus models -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}

section
open Torus
variable {π : E → G.level 0} {B : E → ℝ}

/-- Component covered by a model.
The range is open and compact and is connected. -/
theorem Torus.Model.range_eq (P : Model π) {x : G.level 0} (hx : x ∈ range π) :
    range π = connectedComponent x := by
  have hc : IsCompact (range π) := by
    have he : π '' square = range π := by
      refine subset_antisymm (image_subset_range _ _) ?_
      rintro _ ⟨u,rfl⟩
      obtain ⟨v,hv,z,rfl⟩ := square_rep u
      exact ⟨v,hv,(P.shift v z).symm⟩
    rw [← he]
    exact compact_square.image P.continuous
  have ho : IsClopen (range π) := ⟨hc.isClosed,P.opened.isOpen_range⟩
  exact subset_antisymm ((isPreconnected_range P.continuous).subset_connectedComponent hx)
    (ho.connectedComponent_subset hx)

end

/-- Torus models through every point.
Require a model of the return component at each point. -/
def Toral (G : F.Integral) :=
  ∀ x : G.level 0, ∃ π : Torus.E → G.level 0, x ∈ range π ∧ Nonempty (Torus.Model π)

/-- Primitive on each component.
Lift the original clock and descend it by maxima. -/
theorem Toral.component (h : G.Toral) (s : Set (G.level 0))
    (hs : s ∈ range connectedComponent) :
    ∃ b : G.level 0 → ℝ, IsOpen s ∧ ∀ x ∈ s, ∀ i, x.val ∈ F.U i → ∀ᶠ y in 𝓝 x,
      b y - b x = (F.box i).clock y.val - (F.box i).clock x.val := by
  obtain ⟨x,rfl⟩ := hs
  obtain ⟨π,hπ,⟨P⟩⟩ := h x
  obtain ⟨B,hB⟩ := F.primitive (continuous_subtype_val.comp P.continuous) 0
  obtain ⟨b,hb⟩ := P.descend hB
  rw [← P.range_eq hπ]
  exact ⟨b,P.opened.isOpen_range,hb⟩

/-- Global primitive on the section.
Combine the primitives on open components. -/
theorem Toral.exact (h : G.Toral) : ∃ b, G.Primitive b := by
  choose b hb using h.component
  let c := fun x : G.level 0 =>
    (⟨connectedComponent x,mem_range_self x⟩ : range (@connectedComponent (G.level 0) _))
  let g := fun (s : range (@connectedComponent (G.level 0) _)) => b s.val s.property
  refine ⟨fun x => g (c x) x,fun x i hi => ?_⟩
  have he := hb (connectedComponent x) (mem_range_self x)
  filter_upwards [he.1.mem_nhds mem_connectedComponent,he.2 x mem_connectedComponent i hi]
    with y hy ha
  have hc : c x = c y := Subtype.ext (connectedComponent_eq hy)
  change g (c y) y - g (c x) x = _
  rw [← hc]
  exact ha

/-- Obstruction to mixing.
Use the global primitive on the section. -/
theorem Toral.obstruction (h : G.Toral) : ¬ A.TopMixing := by
  obtain ⟨_,hb⟩ := h.exact
  exact hb.obstruction

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
