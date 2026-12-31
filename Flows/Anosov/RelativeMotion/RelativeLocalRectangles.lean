module

public import Flows.Anosov.RelativeMotion.RelativeCellDisk
public import Mathlib.MeasureTheory.VectorMeasure.AddContent

/-! # Rectangular semirings of sets -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Relative
variable {X Y : Type} {C : Set (Set X)} {D : Set (Set Y)}

/-- Rectangles.
Pair sets from two given families. -/
def rectangles (C : Set (Set X)) (D : Set (Set Y)) : Set (Set (X × Y)) :=
  {s | ∃ u ∈ C, ∃ v ∈ D, s = u ×ˢ v}

/-- Product semiring.
Disjointly decompose differences in the two factors. -/
theorem rectangles_semiring (h : IsSetSemiring C) (k : IsSetSemiring D) :
    IsSetSemiring (rectangles C D) := by
  classical
  refine ⟨⟨∅,h.empty_mem,∅,k.empty_mem,by simp⟩,?_,?_⟩
  · rintro _ ⟨s,hs,t,ht,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
    exact ⟨_,h.inter_mem _ hs _ hu,_,k.inter_mem _ ht _ hv,prod_inter_prod⟩
  rintro _ ⟨s,hs,t,ht,rfl⟩ _ ⟨u,hu,v,hv,rfl⟩
  obtain ⟨I,hI,hI',hi⟩ := h.sdiff_eq_sUnion' _ hs _ hu
  obtain ⟨J,hJ,hJ',hj⟩ := k.sdiff_eq_sUnion' _ ht _ hv
  refine ⟨I.image (fun a => a ×ˢ t) ∪ J.image (fun b => (s ∩ u) ×ˢ b),?_⟩
  rw [Finset.coe_union,Finset.coe_image,Finset.coe_image]
  refine ⟨?_,?_,?_⟩
  · rintro _ (⟨x,hx,rfl⟩|⟨y,hy,rfl⟩)
    · exact ⟨x,hI hx,t,ht,rfl⟩
    exact ⟨_,h.inter_mem s hs u hu,y,hJ hy,rfl⟩
  · apply PairwiseDisjoint.union
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
      exact disjoint_left.mpr fun _ ha hb =>
        disjoint_left.mp (hI' hx hy (fun e => hxy (by rw [e]))) ha.1 hb.1
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hxy
      exact disjoint_left.mpr fun _ ha hb =>
        disjoint_left.mp (hJ' hx hy (fun e => hxy (by rw [e]))) ha.2 hb.2
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _
    refine disjoint_left.mpr fun z ha hb => ?_
    have hx' : z.1 ∈ s \ u := hi.ge (mem_sUnion.mpr ⟨x,hx,ha.1⟩)
    exact hx'.2 hb.1.2
  rw [sUnion_union,← sUnion_prod_const,← prod_sUnion,← hi,← hj]
  ext z
  simp only [mem_sdiff,mem_prod,mem_union,mem_inter_iff]
  tauto

/-- Restricted semiring.
Keep only sets inside a prescribed region. -/
theorem inside_semiring (h : IsSetSemiring C) (S : Set X) :
    IsSetSemiring {s ∈ C | s ⊆ S} := by
  refine ⟨⟨h.empty_mem,empty_subset _⟩,?_,?_⟩
  · exact fun a ha b hb => ⟨h.inter_mem a ha.1 b hb.1,inter_subset_left.trans ha.2⟩
  intro a ha b hb
  obtain ⟨I,hI,hI',hi⟩ := h.sdiff_eq_sUnion' a ha.1 b hb.1
  exact ⟨I,fun x hx => ⟨hI hx,fun _ hy => ha.2 (hi.ge (mem_sUnion.mpr ⟨x,hx,hy⟩)).1⟩,hI',hi⟩

end Flows.Anosov.Relative
