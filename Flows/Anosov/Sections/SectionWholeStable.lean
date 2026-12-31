module

public import Flows.Anosov.Sections.SectionReturnGap

/-! # Continuation along the stable direction -/

@[expose] public section
open Set Filter Real Metric Manifold MeasureTheory Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}

variable {I J : Set ℝ} {x y u w t ε T : ℝ}

/-- Continuation of a disk visit along the stable coordinate.
The arrival coordinate may initially lie outside the distinguished interval.
The time and second coordinate vary continuously with the starting label. -/
structure Continuation (A : Flow M) (b : Chart M) (J : Set ℝ)
    (x y u w t ε : ℝ) (τ Y : ℝ → ℝ) : Prop where
  time : ContinuousOn τ J
  label : ContinuousOn Y J
  reference : τ y = t ∧ Y y = w
  shift : ∀ v ∈ J, |τ v - t| ≤ ε
  arrival : ∀ v ∈ J, A.act (τ v) (disk b (x,v)) = disk b (u,Y v)

/-- Horizontal exclusion keeps the entire image inside.
The first arrival coordinate may be an endpoint. -/
theorem Continuation.inside {τ Y : ℝ → ℝ} (h : A.Continuation b J x y u w t ε τ Y)
    (hj : IsClosed J) (hc : IsPreconnected J)
    (hx : x ∈ I) (hy : y ∈ J) (hu : u ∈ I) (hw : w ∈ J)
    (ht : ε < t)
    (hs : ∀ z ∈ I ×ˢ frontier J, ∀ s : ℝ, s < 0 →
      A.act s (disk b z) ∉ disk b '' (I ×ˢ J)) :
    ∀ v ∈ J, 0 < τ v ∧ Y v ∈ interior J ∧
      A.act (τ v) (disk b (x,v)) ∈ disk b '' (I ×ˢ J) := by
  have hp (v) (hv : v ∈ J) : 0 < τ v := by linarith [(abs_le.mp (h.shift v hv)).1]
  have hm : MapsTo Y J (interior J) := by
    apply interior_of_avoids hj hc h.label hy (by rwa [h.reference.2])
    intro v hv hf
    apply hs (u,Y v) ⟨hu,hf⟩ _ (neg_neg_of_pos (hp v hv))
    rw [← h.arrival v hv,A.add,neg_add_cancel,A.zero]
    exact mem_image_of_mem _ (show (x,v) ∈ I ×ˢ J from ⟨hx,hv⟩)
  intro v hv
  refine ⟨hp v hv,hm hv,?_⟩
  rw [h.arrival v hv]
  exact mem_image_of_mem _ (show (u,Y v) ∈ I ×ˢ J from ⟨hu,interior_subset (hm hv)⟩)

/-- The whole stable plaque makes its first return.
Continuation is needed for arbitrary visits of the same plaque,
including visits to endpoints of the first coordinate interval. -/
theorem whole_stable (hj : IsClosed J) (hc : IsPreconnected J)
    (hx : x ∈ I) (hy : y ∈ J) (hu : u ∈ I) (hw : w ∈ J)
    (he : 0 ≤ ε) (hT : 2*ε ≤ T) (hg : A.Excludes (disk b '' (I ×ˢ J)) T)
    (hs : ∀ z ∈ I ×ˢ frontier J, ∀ s : ℝ, s < 0 →
      A.act s (disk b z) ∉ disk b '' (I ×ˢ J))
    (ha : ∀ v ∈ J, ∀ a ∈ I, ∀ c ∈ J, ∀ s : ℝ, T < s →
      A.act s (disk b (x,v)) = disk b (a,c) →
      ∃ τ Y, A.Continuation b J x v a c s ε τ Y)
    (ht : A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,y)) t)
    (hd : A.act t (disk b (x,y)) = disk b (u,w)) :
    ∃ τ Y, A.Continuation b J x y u w t ε τ Y ∧
      ∀ v ∈ J, Y v ∈ interior J ∧
        A.FirstPositive (disk b '' (I ×ˢ J)) (disk b (x,v)) (τ v) := by
  have delay {v s} (hv : v ∈ J) (hs' : 0 < s)
      (hm : A.act s (disk b (x,v)) ∈ disk b '' (I ×ˢ J)) : T < s := by
    by_contra! h
    exact hg _ (mem_image_of_mem _ (show (x,v) ∈ I ×ˢ J from ⟨hx,hv⟩)) _ ⟨hs',h⟩ hm
  have h := delay hy ht.1 ht.2.1
  obtain ⟨τ,Y,hτ⟩ := ha y hy u hu w hw t h hd
  refine ⟨τ,Y,hτ,?_⟩
  intro v hv
  obtain ⟨hp,hi,hm⟩ := hτ.inside hj hc hx hy hu hw (by linarith) hs v hv
  refine ⟨hi,ht.transfer hg hT hp hm (hτ.shift v hv) ?_⟩
  intro s h' hr
  have hs' := delay hv h'.1 hr
  obtain ⟨⟨a,c⟩,hac,hh⟩ := hr
  obtain ⟨σ,Z,hσ⟩ := ha v hv a hac.1 c hac.2 s hs' hh.symm
  obtain ⟨hp',_,hm'⟩ := hσ.inside hj hc hx hv hac.1 hac.2 (by linarith) hs y hy
  exact ⟨σ y,hp',hm',hσ.shift y hy⟩

end Flows.Anosov.Flow
