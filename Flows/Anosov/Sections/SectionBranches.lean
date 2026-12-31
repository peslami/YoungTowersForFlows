module

public import Flows.Anosov.Sections.SectionStrip

/-! # The full inverse branches of a transverse rectangle -/

@[expose] public section
open Set
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} {I J S R : Set ℝ} {ε : ℝ}

/-- Complete branch. The horizontal domain
is the image of the inverse map. It includes both endpoints. -/
structure ReturnBranch (A : Flow M) (b : Chart M) (I J S : Set ℝ) where
  B : ℝ → ℝ
  Y : ℝ → ℝ
  future : ContinuousOn B I
  past : ContinuousOn Y J
  inside : MapsTo B I (interior I)
  across : MapsTo Y J (interior J)
  image : B '' I = S
  returns : ∀ z ∈ I, ∀ v ∈ J, A.Link b I J (B z) v z (Y v)

namespace ReturnBranch
variable (P : A.ReturnBranch b I J S) (Q : A.ReturnBranch b I J R)
    (h : A.TwoSided b I J ε)

/-- Injectivity on the arrival interval.
Fix one starting past and use uniqueness of the arrival future. -/
theorem injective (P : A.ReturnBranch b I J S) (h : A.TwoSided b I J ε)
    (hj : J.Nonempty) : InjOn P.B I := by
  obtain ⟨y,hy⟩ := hj
  intro x hx z hz e
  have hr := P.returns z hz y hy
  rw [← e] at hr
  have hw := interior_subset (P.across hy)
  exact h.unique (interior_subset (P.inside hx)) hy hx hw hy hz hw (P.returns x hx y hy) hr

include h in
/-- Unique preceding point.
Reverse the two first visits at their common endpoint. -/
theorem previous {x z y u w : ℝ} (hx : x ∈ I) (hz : z ∈ I) (hy : y ∈ J)
    (h₁ : A.Link b I J x y u w) (h₂ : A.Link b I J z y u w) : x = z := by
  obtain ⟨t,ht,he⟩ := h₁
  obtain ⟨s,hs,hf⟩ := h₂
  have et := (first_reverse (mem_image_of_mem _ (show (x,y) ∈ I ×ˢ J from ⟨hx,hy⟩))
    (he ▸ ht.2.1) he).mp ht
  have es := (first_reverse (mem_image_of_mem _ (show (z,y) ∈ I ×ˢ J from ⟨hz,hy⟩))
    (hf ▸ hs.2.1) hf).mp hs
  rw [et.unique es] at he
  have eq := congrArg (A.act (-s)) (he.trans hf.symm)
  rw [A.add,A.add,neg_add_cancel,A.zero,A.zero] at eq
  exact congrArg (fun p : Coordinates => p.1.1)
    (b.symm.injOn (h.target _ ⟨hx,hy⟩) (h.target _ ⟨hz,hy⟩) eq)

include P Q h in
/-- Intersecting strips coincide.
A common departure fixes the entire map on pasts. One of
these pasts then determines the whole inverse branch. -/
theorem coincide (hj : J.Nonempty) {x : ℝ} (hx : x ∈ S) (hx' : x ∈ R) :
    EqOn P.Y Q.Y J ∧ EqOn P.B Q.B I ∧ S = R := by
  rw [← P.image] at hx
  rw [← Q.image] at hx'
  obtain ⟨u,hu,he⟩ := hx
  obtain ⟨v,hv,hf⟩ := hx'
  have hy : EqOn P.Y Q.Y J := by
    intro y hY
    obtain ⟨s,hs,hs'⟩ := P.returns u hu y hY
    obtain ⟨t,ht,ht'⟩ := Q.returns v hv y hY
    rw [he] at hs hs'
    rw [hf] at ht ht'
    rw [hs.unique ht] at hs'
    exact congrArg (fun p : Coordinates => p.1.2)
      (b.symm.injOn (h.target _ ⟨hu,interior_subset (P.across hY)⟩)
        (h.target _ ⟨hv,interior_subset (Q.across hY)⟩) (hs'.symm.trans ht'))
  have hb : EqOn P.B Q.B I := by
    obtain ⟨y,hY⟩ := hj
    intro z hz
    have e := P.returns z hz y hY
    rw [hy hY] at e
    exact previous h (interior_subset (P.inside hz)) (interior_subset (Q.inside hz))
      hY e (Q.returns z hz y hY)
  exact ⟨hy,hb,P.image.symm.trans ((image_congr hb).trans Q.image)⟩

end ReturnBranch
end Flows.Anosov.Flow
