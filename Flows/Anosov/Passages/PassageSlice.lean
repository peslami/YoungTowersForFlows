module

public import Flows.Anosov.Passages.PassageSpans

/-! # Following a rectangle by a single itinerary -/

@[expose] public section
open Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {n : ℕ} {U : Box A} {r : ℝ}

/-- Rectangle of strong arcs.
Fix a reference unstable side and connect points over it by stable arcs. -/
structure Slice (U : Box A) (n : ℕ) (r : ℝ) where
  I : Set ℝ
  J : Set ℝ
  point : ℝ → ℝ → M
  x₀ : ℝ
  y₀ : ℝ
  hx : x₀ ∈ I
  hy : y₀ ∈ J
  reference : point x₀ y₀ ∈ U.core
  labels : ∀ x ∈ I, ∀ y ∈ J, (U.b (point x y)).1 = (x,y)
  unstable : ∀ x ∈ I, ∀ u ∈ I, ∃ γ, Tangent A.unstable γ ∧
    γ 0 = A.act n (point x y₀) ∧ γ 1 = A.act n (point u y₀) ∧ length A γ ≤ ENNReal.ofReal r
  stable : ∀ x ∈ I, ∀ y ∈ J, ∀ v ∈ J, ∃ σ, Tangent A.stable σ ∧
    σ 0 = point x y ∧ σ 1 = point x v ∧ length A σ ≤ ENNReal.ofReal r

section
open Slice

/-- Realization of spanning arcs.
Read both sets of representatives from the itinerary. -/
theorem Slice.spans (R : Slice U n r) (S : Itinerary A n) (hu : S.W 0 = U)
    (hp : ∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y)) :
    Spans S R.I R.J r := by
  constructor
  · intro x hx u hu'
    obtain ⟨γ,hg,h₀,h₁,hl⟩ := R.unstable x hx u hu'
    refine ⟨_,_,γ,hp x hx _ R.hy,hp u hu' _ R.hy,?_,?_,hg,h₀,h₁,hl⟩
    · rw [hu,R.labels x hx _ R.hy]
    rw [hu,R.labels u hu' _ R.hy]
  intro y hy v hv
  obtain ⟨σ,hg,h₀,h₁,hl⟩ := R.stable _ R.hx y hy v hv
  refine ⟨_,_,σ,hp _ R.hx y hy,hp _ R.hx v hv,?_,?_,hg,h₀,h₁,hl⟩
  · rw [hu,R.labels _ R.hx y hy]
  rw [hu,R.labels _ R.hx v hv]

/-- Tracking of the rectangle.
Combine the short arc criterion and the estimates for the two coordinate widths. -/
theorem Slice.track (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ r C ν : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < ν ∧ ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y)) ∧
      ∀ i ≤ n,
      (∀ x ∈ R.I, ∀ u ∈ R.I,
        dist (coord S.f i x) (coord S.f i u) ≤ C*r * exp (-ν*((n-i:ℕ):ℝ))) ∧
      (∀ y ∈ R.J, ∀ v ∈ R.J,
        dist (coord S.g i y) (coord S.g i v) ≤ C*r * exp (-ν*(i:ℝ))) := by
  obtain ⟨r,hr,ht⟩ := from_lengths s hn hc
  obtain ⟨C,ν,hC,hν,hw⟩ := widths s hn
  refine ⟨r,C,ν,hr,hC,hν,?_⟩
  intro U hu n R
  obtain ⟨S,he,hs,_,hf⟩ := ht U hu _ R.reference n
  have hp : ∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y) := by
    intro x hx y hy
    obtain ⟨γ,hg,h₀,h₁,hl⟩ := R.unstable _ R.hx x hx
    obtain ⟨σ,hσ,ha,hb,hm⟩ := R.stable x hx _ R.hy y hy
    exact hf _ ⟨_,γ,σ,hg,hσ,h₀,h₁,ha,hb,hl,hm⟩
  exact ⟨S,he,hs,hp,hw n S hs _ _ r hr.le (R.spans S he hp)⟩

end
end Flows.Anosov.Passage
