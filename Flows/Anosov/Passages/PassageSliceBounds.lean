module

public import Flows.Anosov.Passages.PassageSlice

/-! # Jacobian and integral comparisons on strong rectangles -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {f : M → ℝ} {η H : ℝ}

/-- Bounds throughout a passage.
Apply the iterated comparisons on a common itinerary and compare integrals through a corner. -/
theorem Slice.bounds (h : Reference A V) (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) :
    ∃ r l L B : ℝ, 0 < r ∧ 0 < l ∧ 0 < L ∧ ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (R.point x y)) ∧
      ∀ i ≤ n, ∀ x ∈ R.I, ∀ y ∈ R.J,
      (∃ J : ℝ, Jacobian A V i (R.point x y) J ∧ 0 < J ∧
        |deriv (coord S.f i) x * deriv (coord S.g i) y| ∈ Icc (l*J) (L*J)) ∧
      ∀ u ∈ R.I, ∀ v ∈ R.J,
        |(∫ t in (0:ℝ)..(i:ℝ), f (A.act t (R.point x y))) -
          (∫ t in (0:ℝ)..(i:ℝ), f (A.act t (R.point u v)))| ≤ B := by
  obtain ⟨r,_,_,hr,_,_,ht⟩ := Slice.track s hn hc
  obtain ⟨l,L,hl,hL,hj⟩ := h.iterated s hn
  obtain ⟨B,hb⟩ := Itinerary.integral A hf he
  refine ⟨r,l,L,B,hr,hl,hL,?_⟩
  intro U hu n R
  obtain ⟨S,hs,hw,hp,_⟩ := ht U hu n R
  refine ⟨S,hs,hw,hp,?_⟩
  intro i hi x hx y hy
  constructor
  · have hh := hj n S hw _ (hp x hx y hy) i hi
    rw [hs,R.labels x hx y hy] at hh
    exact hh
  intro u hu' v hv
  apply hb n S i hi _ _ _ (hp x hx y hy) (hp u hu' v hv) (hp x hx v hv)
  · rw [hs,R.labels _ hx _ hy,R.labels _ hx _ hv]
  rw [hs,R.labels _ hu' _ hv,R.labels _ hx _ hv]

end Flows.Anosov.Passage
