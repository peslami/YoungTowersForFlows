module

public import Flows.Anosov.Passages.PassageFollowDisk

/-! # Passage estimates with initial height zero -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {V : Volume M} {f : M → ℝ} {η H : ℝ}

/-- Bounds for the projected rectangle.
Use the common disk itinerary to compare the Jacobians and the orbit integrals. -/
theorem Slice.disk_bounds (h : Reference A V) (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) (hf : Flows.Framework.HolderControl f η H) (he : 0 < η) :
    ∃ r l L B : ℝ, 0 < r ∧ 0 < l ∧ 0 < L ∧ ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J, S.follows (disk U.b (x,y))) ∧
      ∀ i ≤ n, ∀ x ∈ R.I, ∀ y ∈ R.J,
      (∃ J : ℝ, Jacobian A V i (disk U.b (x,y)) J ∧ 0 < J ∧
        |deriv (coord S.f i) x * deriv (coord S.g i) y| ∈ Icc (l*J) (L*J)) ∧
      ∀ u ∈ R.I, ∀ v ∈ R.J,
        |(∫ t in (0:ℝ)..(i:ℝ), f (A.act t (disk U.b (x,y)))) -
          (∫ t in (0:ℝ)..(i:ℝ), f (A.act t (disk U.b (u,v))))| ≤ B := by
  obtain ⟨r,hr,ht⟩ := Slice.disk_track s hn hc
  obtain ⟨l,L,hl,hL,hj⟩ := h.iterated s hn
  obtain ⟨B,hb⟩ := Itinerary.integral A hf he
  refine ⟨r,l,L,B,hr,hl,hL,?_⟩
  intro U hu n R
  obtain ⟨S,hs,hw,hp⟩ := ht U hu n R
  refine ⟨S,hs,hw,fun x hx y hy => (hp x hx y hy).1,?_⟩
  intro i hi x hx y hy
  constructor
  · have hh := hj n S hw _ (hp x hx y hy).1 i hi
    rw [hs,(hp x hx y hy).2] at hh
    exact hh
  intro u hu' v hv
  apply hb n S i hi _ _ _ (hp x hx y hy).1 (hp u hu' v hv).1 (hp x hx v hv).1
  · rw [hs,(hp _ hx _ hy).2,(hp _ hx _ hv).2]
  rw [hs,(hp _ hu' _ hv).2,(hp _ hx _ hv).2]

end Flows.Anosov.Passage
