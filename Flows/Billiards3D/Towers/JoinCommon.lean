import Flows.Billiards3D.Towers.JoinSteps

/-! # The retained coordinate at the first return -/

open Set Billiard3D MeasureTheory Filter
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {k : ℕ} (A : Block S) (R : Steps S)

/-- A common coordinate at all positive visits passes to the induced map.
The zero convention preserves the coordinate when neither orbit returns. -/
theorem common {X : Type} (π : A.I × A.J → X) (f : M → M) (p q : A.I × A.J)
    (hp : π p = π q)
    (h : ∀ n : ℕ, 1 ≤ n → f^[n] (A.point p) ∈ A.Q →
      ∃ u v, A.point u = f^[n] (A.point p) ∧ A.point v = f^[n] (A.point q) ∧ π u = π v)
    (h' : ∀ n : ℕ, 1 ≤ n → f^[n] (A.point q) ∈ A.Q → f^[n] (A.point p) ∈ A.Q) :
    A.hit f p = A.hit f q ∧ π (A.revisit f p) = π (A.revisit f q) := by
  rcases Visit.first_spec f A.Q (A.point p) with ⟨hn,hm⟩|⟨hn,hm⟩
  · obtain ⟨u,v,hu,hv,he⟩ := h _ hn hm
    have hh : A.hit f q = A.hit f p := by
      refine (Visit.first_eq hn).mpr ⟨hv ▸ (A.chart v).property,fun i hi hil hiq => ?_⟩
      exact ((Visit.first_eq hn).mp rfl).2 i hi hil (h' i hi hiq)
    have hpu : A.revisit f p = u := A.embedded.injective ((A.point_revisit _ _).trans hu.symm)
    have hqv : A.revisit f q = v := by
      apply A.embedded.injective
      rw [A.point_revisit,Visit.induced,show Visit.first f A.Q (A.point q) = A.hit f p from hh]
      exact hv.symm
    exact ⟨hh.symm,by rw [hpu,hqv,he]⟩
  have hq := (Visit.first_spec f A.Q (A.point q)).resolve_left
    (fun hq => hm _ hq.1 (h' _ hq.1 hq.2))
  have fixed : ∀ a, A.hit f a = 0 → A.revisit f a = a := by
    intro a ha
    apply A.embedded.injective
    rw [A.point_revisit,Visit.induced,show Visit.first f A.Q (A.point a) = 0 from ha]
    rfl
  exact ⟨hn.trans hq.1.symm,by rw [fixed _ hn,fixed _ hq.1,hp]⟩

/-- From point. -/
theorem from_point (p : A.I × A.J) (n : ℕ) :
    R.next^[n] (A.point p) = (A.orbitAt p).point S n := by
  rw [← A.orbit_point p,R.forward]

/-- To point. -/
theorem to_point (p : A.I × A.J) (n : ℕ) :
    R.prev^[n] (A.point p) = (A.orbitAt p).point S (-(n:ℤ)) := by
  rw [← A.orbit_point p,R.backward]

/-- The return index and returned future depend only on the future. -/
theorem common_future (h₃ : A.Spaced k) (x : A.I) (y y' : A.J) :
    A.hit R.next (x,y) = A.hit R.next (x,y') ∧
    (A.revisit R.next (x,y)).1 = (A.revisit R.next (x,y')).1 := by
  refine A.common Prod.fst R.next _ _ rfl ?_ ?_
  · intro n hn
    rw [A.from_point,A.from_point]
    intro hp
    obtain ⟨u,v,v',hv,hv'⟩ := h₃.1.2 x y y' n hn hp
    exact ⟨(u,v),(u,v'),hv,hv',rfl⟩
  intro n hn
  rw [A.from_point,A.from_point]
  intro hp
  obtain ⟨u,v,v',_,hv'⟩ := h₃.1.2 x y' y n hn hp
  rw [← hv']
  exact (A.chart (u,v')).property

/-- The preceding index and returned past depend only on the past. -/
theorem common_past (h₃ : A.Spaced k) (y : A.J) (x x' : A.I) :
    A.hit R.prev (x,y) = A.hit R.prev (x',y) ∧
    (A.revisit R.prev (x,y)).2 = (A.revisit R.prev (x',y)).2 := by
  refine A.common Prod.snd R.prev _ _ rfl ?_ ?_
  · intro n hn
    rw [A.to_point,A.to_point]
    intro hp
    obtain ⟨v,u,u',hu,hu'⟩ := h₃.1.1 y x x' n hn hp
    exact ⟨(u,v),(u',v),hu,hu',rfl⟩
  intro n hn
  rw [A.to_point,A.to_point]
  intro hp
  obtain ⟨v,u,u',_,hu'⟩ := h₃.1.1 y x' x n hn hp
  rw [← hu']
  exact (A.chart (u',v)).property

end Flows.Billiards3D.Section.Block
