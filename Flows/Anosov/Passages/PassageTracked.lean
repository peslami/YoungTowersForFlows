module

public import Flows.Anosov.Passages.PassageAllTimes

/-! # Itineraries tracking a strong rectangle and its disk projection -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {n : ℕ} {r : ℝ}

section
open Slice

/-- Simultaneous tracking.
Use one time correction for the strong rectangle and retain the original disk labels. -/
def Slice.Tracks (R : Slice U n r) (s : Finset (Box A)) (S : Itinerary A n) :=
  S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
    ∃ t : ℝ, |t| ≤ 2 ∧ ∀ x ∈ R.I, ∀ y ∈ R.J,
      S.follows (A.act t (R.point x y)) ∧ (U.b (A.act t (R.point x y))).1 = (x,y) ∧
      S.follows (disk U.b (x,y)) ∧ U.b (disk U.b (x,y)) = ((x,y),0)

/-- Existence of a tracking itinerary.
Use simultaneous tracking for short rectangles in the finite atlas. -/
theorem Slice.tracks (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ r > 0, ∀ U ∈ s, ∀ n (R : Slice U n r), ∃ S, R.Tracks s S := by
  obtain ⟨r,hr,h⟩ := simultaneous s hn hc
  refine ⟨r,hr,?_⟩
  intro U hu n R
  obtain ⟨S,t,ht,hs,hw,hp⟩ := h U hu n R
  exact ⟨S,hs,hw,t,ht,hp⟩

/-- Labels realized during tracking.
Apply the coordinate identities to the disk points. -/
theorem Slice.Tracks.realized {R : Slice U n r} {S : Itinerary A n} (h : R.Tracks s S)
    {i : ℕ} (hi : i ≤ n) {x y : ℝ} (hx : x ∈ R.I) (hy : y ∈ R.J) :
    (coord S.f i x,coord S.g i y) ∈ S.realized i := by
  obtain ⟨hs,_,_,_,hp⟩ := h
  obtain ⟨_,_,ha,hb⟩ := hp x hx y hy
  exact ⟨_,ha,by rw [S.read ha hi,hs,hb]⟩

/-- Width estimates for all tracking itineraries.
Apply shifted contraction and compare horizontal coordinates on the closed boxes. -/
theorem Slice.tracked_widths (s : Finset (Box A)) (hn : s.Nonempty) :
    ∃ C ν : ℝ, 0 ≤ C ∧ 0 < ν ∧ ∀ r : ℝ, 0 < r → ∀ U : Box A, ∀ n (R : Slice U n r),
      ∀ S : Itinerary A n, R.Tracks s S → ∀ i ≤ n,
      (∀ x ∈ R.I, ∀ u ∈ R.I,
        dist (coord S.f i x) (coord S.f i u) ≤ C*r * exp (-ν*((n-i:ℕ):ℝ))) ∧
      (∀ y ∈ R.J, ∀ v ∈ R.J,
        dist (coord S.g i y) (coord S.g i v) ≤ C*r * exp (-ν*(i:ℝ))) := by
  obtain ⟨K,ν,hK,hν,h⟩ := shifted_arcs A
  obtain ⟨L,hL,hl⟩ := Box.horizontal s hn
  refine ⟨L*K,ν,by positivity,hν,?_⟩
  intro r hr U n R S ht
  obtain ⟨hs,hw,t,h₂,hp⟩ := ht
  intro i hi
  have hb (p q : M) (hp : S.follows p) (hq : S.follows q) :=
    hl (S.W i) (hw i hi) _ (hp.1 i hi) _ (hq.1 i hi)
  have he (x) (hx : x ∈ R.I) (y) (hy : y ∈ R.J) :
      ((S.W i).b (A.act i (A.act t (R.point x y)))).1 =
        (coord S.f i x,coord S.g i y) := by
    rw [S.read (hp x hx y hy).1 hi,hs,(hp x hx y hy).2.1]
  constructor
  · intro x hx u hu'
    obtain ⟨γ,hg,ha,hb',hγ⟩ := R.unstable x hx u hu'
    have hd := (h t h₂ ((n-i:ℕ):ℝ) (Nat.cast_nonneg _) r hr.le γ hγ).2 hg
    rw [ha,hb',A.add,A.add,Nat.cast_sub hi,show -((n:ℝ)-i)+t+n = (i:ℝ)+t by ring] at hd
    have hv := (hb _ _ (hp x hx _ R.hy).1 (hp u hu' _ R.hy).1).1
    rw [he _ hx _ R.hy,he _ hu' _ R.hy,A.add,A.add] at hv
    rw [Nat.cast_sub hi]
    exact hv.trans ((mul_le_mul_of_nonneg_left hd hL).trans_eq (by ring))
  intro y hy v hv
  obtain ⟨γ,hg,ha,hb',hγ⟩ := R.stable _ R.hx y hy v hv
  have hd := (h t h₂ i (Nat.cast_nonneg _) r hr.le γ hγ).1 hg
  rw [ha,hb'] at hd
  have hu' := (hb _ _ (hp _ R.hx y hy).1 (hp _ R.hx v hv).1).2
  rw [he _ R.hx _ hy,he _ R.hx _ hv,A.add,A.add] at hu'
  exact hu'.trans ((mul_le_mul_of_nonneg_left hd hL).trans_eq (by ring))

end
end Flows.Anosov.Passage
