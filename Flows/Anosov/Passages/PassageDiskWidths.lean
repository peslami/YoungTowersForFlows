module

public import Flows.Anosov.Passages.PassageShiftedArcs

/-! # Width estimates after projection -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Decay with a prescribed itinerary property.
Combine simultaneous tracking with contraction at shifted times. -/
theorem Slice.disk_widths_with (s : Finset (Box A)) (hn : s.Nonempty)
    {Q : ∀ n, Itinerary A n → Prop} (hQ : Covered s Q) :
    ∃ r C ν : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < ν ∧ ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧ Q n S ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J,
        S.follows (disk U.b (x,y)) ∧ U.b (disk U.b (x,y)) = ((x,y),0)) ∧
      ∀ i ≤ n,
      (∀ x ∈ R.I, ∀ u ∈ R.I,
        dist (coord S.f i x) (coord S.f i u) ≤ C*r * exp (-ν*((n-i:ℕ):ℝ))) ∧
      (∀ y ∈ R.J, ∀ v ∈ R.J,
        dist (coord S.g i y) (coord S.g i v) ≤ C*r * exp (-ν*(i:ℝ))) := by
  obtain ⟨r,hr,ht⟩ := Slice.simultaneous_with s hn hQ
  obtain ⟨K,ν,hK,hν,h⟩ := shifted_arcs A
  obtain ⟨L,hL,hl⟩ := Box.horizontal s hn
  refine ⟨r,L*K,ν,hr,by positivity,hν,?_⟩
  intro U hu n R
  obtain ⟨S,t,h₂,hs,hw,hQ',hp⟩ := ht U hu n R
  refine ⟨S,hs,hw,hQ',fun x hx y hy => (hp x hx y hy).2.2,?_⟩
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

/-- Width estimates on the disk.
Use the unrestricted choice of the common itinerary. -/
theorem Slice.disk_widths (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ r C ν : ℝ, 0 < r ∧ 0 ≤ C ∧ 0 < ν ∧ ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
      (∀ x ∈ R.I, ∀ y ∈ R.J,
        S.follows (disk U.b (x,y)) ∧ U.b (disk U.b (x,y)) = ((x,y),0)) ∧
      ∀ i ≤ n,
      (∀ x ∈ R.I, ∀ u ∈ R.I,
        dist (coord S.f i x) (coord S.f i u) ≤ C*r * exp (-ν*((n-i:ℕ):ℝ))) ∧
      (∀ y ∈ R.J, ∀ v ∈ R.J,
        dist (coord S.g i y) (coord S.g i v) ≤ C*r * exp (-ν*(i:ℝ))) := by
  obtain ⟨r,C,ν,hr,hC,hν,h⟩ := Slice.disk_widths_with s hn (covered s hn hc)
  refine ⟨r,C,ν,hr,hC,hν,?_⟩
  intro U hu n R
  obtain ⟨S,hs,hw,_,hp,hd⟩ := h U hu n R
  exact ⟨S,hs,hw,hp,hd⟩

end Flows.Anosov.Passage
