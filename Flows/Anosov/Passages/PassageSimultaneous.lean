module

public import Flows.Anosov.Passages.PassageCenter

/-! # A common itinerary at two choices of height -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} {n : ℕ} {r : ℝ} {U : Box A}

/-- Itineraries with a prescribed property.
Require a uniform neighborhood of each orbit segment on which the itinerary works. -/
def Covered (s : Finset (Box A)) (Q : ∀ n, Itinerary A n → Prop) :=
  ∃ δ > 0, ∀ U ∈ s, ∀ p ∈ U.core, ∀ n : ℕ, ∃ S : Itinerary A n,
    S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧ Q n S ∧
    ∀ q : M, (∀ i ≤ n, dist (A.act i q) (A.act i p) < δ) → S.follows q

/-- Availability of itineraries.
Use the uniform domain radius with the unrestricted choice. -/
theorem covered (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) : Covered s (fun _ _ => True) := by
  obtain ⟨δ,hδ,h⟩ := common s hn hc
  refine ⟨δ,hδ,?_⟩
  intro U hu p hp n
  obtain ⟨S,hs,hw,hf⟩ := h U hu p hp n
  exact ⟨S,hs,hw,trivial,hf⟩

/-- Simultaneous tracking with a prescribed property.
Recenter the lifts and project to the disk within the uniform domain. -/
theorem Slice.simultaneous_with (s : Finset (Box A)) (hn : s.Nonempty)
    {Q : ∀ n, Itinerary A n → Prop} (hQ : Covered s Q) :
    ∃ r > 0, ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ (S : Itinerary A n) (t : ℝ), |t| ≤ 2 ∧ S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧ Q n S ∧
        ∀ x ∈ R.I, ∀ y ∈ R.J,
          S.follows (A.act t (R.point x y)) ∧ (U.b (A.act t (R.point x y))).1 = (x,y) ∧
          S.follows (disk U.b (x,y)) ∧ U.b (disk U.b (x,y)) = ((x,y),0) := by
  obtain ⟨δ,hδ,hh⟩ := hQ
  obtain ⟨K,c,hK,hc,hb⟩ := Plante.rates A
  choose ε hε he using fun W : Box A => W.project_close hδ
  choose a ha hg' using fun W : Box A => W.center hδ
  obtain ⟨V,_,hv⟩ := Finset.exists_min_image s (fun W => min (ε W) (a W)) hn
  let r := min δ (min (ε V) (a V))/(4*K)
  have hr : 0 < r := div_pos (lt_min hδ (lt_min (hε V) (ha V))) (by positivity)
  have hl : 2*K*r < min δ (min (ε V) (a V)) := by
    have h := lt_min hδ (lt_min (hε V) (ha V))
    unfold r
    field_simp
    linarith
  refine ⟨r,hr,?_⟩
  intro U hu n R
  let p := R.point R.x₀ R.y₀
  obtain ⟨S,hs,_,_,hf⟩ := hh U hu p R.reference n
  have hp : p ∈ U.outerBox := by
    have ht := (hf p (by intro i _; simpa using hδ))
    simpa only [hs] using S.start ht
  obtain ⟨T,ht,hw,hQ',hg⟩ := hh U hu _ ((U.project hp).2.2 R.reference) n
  refine ⟨T,-(U.b p).2,by rw [abs_neg]; exact (U.in_disk hp).2,ht,hw,hQ',?_⟩
  intro x hx y hy
  let q := R.point x y
  have h (i : ℕ) (hi : i ≤ n) :
      dist (A.act i q) (A.act i p) < δ ∧ dist (A.act i q) (A.act i p) < min (ε U) (a U) := by
    have hd := (R.joins hx hy).bound (t := i) hr.le
      ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hi⟩ hK hc hb
    exact ⟨(hd.trans_lt hl).trans_le (min_le_left _ _),
      (hd.trans_lt hl).trans_le ((min_le_right _ _).trans (hv U hu))⟩
  have hq : q ∈ U.outerBox := by
    simpa only [hs] using S.start (hf q (fun i hi => (h i hi).1))
  have hd : dist q p < min (ε U) (a U) := by simpa only [Nat.cast_zero,A.zero] using (h 0 (Nat.zero_le _)).2
  obtain ⟨he₁,he₂⟩ := hg' U p hp q hq (lt_min_iff.mp hd).2
  have ht' := hg (U.base q) (fun i hi =>
    he U p hp q hq (lt_min_iff.mp hd).1 i (lt_min_iff.mp (h i hi).2).1)
  refine ⟨hg _ (fun i hi => he₂ i (lt_min_iff.mp (h i hi).2).2),he₁.trans (R.labels x hx y hy),?_⟩
  have he' : U.base q = disk U.b (x,y) := by rw [Box.base,show (U.b q).1 = _ from R.labels x hx y hy]
  rw [← he']
  exact ⟨ht',by rw [(U.project hq).1,show (U.b q).1 = _ from R.labels x hx y hy]⟩

/-- Simultaneous tracking.
Use one itinerary for all translated points of the rectangle and their disk projections. -/
theorem Slice.simultaneous (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ r > 0, ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ (S : Itinerary A n) (t : ℝ), |t| ≤ 2 ∧ S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
        ∀ x ∈ R.I, ∀ y ∈ R.J,
          S.follows (A.act t (R.point x y)) ∧ (U.b (A.act t (R.point x y))).1 = (x,y) ∧
          S.follows (disk U.b (x,y)) ∧ U.b (disk U.b (x,y)) = ((x,y),0) := by
  obtain ⟨r,hr,h⟩ := Slice.simultaneous_with s hn (covered s hn hc)
  refine ⟨r,hr,?_⟩
  intro U hu n R
  obtain ⟨S,t,h₂,hs,hw,_,hp⟩ := h U hu n R
  exact ⟨S,t,h₂,hs,hw,hp⟩

end Flows.Anosov.Passage
