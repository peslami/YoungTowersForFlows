module

public import Flows.Anosov.Passages.PassageDisk

/-! # Itinerary after projection onto the disk -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Passage
open Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {p q : M} {n : ℕ} {r : ℝ} {U : Box A}

/-- Connection to the reference point.
Join the lifted endpoints by unstable and stable segments. -/
theorem Slice.joins (R : Slice U n r) {x y : ℝ} (hx : x ∈ R.I) (hy : y ∈ R.J) :
    joined A n r (R.point R.x₀ R.y₀) (R.point x y) := by
  obtain ⟨γ,hg,h₀,h₁,hl⟩ := R.unstable _ R.hx x hx
  obtain ⟨σ,hσ,ha,hb,hm⟩ := R.stable x hx _ R.hy y hy
  exact ⟨_,γ,σ,hg,hσ,h₀,h₁,ha,hb,hl,hm⟩

/-- Tracking the initial disk.
Apply uniform continuity of the projection correction along the common itinerary. -/
theorem Slice.disk_track (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) :
    ∃ r > 0, ∀ U ∈ s, ∀ n (R : Slice U n r),
      ∃ S : Itinerary A n, S.W 0 = U ∧ (∀ i ≤ n, S.W i ∈ s) ∧
        ∀ x ∈ R.I, ∀ y ∈ R.J,
          S.follows (disk U.b (x,y)) ∧ U.b (disk U.b (x,y)) = ((x,y),0) := by
  obtain ⟨δ,hδ,hh⟩ := common s hn hc
  obtain ⟨K,c,hK,hc,hb⟩ := Plante.rates A
  choose ε hε he using fun W : Box A => W.project_close hδ
  obtain ⟨V,_,hv⟩ := Finset.exists_min_image s ε hn
  let r := min δ (ε V)/(4*K)
  have hr : 0 < r := div_pos (lt_min hδ (hε V)) (by positivity)
  have hl : 2*K*r < min δ (ε V) := by
    have h := lt_min hδ (hε V)
    unfold r
    field_simp
    linarith
  refine ⟨r,hr,?_⟩
  intro U hu n R
  let p := R.point R.x₀ R.y₀
  obtain ⟨S,hs,_,hf⟩ := hh U hu p R.reference n
  have hp : p ∈ U.outerBox := by
    have ht := (hf p (by intro i _; simpa using hδ))
    simpa only [hs] using S.start ht
  obtain ⟨T,ht,hw,hg⟩ := hh U hu _ ((U.project hp).2.2 R.reference) n
  refine ⟨T,ht,hw,?_⟩
  intro x hx y hy
  let q := R.point x y
  have h (i : ℕ) (hi : i ≤ n) :
      dist (A.act i q) (A.act i p) < δ ∧ dist (A.act i q) (A.act i p) < ε U := by
    have hd := (R.joins hx hy).bound (t := i) hr.le
      ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hi⟩ hK hc hb
    exact ⟨(hd.trans_lt hl).trans_le (min_le_left _ _),
      (hd.trans_lt hl).trans_le ((min_le_right _ _).trans (hv U hu))⟩
  have hq : q ∈ U.outerBox := by
    simpa only [hs] using S.start (hf q (fun i hi => (h i hi).1))
  have hd : dist q p < ε U := by simpa only [Nat.cast_zero,A.zero] using (h 0 (Nat.zero_le _)).2
  have ht' := hg (U.base q) (fun i hi => he U p hp q hq hd i (h i hi).2)
  have he' : U.base q = disk U.b (x,y) := by rw [Box.base,show (U.b q).1 = _ from R.labels x hx y hy]
  rw [← he']
  exact ⟨ht',by rw [(U.project hq).1,show (U.b q).1 = _ from R.labels x hx y hy]⟩

end Flows.Anosov.Passage
