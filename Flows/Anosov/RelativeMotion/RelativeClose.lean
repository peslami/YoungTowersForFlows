module

public import Flows.Anosov.RelativeMotion.RelativeProfiles

/-! # Proximity of a slice to its reference orbit -/

@[expose] public section
open Set Real Filter
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {U : Box A} {n : ℕ} {s : Finset (Box A)} {δ r : ℝ}

/-- Close slice.
Track the slice and its disk projection at all integer times. -/
def Close (R : Slice U n r) (δ : ℝ) :=
  let p := R.point R.x₀ R.y₀
  ∀ x ∈ R.I, ∀ y ∈ R.J, ∀ i ≤ n,
    dist (A.act i (R.point x y)) (A.act i p) < δ ∧
    dist (A.act i (disk U.b (x,y))) (A.act i p) < δ ∧
    U.b (disk U.b (x,y)) = ((x,y),0)

/-- Uniform proximity.
Choose a slice radius independently of the length of the itinerary. -/
theorem close_slices (s : Finset (Box A)) (hn : s.Nonempty)
    (hc : ∀ p : M, ∃ W ∈ s, p ∈ W.core) (hδ : 0 < δ) :
    ∃ r > 0, ∀ U ∈ s, ∀ n (R : Slice U n r),
      (U.b (R.point R.x₀ R.y₀)).2 = 0 → Close R δ := by
  obtain ⟨a,ha,h⟩ := common s hn hc
  obtain ⟨K,c,hK,hc,hb⟩ := Plante.rates A
  choose ε hε he using fun W : Box A => W.project_close hδ
  obtain ⟨V,hV,hv⟩ := Finset.exists_min_image s ε hn
  let r := min a (min δ (ε V))/(4*K)
  have hr : 0 < r := div_pos (lt_min ha (lt_min hδ (hε V))) (by positivity)
  have hl : 2*K*r < min a (min δ (ε V)) := by
    have hpos := lt_min ha (lt_min hδ (hε V))
    unfold r
    field_simp
    linarith
  refine ⟨r,hr,?_⟩
  intro U hu n R hz
  let p := R.point R.x₀ R.y₀
  obtain ⟨T,hT,_,hf⟩ := h U hu p R.reference n
  have hp : p ∈ U.outerBox := by
    simpa only [hT] using T.start (hf p (by intro i _; simpa using ha))
  have he' : U.base p = p := by
    rw [(U.project hp).2.1,show (U.b p).2 = 0 from hz,neg_zero,A.zero]
  intro x hx y hy
  let q := R.point x y
  have ht (i : ℕ) (hi : i ≤ n) :
      dist (A.act i q) (A.act i p) < a ∧ dist (A.act i q) (A.act i p) < δ ∧
      dist (A.act i q) (A.act i p) < ε U := by
    have hd := (R.joins hx hy).bound (t := i) hr.le
      ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hi⟩ hK hc hb
    have hh := lt_min_iff.mp (hd.trans_lt hl)
    exact ⟨hh.1,(lt_min_iff.mp hh.2).1,((lt_min_iff.mp hh.2).2).trans_le (hv U hu)⟩
  have hq : q ∈ U.outerBox := by
    simpa only [hT] using T.start (hf q (fun i hi => (ht i hi).1))
  have hd : dist q p < ε U := by
    simpa only [Nat.cast_zero,A.zero] using (ht 0 (Nat.zero_le _)).2.2
  have hg : (U.b q).1 = (x,y) := R.labels x hx y hy
  have hu' : U.base q = disk U.b (x,y) := by rw [Box.base,hg]
  intro i hi
  have hm := he U p hp q hq hd i (ht i hi).2.2
  rw [hu',he'] at hm
  exact ⟨(ht i hi).2.1,hm,by rw [← hu',(U.project hq).1,hg]⟩

end Flows.Anosov.Relative
