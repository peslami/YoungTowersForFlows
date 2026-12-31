module

public import Flows.Framework.ReturnMaps.PlaqueCoding

/-! # From forward contraction to shrinking stable images -/

@[expose] public section
open MeasureTheory Set Function Filter Topology
namespace Flows.Framework
open Tower Past
variable {Y ι : Type*} [MetricSpace Y]
namespace ShrinkingPlaque
variable {S X : Type*} {f : S → S} {p : X × Y → S}
    {e : ι → Y → Y} {pre : ι → X → X} {l : ι → ℕ}

omit [MetricSpace Y] in
/-- Arrival on a fixed plaque. Read the word
backwards from the prescribed arrival future. The same departure
future and number of steps work for the entire stable plaque. -/
theorem arrival (hl : ∀ i, 0 < l i)
    (hit : ∀ i x y, f^[l i] (p (pre i x,y)) = p (x,e i y))
    (w : List ι) (x : X) :
    ∃ z n, w.length ≤ n ∧ ∀ y, f^[n] (p (z,y)) = p (x,w.foldr e y) := by
  induction w generalizing x with
  | nil => exact ⟨x,0,le_rfl,fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨z,n,hn,he⟩ := ih (pre i x)
    refine ⟨z,l i + n,?_,fun y => ?_⟩
    · rw [List.length_cons,add_comm (l i)]
      exact Nat.add_le_add hn (hl i)
    · rw [iterate_add_apply,he,hit,List.foldr_cons]

variable [MetricSpace S] [CompactSpace Y]

/-- Contraction in the plaque coordinate. The
inverse chart is uniformly continuous on a single compact arrival
plaque. Uniformity over arrival plaques is unnecessary. -/
theorem shrink (hl : ∀ i, 0 < l i)
    (hit : ∀ i x y, f^[l i] (p (pre i x,y)) = p (x,e i y))
    (x : X) (hc : Continuous fun y => p (x,y)) (hi : Injective fun y => p (x,y))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hs : ∀ z y v n, dist (f^[n] (p (z,y))) (f^[n] (p (z,v))) ≤ δ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : List ι, w.length = n → ∀ y v,
      dist (w.foldr e y) (w.foldr e v) < ε := by
  let u := (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let _ := isCompact_iff_compactSpace.mp (isCompact_range hc)
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u.symm.continuous) ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hr))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro w hw y v
  obtain ⟨z,m,hm,he⟩ := arrival hl hit w x
  have hdist := (hs z y v m).trans_lt (hN m ((hn.trans hw.ge).trans hm))
  rw [he,he] at hdist
  simpa only [Homeomorph.symm_apply_apply] using
    h (a := u (w.foldr e y)) (b := u (w.foldr e v)) hdist

/-- Uniform diameter bound. Include zero in
the supremum so the estimate also covers empty word families. -/
theorem diameters
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ w : List ι, w.length = n → ∀ y v,
      dist (w.foldr e y) (w.foldr e v) < ε) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧
      ∀ (w : List ι) (y z : Y), dist (w.foldr e y) (w.foldr e z) ≤ d w.length := by
  let A (n : ℕ) : Set ℝ := insert 0 {r | ∃ w : List ι, w.length = n ∧
    ∃ y v, r = dist (w.foldr e y) (w.foldr e v)}
  obtain ⟨K,hK⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := Y)).isBounded
  have hb (n) : BddAbove (A n) := by
    refine ⟨max 0 K,?_⟩
    rintro r (rfl | ⟨w,_,y,v,rfl⟩)
    · exact le_max_left _ _
    · exact (hK (mem_univ _) (mem_univ _)).trans (le_max_right _ _)
  refine ⟨fun n => sSup (A n),Metric.tendsto_nhds.mpr ?_,fun w y z =>
    le_csSup (hb _) (Or.inr ⟨w,rfl,y,z,rfl⟩)⟩
  intro ε hε
  filter_upwards [h (ε/2) (half_pos hε)] with n hn
  have hz : (0 : ℝ) ∈ A n := Or.inl rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_csSup (hb n) hz)]
  refine lt_of_le_of_lt (csSup_le ⟨0,hz⟩ ?_) (half_lt_self hε)
  rintro r (rfl | ⟨w,hw,y,v,rfl⟩)
  · exact (half_pos hε).le
  · exact (hn w hw y v).le

/-- Stable images from forward contraction.
The bound on forward iterates is in the section metric. -/
noncomputable def ofForward (he : ∀ i, Continuous (e i)) (hl : ∀ i, 0 < l i)
    (hit : ∀ i x y, f^[l i] (p (pre i x,y)) = p (x,e i y))
    (x : X) (hc : Continuous fun y => p (x,y)) (hi : Injective fun y => p (x,y))
    {δ : ℕ → ℝ} (hd : Tendsto δ atTop (𝓝 0))
    (hs : ∀ z y v n, dist (f^[n] (p (z,y))) (f^[n] (p (z,v))) ≤ δ n) :
    ShrinkingPlaque Y ι :=
  let h := diameters (fun _ hε => shrink hl hit x hc hi hd hs hε)
  ⟨e,he,h.choose,h.choose_spec.1,h.choose_spec.2⟩

end ShrinkingPlaque
end Flows.Framework
