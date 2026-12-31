module

public import Flows.Framework.Towers.WordStrips
public import Flows.Framework.Criteria.UniformNonintegrabilityDistortion

/-! # Uniform contraction of relative cylinder diameters -/

@[expose] public section
open Set Function
namespace Flows.Framework.IntervalBranches.Presents
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {D : IntervalBranches ι} {u : X → ℝ} {width : List ι → ℝ} {L : ℝ}
variable (h : D.Presents T u)
include h

/-- Ordered triples. On the interval between the
outer arguments each inverse composition is continuous and
injective. Its orientation can depend on the word. -/
theorem ordered (hu : range u = D.I) (w : List ι) {x p z : X}
    (hx : u x ≤ u p) (hz : u p ≤ u z) :
    |u (T.B.back w x)-u (T.B.back w p)| + |u (T.B.back w p)-u (T.B.back w z)| =
      |u (T.B.back w x)-u (T.B.back w z)| := by
  let _ := T.alphabet
  let a (j : ℕ) := if h : j < w.length then w.get ⟨j,h⟩ else Classical.arbitrary ι
  have ha : pastWord a w.length = w := by
    unfold pastWord
    refine Eq.trans (congrArg List.ofFn ?_) (List.ofFn_get w)
    funext i
    simp [a,i.isLt]
  let f := D.point a w.length
  have he (t : X) : f (u t) = u (T.B.back w t) := by unfold f; rw [h.point_eq,ha]
  have hi : InjOn f D.I := by
    rw [← hu]
    rintro _ ⟨y,rfl⟩ _ ⟨v,rfl⟩ h'
    rw [he,he] at h'
    have hh := congrArg (T.F^[w.length]) (h.injective h')
    rw [T.strips.word_right,T.strips.word_right] at hh
    exact congrArg u hh
  have hc : ContinuousOn f D.I := fun t ht => (D.point_deriv a _ t ht).continuousWithinAt
  have hs := D.convex.ordConnected.out (h.inside x) (h.inside z)
  have h₀ := hx.trans hz
  rw [← he,← he,← he]
  rcases (hc.mono hs).strictMonoOn_of_injOn_Icc' h₀ (hi.mono hs) with hm | hm
  · have h₁ := hm.monotoneOn (left_mem_Icc.mpr h₀) ⟨hx,hz⟩ hx
    have h₂ := hm.monotoneOn ⟨hx,hz⟩ (right_mem_Icc.mpr h₀) hz
    rw [abs_of_nonpos (sub_nonpos.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    ring
  · have h₁ := hm.antitoneOn (left_mem_Icc.mpr h₀) ⟨hx,hz⟩ hx
    have h₂ := hm.antitoneOn ⟨hx,hz⟩ (right_mem_Icc.mpr h₀) hz
    rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr h₂),
      abs_of_nonneg (sub_nonneg.mpr (h₂.trans h₁))]
    ring

/-- The missing part of a child interval.
At least one side of any pair of distance at most lam leaves
a gap of size at least (1-lam)/4 in the unit interval. -/
theorem shrink (hu : range u = D.I) (hd : D.Distortion L) (hl : 1 ≤ L)
    (hw : Diameters T u width) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ i w, width (i :: w) ≤ ρ * width w := by
  have hp := zero_lt_one.trans_le hl
  let g := (1-D.lam)/4
  have hg : 0 < g := div_pos (sub_pos.mpr D.strict) (by norm_num)
  have hg' : g < 1 := by unfold g; linarith [D.positive]
  have hj : 0 < L⁻¹*g := by positivity
  have hj' : L⁻¹*g < 1 := (mul_le_of_le_one_left hg.le (inv_le_one_of_one_le₀ hl)).trans_lt hg'
  refine ⟨1-L⁻¹*g,sub_pos.mpr hj',sub_lt_self _ hj,fun i w => ?_⟩
  have hex : ∃ x z : X, D.lam + 2*g < u z - u x := by
    have hb : D.lam + 2*g < width [] := by rw [hw.unit]; unfold g; linarith [D.strict]
    obtain ⟨r,⟨x,z,rfl⟩,hr⟩ := (hw.diameter []).exists_between hb
    rcases lt_abs.mp (show D.lam + 2*g < |u x-u z| from hr.1) with h' | h'
    · exact ⟨z,x,h'⟩
    exact ⟨x,z,by linarith⟩
  obtain ⟨x,z,hxz⟩ := hex
  have hw₀ : 0 ≤ width w := (abs_nonneg _).trans ((hw.diameter w).1 ⟨x,z,rfl⟩)
  have hb (p q : X) (he : g ≤ |u p-u q|) :
      L⁻¹ * width w * g ≤ |u (T.B.back w p)-u (T.B.back w q)| :=
    (mul_le_mul_of_nonneg_left he (by positivity)).trans (h.compare hd hp hw w p q).1
  have aux (p q : X) (hpq : u p ≤ u q) (hs : |u p-u q| ≤ D.lam) :
      |u (T.B.back w p)-u (T.B.back w q)| ≤ (1-L⁻¹*g)*width w := by
    rcases le_or_gt g (u p-u x) with he | he
    · have hi := h.ordered hu w (show u x ≤ u p by linarith) hpq
      have hj := hb x p (by rw [abs_sub_comm]; exact he.trans (le_abs_self _))
      have hk := (hw.diameter w).1 ⟨x,q,rfl⟩
      linarith only [hi,hj,hk]
    · have hz : g ≤ u z-u q := by linarith [(abs_le.mp hs).1]
      have hi := h.ordered hu w hpq (show u q ≤ u z by linarith)
      have hj := hb q z (by rw [abs_sub_comm]; exact hz.trans (le_abs_self _))
      have hk := (hw.diameter w).1 ⟨p,z,rfl⟩
      linarith only [hi,hj,hk]
  apply (hw.diameter (i::w)).2
  rintro _ ⟨p,q,rfl⟩
  have hs (a b : X) : |u (T.B.inverse i a)-u (T.B.inverse i b)| ≤ D.lam :=
    (h.back_bound [i] a b).trans (by
      rw [List.length_singleton,pow_one]
      exact mul_le_of_le_one_right D.positive.le (D.unit _ (h.inside a) _ (h.inside b)))
  rcases le_total (u (T.B.inverse i p)) (u (T.B.inverse i q)) with he | he
  · exact aux _ _ he (hs p q)
  rw [abs_sub_comm]
  exact aux _ _ he (hs q p)

end
end Flows.Framework.IntervalBranches.Presents
