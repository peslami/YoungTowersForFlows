module

public import Flows.Anosov.Equilibrium.AppendixSharpSegment
public import Flows.Anosov.Equilibrium.AppendixLabelDerivative

/-! # Uniform chord scale and expansion along arclength lines -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

/-- Uniform chord comparison.
A Lebesgue number for the scalar coordinate neighborhoods applies to every short segment. -/
theorem short_chord_at (A : Flow M) {k : ℝ} (hk : 1 < k) :
    ∃ δ > 0, ∀ γ x y, A.UnstableSegment γ x y → A.arcCoord γ x y < δ →
      A.arcCoord γ x y ≤ k * dist (γ x) (γ y) := by
  let := A.compact
  obtain ⟨_,_,_,_,_,_,_,hc,_⟩ := Passage.disk_atlas A
  have hh (p : M) : ∃ r > 0, ∀ γ x y, A.UnstableSegment γ x y →
      MapsTo γ (Icc x y) (ball p r) → A.arcCoord γ x y ≤ k * dist (γ x) (γ y) := by
    obtain ⟨U,_,hu⟩ := hc p
    exact U.adapted.local_chord_at hk hu.1
  choose r hr g using hh
  obtain ⟨δ,hδ,h⟩ := lebesgue_number_lemma_of_metric
    (c := fun p => ball p (r p)) isCompact_univ (fun _ => isOpen_ball)
    (fun p _ => mem_iUnion.mpr ⟨p,mem_ball_self (hr p)⟩)
  refine ⟨δ,hδ,?_⟩
  intro γ x y hs hl
  obtain ⟨p,hp⟩ := h (γ x) (mem_univ _)
  apply g p γ x y hs
  intro z hz
  apply hp
  rw [mem_ball,dist_comm]
  have hd := hs.dist_le (left_mem_Icc.mpr hs.lt.le) hz hz.1
  rw [show A.arcCoord γ x x = 0 by simp [arcCoord],sub_zero] at hd
  exact hd.trans_lt ((hs.coord_strict.monotoneOn hz (right_mem_Icc.mpr hs.lt.le)
    hz.2).trans_lt hl)

/-- Uniform factor two. -/
theorem short_chord (A : Flow M) :
    ∃ δ > 0, ∀ γ x y, A.UnstableSegment γ x y → A.arcCoord γ x y < δ →
      A.arcCoord γ x y ≤ 2 * dist (γ x) (γ y) :=
  short_chord_at A (by norm_num)

namespace LeafDistance
variable {a : ℝ} {D : LeafDistance A ℝ a}

/-- Terminal chords.
The same short scale works at every time and on every complete unit speed line. -/
theorem line_chord_at (A : Flow M) {k : ℝ} (hk : 1 < k) :
    ∃ δ > 0, ∀ D : LeafDistance A ℝ a, D.UnitLine → ∀ t p q : ℝ, D.d t p q < δ →
      D.d t p q ≤ k * dist (A.act t (D.point p)) (A.act t (D.point q)) := by
  obtain ⟨δ,hδ,g⟩ := short_chord_at A hk
  refine ⟨δ,hδ,?_⟩
  intro D h t p q hd
  have hh : A.RegularCurve (A.act t ∘ D.point) := RegularCurve.translate h.regular t
  rw [h.length] at hd ⊢
  rcases lt_trichotomy p q with hq|rfl|hq
  · rw [(hh.length_eq hq).1] at hd ⊢
    exact g _ _ _ (hh _ _ hq) hd
  · simp
  rw [dist_comm,(hh.length_eq hq).1] at hd ⊢
  rw [dist_comm]
  exact g _ _ _ (hh _ _ hq) hd

/-- Terminal factor two. -/
theorem line_chord (A : Flow M) :
    ∃ δ > 0, ∀ D : LeafDistance A ℝ a, D.UnitLine → ∀ t p q : ℝ, D.d t p q < δ →
      D.d t p q ≤ 2 * dist (A.act t (D.point p)) (A.act t (D.point q)) :=
  line_chord_at A (by norm_num)

/-- Uniform one-step upper bound.
Evaluate the multiplier after one unit of time at a single intermediate point. -/
theorem line_step (A : Flow M) :
    ∃ L > 0, ∀ D : LeafDistance A ℝ a, D.UnitLine → ∀ t p q : ℝ,
      D.d (t+1) p q ≤ L * D.d t p q := by
  obtain ⟨_,L,_,hL,hb⟩ := short_multiplier A
  refine ⟨L,hL,?_⟩
  intro D h t p q
  have hh : A.RegularCurve (A.act t ∘ D.point) := RegularCurve.translate h.regular t
  have hg : A.RegularCurve (A.act (t+1) ∘ D.point) := RegularCurve.translate h.regular _
  have ht (x y : ℝ) (hxy : x < y) : A.arcCoord (A.act (t+1) ∘ D.point) x y ≤
      L * A.arcCoord (A.act t ∘ D.point) x y := by
    obtain ⟨z,_,he⟩ := (hh _ _ hxy).coord_ratio 1
      (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy
    have hf : A.act 1 ∘ (A.act t ∘ D.point) = A.act (t+1) ∘ D.point := by
      ext w
      simp only [Function.comp_apply,A.add,add_comm (1:ℝ) t]
    have hz (f : ℝ → M) : A.arcCoord f x x = 0 := by simp [arcCoord]
    rw [hf,hz,hz,sub_zero,sub_zero] at he
    rw [he]
    exact mul_le_mul_of_nonneg_right (hb 1 (by norm_num) _).2
      (dist_nonneg.trans (hh.length_eq hxy).2)
  rw [h.length,h.length]
  rcases lt_trichotomy p q with hq|rfl|hq
  · rw [(hg.length_eq hq).1,(hh.length_eq hq).1]
    exact ht p q hq
  · simp
  rw [dist_comm,dist_comm (A.arcCoord (A.act t ∘ D.point) 0 p),
    (hg.length_eq hq).1,(hh.length_eq hq).1]
  exact ht q p hq

end LeafDistance
end Flows.Anosov.Flow
