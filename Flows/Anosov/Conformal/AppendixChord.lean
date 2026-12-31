module

public import Flows.Anosov.Conformal.AppendixEndpoints

/-! # Comparing terminal arc lengths by subdivision -/

@[expose] public section
open Set Filter MeasureTheory Real Function Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]
    {φ : M → ℝ} {α K a R P r σ t : ℝ}

namespace LeafDistance
variable {D E : LeafDistance A ℝ a} {L δ τ J : ℝ} {V : ℝ → Set ℝ} {d' : M → M → ℝ}
    {C : Set (LeafDistance A ℝ a)} {c B : ℝ≥0∞}

/-- Subdivision by target distance. Stop successively when
the image first spans a prescribed length. Only the existence of a crossing
is needed. No monotonicity of the image coordinate is assumed. -/
theorem subdivision {F : ℝ → ℝ} {l d : ℝ} (hl : 0 < l) (n : ℕ)
    {p q : ℝ} (hf : ContinuousOn F (uIcc p q))
    (hh : ∀ x ∈ uIcc p q, ∀ y ∈ uIcc p q, dist (F x) (F y) = l → d ≤ dist x y)
    (he : n*l ≤ dist (F p) (F q)) : n*d ≤ dist p q := by
  induction n generalizing p q with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at he ⊢
    have hc : ContinuousOn (fun x => dist (F p) (F x)) (uIcc p q) :=
      fun x hx => continuousWithinAt_const.dist (hf x hx)
    obtain ⟨z,hz,he'⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc
      right_mem_uIcc hc (show l ∈ Icc (dist (F p) (F p)) (dist (F p) (F q)) from
        ⟨by simpa using hl.le,by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩)
    have hp := hh p left_mem_uIcc z hz he'
    have hs : uIcc z q ⊆ uIcc p q := uIcc_subset_uIcc hz right_mem_uIcc
    have hq := ih (hf.mono hs) (fun x hx y hy => hh x (hs hx) y (hs hy))
      (by linarith only [he,he',dist_triangle (F p) (F z) (F q)])
    have hu : dist p z + dist z q = dist p q := by
      simp only [Real.dist_eq]
      rcases mem_uIcc.mp hz with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr h.2),
          abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2))]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr h.1),
          abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2))]
        ring
    linarith only [hp,hq,hu]

/-- Uniform short chords. In arclength coordinates a
short enough arc has length bounded by any prescribed factor greater than
one times the distance of its endpoints in the manifold. -/
def Chords (C : Set (LeafDistance A ℝ a)) : Prop :=
  ∀ k : ℝ, 1 < k → ∃ R : ℝ, 0 < R ∧ ∀ D ∈ C, ∀ x y, dist x y < R →
    dist x y ≤ k * dist (D.point x) (D.point y)

/-- Stability of terminal length. If a continuous image of
the source interval stays uniformly close point by point, a fixed error
in its length is impossible. Choose the subdivision before the tolerance. -/
theorem Chords.length (h : Chords C) (hr : 0 < r) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ D ∈ C, ∀ E ∈ C, ∀ F : ℝ → ℝ, ∀ p q, ContinuousOn F (uIcc p q) →
    dist p q < r → (∀ z ∈ uIcc p q, dist (D.point z) (E.point (F z)) < ε) →
      dist (F p) (F q) ≤ r + η := by
  obtain ⟨k,hk,he⟩ := exists_between (show 1 < (r+η)/r by
    rw [lt_div_iff₀ hr]; linarith)
  have hk' := zero_lt_one.trans hk
  obtain ⟨R,hR,hc⟩ := h k hk
  obtain ⟨n,hn⟩ := exists_nat_gt ((r+η)/R)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let l := (r+η)/(n:ℝ)
  let d := r/(n:ℝ)
  have hl : 0 < l := by unfold l; positivity
  have hl' : l < R := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hR).mp hn)
  have hd : k*d < l := by
    unfold d l
    rw [← mul_div_assoc]
    exact (div_lt_div_iff_of_pos_right hn').mpr ((lt_div_iff₀ hr).mp he)
  have hs : 0 < (l/k-d)/2 :=
    half_pos (sub_pos.mpr ((lt_div_iff₀' hk').mpr hd))
  refine ⟨_,hs,fun D hD E hE F p q hf hp ht => ?_⟩
  by_contra! hq
  have hb : (n:ℝ)*l ≤ dist (F p) (F q) := by
    unfold l
    rw [mul_div_cancel₀ _ hn'.ne']
    exact hq.le
  have h₁ : ∀ x ∈ uIcc p q, ∀ y ∈ uIcc p q, dist (F x) (F y) = l → d ≤ dist x y := by
    intro x hx y hy hxy
    have h₂ := hc E hE (F x) (F y) (hxy.trans_lt hl')
    rw [hxy] at h₂
    have h₃ : dist (D.point x) (D.point y) ≤ dist x y := by
      simpa [D.initial,A.zero] using D.ambient 0 x y
    linarith only [(div_le_iff₀' hk').mpr h₂,ht x hx,ht y hy,h₃,
      dist_comm (D.point x) (E.point (F x)),
      dist_triangle (E.point (F x)) (D.point x) (E.point (F y)),
      dist_triangle (D.point x) (D.point y) (E.point (F y))]
  have hh := subdivision hl n hf h₁ hb
  unfold d at hh
  rw [mul_div_cancel₀ _ hn'.ne'] at hh
  exact hp.not_ge hh

end LeafDistance
end Flows.Anosov.Flow
