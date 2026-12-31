module

public import Flows.Anosov.RelativeMotion.RelativeIntegrated

/-! # Transfer of the terminal separation -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y a b c d z G l : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Terminal width condition.
Require a positive lower bound for the image width. -/
structure Reached (R : Slice U n P.r) (S : Itinerary A n) (c d l : ℝ) : Prop where
  positive : 0 < l
  order : c < d
  inside : Icc c d ⊆ R.I
  final : l ≤ |coord S.f n d - coord S.f n c|

/-- Expansion estimate.
Compare the terminal width with the derivative at the reference label. -/
theorem AtReference.growth (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) :
    l ≤ exp P.osc * (|deriv (coord S.f n) x| * (d-c)) :=
  hw.final.trans (width (P.regular h.tracked).1 hw.order hw.inside h.initial
    (P.distortion h.tracked le_rfl)).1

/-- Separation estimate.
Allow either orientation of the initial and terminal intervals. -/
theorem AtReference.separation (h : AtReference P R S x y J w j G)
    (hab : uIcc a b ⊆ R.I) :
    |deriv (coord S.f n) x| * |b-a| ≤ exp P.osc *
      dist (coord S.f n b) (coord S.f n a) := by
  have hh {u v : ℝ} (hu : u < v) (hs : uIcc u v ⊆ R.I) :=
    (width (P.regular h.tracked).1 hu (Icc_subset_uIcc.trans hs) h.initial
      (P.distortion h.tracked le_rfl)).2
  rw [Real.dist_eq]
  rcases lt_trichotomy a b with h'|rfl|h'
  · rw [abs_of_pos (sub_pos.mpr h')]
    exact hh h' hab
  · simp
  rw [uIcc_comm] at hab
  rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h'),abs_sub_comm]
  exact hh h' hab

/-- Transfer of separation.
Use the whole interval to normalize the shorter one. -/
theorem transfer {D L w t u : ℝ} (hl : 0 < l) (hw : 0 ≤ w) (ht : 0 ≤ t)
    (hg : l ≤ exp D * (L*w)) (hs : L*t ≤ u) :
    t ≤ exp D / l * w * u := by
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left hg ht).trans
    ((show t * (exp D * (L*w)) = exp D*w*(L*t) by ring).trans_le
      (mul_le_mul_of_nonneg_left hs (by positivity)))

/-- Initial width bound.
Convert the terminal distance to the chosen Hölder power. -/
theorem AtReference.initial_width (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (hab : uIcc a b ⊆ R.I) :
    |b-a| ≤ 4 * (exp P.osc / l * exp P.osc) * (d-c) *
      dist (coord S.f n b) (coord S.f n a) ^ P.α := by
  have hr := sub_pos.mpr hw.order
  have hl := hw.positive
  have ht := transfer hl hr.le (abs_nonneg _) (h.growth hw) (h.separation hab)
  have ha := full_coord h.tracked le_rfl (hab left_mem_uIcc) R.hy
  have hb := full_coord h.tracked le_rfl (hab right_mem_uIcc) R.hy
  have hu := labels_power ha.1 hb.1 P.interval (P.smaller.trans P.unit).le
  rw [← Real.dist_eq] at hu
  exact ht.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (exp_pos _).le) (by positivity)).trans_eq (by ring))

end Flows.Anosov.Relative
