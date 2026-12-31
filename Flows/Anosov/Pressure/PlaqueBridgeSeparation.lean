module

public import Flows.Anosov.Pressure.PlaqueBridgeTransfer

/-! # Separation at the first integer crossing of a short length -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a δ ε : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A}
variable {φ : M → ℝ} {α K r t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {E : LeafDistance A ℝ a}

/-- Ambient separation at an earlier time.
At the first integer time with length greater than half the initial radius,
the one-step bound still puts the arc in the range of chord comparison. -/
theorem crossing_scale (A : Flow M) (a : ℝ) :
    ∃ δ > 0, ∀ r ∈ Ioo (0:ℝ) δ, ∀ D : LeafDistance A ℝ a, D.UnitLine →
      ∀ x y, dist x y ≤ 2*r → ∀ n : ℕ, r/2 < D.d n x y →
        ∃ k : ℕ, k ≤ n ∧ r/3 < dist (A.act k (D.point x)) (A.act k (D.point y)) := by
  obtain ⟨ρ,hρ,hc⟩ := line_chord_at (a := a) A (show (1:ℝ) < 3/2 by norm_num)
  obtain ⟨L,hL,hs⟩ := line_step (a := a) A
  refine ⟨min (ρ/2) (ρ/L),by positivity,?_⟩
  intro r hr D hD x y hxy n hn
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr.2
  have he (k : ℕ) (hk : r/2 < D.d k x y) (hk' : D.d k x y < ρ) :
      r/3 < dist (A.act k (D.point x)) (A.act k (D.point y)) := by
    linarith only [hk,hc D hD k x y hk']
  induction n with
  | zero =>
    exact ⟨0,le_rfl,he _ hn (by rw [Nat.cast_zero,D.initial]; linarith only [hr₁,hxy])⟩
  | succ n ih =>
    by_cases h : r/2 < D.d n x y
    · obtain ⟨k,hk,hh⟩ := ih h
      exact ⟨k,hk.trans (Nat.le_succ _),hh⟩
    refine ⟨n+1,le_rfl,he _ hn ?_⟩
    rw [Nat.cast_succ]
    refine (hs D hD n x y).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left ((le_of_not_gt h).trans (half_le_self hr.1.le)) hL.le).trans_lt
      ((lt_div_iff₀' hL).mp hr₂)

/-- Separation after transfer.
Tracking to within one twenty-fourth of the radius at each endpoint
leaves a quarter of the radius in the intrinsic distance. -/
theorem separation_transfer {x y u v : ℝ} {n : ℕ} (ha : 0 < a)
    (hh : ∃ k : ℕ, k ≤ n ∧ r/3 < dist (A.act k (D.point x)) (A.act k (D.point y)))
    (hx : ∀ t ≥ 0, dist (A.act t (D.point x)) (A.act t (E.point u)) < r/24)
    (hy : ∀ t ≥ 0, dist (A.act t (D.point y)) (A.act t (E.point v)) < r/24) :
    r/4 < E.d n u v := by
  obtain ⟨k,hk,h⟩ := hh
  have hk' : (k:ℝ) ≤ n := by exact_mod_cast hk
  have he := E.contract k n hk' u v
  have h₁ := he.trans (mul_le_of_le_one_left (dist_nonneg.trans (E.ambient _ _ _))
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sub_nonneg.mpr hk'))))
  have h₂ := hy k (by positivity)
  rw [dist_comm] at h₂
  linarith only [h,hx k (by positivity),h₂,(E.ambient k u v).trans h₁,
    dist_triangle4 (A.act k (D.point x)) (A.act k (E.point u))
      (A.act k (E.point v)) (A.act k (D.point y))]

/-- Restoring the separation.
Use the same extra time for every pair and every duration. -/
theorem restore_separation {u v : ℝ} (ht : 0 ≤ t) (he : exp (-a*t) ≤ 1/2)
    (h : r/4 < D.d s u v) : r/2 < D.d (s+t) u v := by
  have hd := D.contract s (s+t) (le_add_of_nonneg_right ht) u v
  rw [add_sub_cancel_left] at hd
  have hl := hd.trans (mul_le_mul_of_nonneg_right he (dist_nonneg.trans (D.ambient _ _ _)))
  linarith only [hl,h]

end Flows.Anosov.Flow.LeafDistance
