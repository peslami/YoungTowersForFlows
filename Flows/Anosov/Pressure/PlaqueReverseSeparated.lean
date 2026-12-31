module

public import Flows.Anosov.Pressure.PlaqueReverseWeight

/-! # Separation of projections of reversed segments -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open Visits
variable {Q b u n : ℝ} {G : LeafDistance A.backward ℝ a}

/-- Separation after reversing.
At the first crossing in reverse time, the forward images are still
well separated. Contraction in the opposite direction then gives the
required lower bound at the forward terminal time. -/
theorem reverse_separated (ha : 0 < a) (hu : 0 ≤ u) (he : exp (-a*u) ≤ 1/2)
    {x y v w : ℝ}
    (hh : ∃ k : ℕ, k ≤ n ∧ r/3 <
      dist (A.backward.act k (G.point x)) (A.backward.act k (G.point y)))
    (hx : ∀ t ≥ 0, dist (A.act t (A.act s (D.point v)))
      (A.act t (A.act (-n) (G.point x))) < r/24)
    (hy : ∀ t ≥ 0, dist (A.act t (A.act s (D.point w)))
      (A.act t (A.act (-n) (G.point y))) < r/24) :
    r/2 < D.d (s+n+u) v w := by
  obtain ⟨k,hk,h⟩ := hh
  have h₁ := hx (n-k) (sub_nonneg.mpr hk)
  have h₂ := hy (n-k) (sub_nonneg.mpr hk)
  rw [A.add,A.add,show n-k+-n = -(k:ℝ) by ring,dist_comm] at h₁
  rw [A.add,A.add,show n-k+-n = -(k:ℝ) by ring] at h₂
  rw [backward_act] at h
  have ht : n-k+s ≤ s+n := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₃ := (D.contract _ _ ht v w).trans
    (mul_le_of_le_one_left (dist_nonneg.trans (D.ambient _ _ _))
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
        (sub_nonneg.mpr ht))))
  refine restore_separation hu he ?_
  linarith only [h,h₁,h₂,(D.ambient _ v w).trans h₃,
    dist_triangle4 (A.act (-k) (G.point x)) (A.act (n-k+s) (D.point v))
      (A.act (n-k+s) (D.point w)) (A.act (-k) (G.point y))]


end Flows.Anosov.Flow.LeafDistance
