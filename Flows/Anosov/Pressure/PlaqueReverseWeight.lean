module

public import Flows.Anosov.Pressure.PlaqueTrackAll

/-! # Cost comparison for reversed orbit segments -/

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

/-- Reversing the time interval.
The starting point for the forward integral is the terminal point
of the reversed segment. -/
theorem reverse_cost (A : Flow M) (hf : Continuous φ) (x : M) (P t : ℝ) :
    A.backward.logCost φ P t x = A.logCost φ P t (A.act (-t) x) := by
  have hh := Visits.total_add A hf (-t) t x
  rw [neg_add_cancel,show total A φ 0 x = 0 by simp [total]] at hh
  rw [logCost_backward,logCost]
  linarith only [hh]

/-- Weight comparison.
Round the reversed segment up by at most one. Both extra forward pieces
have fixed durations, independent of the segment. -/
theorem reverse_weight (hf : HolderControl φ α K) (hα : 0 < α)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (ht : t ≤ n) (hn : n ≤ t+1) (x y : M)
    (hw : |total A φ n (A.act s y) - total A φ n (A.act (-n) x)| ≤ B) :
    exp (t*(Q-P) - ((K+|P|)*(1+s+u)+B)) * exp (A.backward.logCost φ Q t x) ≤
      exp (A.logCost φ P (s+n+u) y) := by
  have h₁ := A.backward.logCost_change hf hα x P t n
  rw [abs_of_nonpos (sub_nonpos.mpr ht),reverse_cost A (hf.continuous hα) x P n] at h₁
  have hK := hf.nonneg
  have h₂ := (abs_le.mp (h₁.trans (mul_le_of_le_one_right
    (by positivity) (by linarith only [hn])))).2
  have h₃ := A.logCost_change hf hα y P (s+n) (s+n+u)
  rw [show s+n-(s+n+u) = -u by ring,abs_neg,abs_of_nonneg hu] at h₃
  have h₄ := Visits.total_bound A hf.bound s y
  rw [abs_of_nonneg hs] at h₄
  have h₅ := mul_le_mul_of_nonneg_left (le_abs_self P) hs
  rw [← exp_add,exp_le_exp]
  unfold logCost at h₂ h₃ ⊢
  rw [Visits.total_add A (hf.continuous hα)] at h₃
  linarith only [h₂,(abs_le.mp h₃).2,(abs_le.mp h₄).1,h₅,(abs_le.mp hw).1]


end Flows.Anosov.Flow.LeafDistance
