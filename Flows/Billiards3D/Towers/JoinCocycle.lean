import Flows.Billiards3D.Rectangles.Clauses

/-! # Additivity with the conventions for forward and backward flights -/

open Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Block

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {γ L : ℝ}

/-- Additivity with a common stable origin. -/
theorem a_sub (h₂ : A.Q2 γ L) (x : A.I) (u y v : A.J) :
    A.a x u v - A.a x u y = A.a x y v := by
  simp only [a,forward,Nat.cast_zero,zero_add]
  rw [← ((h₂.1 x u v).1.tsum_sub (h₂.1 x u y).1)]
  refine tsum_congr fun i => ?_
  simp only [diff,sub_sub_sub_cancel_right]

/-- Additivity with a translated unstable origin. -/
theorem b_sub (h₂ : A.Q2 γ L) (y : A.J) (u x v : A.I) (U : ℝ) :
    (A.b y u v - U) - (A.b y u x - U) = A.b y x v := by
  simp only [sub_sub_sub_cancel_right,b,backward,Nat.cast_zero,neg_zero,zero_sub]
  rw [neg_sub_neg,← neg_sub,neg_inj]
  rw [← (h₂.2 y u v).1.tsum_sub (h₂.2 y u x).1]
  refine tsum_congr fun i => ?_
  simp only [diff,sub_sub_sub_cancel_right]

/-- Bound on the unstable offset before the common translation. -/
theorem b_bound (h₂ : A.Q2 γ L) (y : A.J) (x v : A.I) :
    |A.b y x v| ≤ L * dist (A.point (x,y)) (A.point (v,y)) := by
  have h := (h₂.2 y x v).2 0
  simp only [Nat.cast_zero,mul_zero,exp_zero,mul_one] at h
  exact (le_add_of_nonneg_left dist_nonneg).trans h

end Flows.Billiards3D.Section.Block
