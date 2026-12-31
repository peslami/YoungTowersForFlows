import Flows.Billiards3D.Visits.VisitResidue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Lemma 20.6(ii). Constants for a single test -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Visits

variable {X : Type} [MeasurableSpace X] {U : Set (Measure X)}
variable {F : X → X} {g h : X → ℝ} {a b : ℝ} {m : ℕ}
open Real
variable {ψ : X → ℝ} {μ : Measure X}

/-- For Lemma 20.6. The universal threshold in the lower visit bound. -/
def fraction := (1 - exp (-1)) / 8

/-- Fraction pos. -/
theorem fraction_pos : 0 < fraction := by
  unfold fraction
  have : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Exp diff. -/
theorem exp_diff {x y : ℝ} (hx : 0 ≤ x) :
    exp (-x) - exp (-y) ≤ |x-y| := by
  calc
    _ = exp (-x) * (1 - exp (x-y)) := by
      rw [mul_sub,mul_one,← exp_add,show -x+(x-y) = -y by ring]
    _ ≤ exp (-x) * |x-y| := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      linarith [add_one_le_exp (x-y),neg_le_abs (x-y)]
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hx))

/-- Exp lip. -/
theorem exp_lip {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x-y| :=
  abs_sub_le_iff.mpr ⟨exp_diff hx,by rw [abs_sub_comm x y]; exact exp_diff hy⟩

/-- Chord. -/
theorem chord {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    exp (-x) ≤ 1 - (8*fraction)*x := by
  have h := convexOn_exp.2 (mem_univ (-1)) (mem_univ 0)
    hx.1 (sub_nonneg.mpr hx.2) (show x+(1-x) = 1 by ring)
  simp only [smul_eq_mul,mul_neg_one,mul_zero,add_zero,exp_zero,mul_one] at h
  unfold fraction
  linarith

/-- Initial deficit in the integral of the exponential. -/
theorem deficit [IsFiniteMeasure μ] (hu : μ univ = 1) (hm : Measurable ψ)
    (hb : ∀ x, ψ x ∈ Icc (0:ℝ) 1) :
    (∫ x, exp (-ψ x) ∂μ) ≤ 1 - (8*fraction)*(∫ x, ψ x ∂μ) := by
  have hi : Integrable ψ μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
      exact (hb x).2)
  have he : Integrable (fun x => exp (-ψ x)) μ := Integrable.of_bound
    hm.neg.exp.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_one_iff]
      exact neg_nonpos.mpr (hb x).1)
  refine (integral_mono he ((integrable_const 1).sub (hi.const_mul (8*fraction)))
    (fun x => chord (hb x))).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) (hi.const_mul _),integral_const,
    Measure.real,hu,ENNReal.toReal_one,one_smul,integral_const_mul]

end Flows.Billiards3D.Visits
