module

public import Flows.Anosov.Records.RecordsOverlap
public import Mathlib.Tactic.Linarith

/-! # Integrating the initial weight -/

@[expose] public section
open Real MeasureTheory Set
noncomputable section
namespace Flows.Anosov.Records
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {P E Y : Set X} {w : X → ℝ} {C L r b : ℝ}

/-- Cost at a preceding record.
Combine a square integral bound with the mass of the departing set. -/
theorem origin_cost (hw : Integrable w ν) (hw2 : Integrable (fun x => w x ^ 2) ν)
    (he : E ⊆ P) (hy : 0 < ν.real Y) (hp : ν.real P ≤ 2 * ν.real Y)
    (hb : 0 < b) (hr : 0 < r) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hm : ν.real E ≤ C * r^2 * ν.real P)
    (hs : (∫ x in P, w x ^ 2 ∂ν) ≤ L * b^2 * ν.real P) :
    (∫ x in E, w x ∂ν) / ν.real Y ≤ (L+C) * r * b := by
  have hu : (∫ x in E, 2*r*b * w x ∂ν) ≤ (∫ x in E, r^2 * w x ^ 2 + b^2 ∂ν) := by
    refine integral_mono (hw.integrableOn.const_mul _)
      ((hw2.integrableOn.const_mul _).add (integrable_const _)) ?_
    intro x
    change 2*r*b * w x ≤ r^2 * w x ^ 2 + b^2
    nlinarith [sq_nonneg (r * w x - b)]
  rw [integral_const_mul,integral_add (hw2.integrableOn.const_mul _) (integrable_const _),
    integral_const_mul,setIntegral_const,smul_eq_mul] at hu
  have hi := setIntegral_mono_set hw2.integrableOn (Filter.Eventually.of_forall
    fun x => sq_nonneg (w x)) (Filter.Eventually.of_forall he)
  apply (div_le_iff₀ hy).2
  apply le_of_mul_le_mul_left _ (show 0 < 2*r*b by positivity)
  refine hu.trans ?_
  calc
    _ ≤ r^2 * (L * b^2 * ν.real P) + (C * r^2 * ν.real P) * b^2 :=
      add_le_add (mul_le_mul_of_nonneg_left (hi.trans hs) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
    _ = ((L+C)*r^2*b^2) * ν.real P := by ring
    _ ≤ ((L+C)*r^2*b^2) * (2 * ν.real Y) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end Flows.Anosov.Records
