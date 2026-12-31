import Flows.Billiards3D.Fronts.FrontHolderBalance

/-! # Arbitrary Hölder norms in the front estimate -/

open Billiard3D MeasureTheory Set Filter Metric Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion FlightLayer
variable {T : Table} {h : T.FiniteHorizon} {d g : Phase T → ℝ} {δ α L : ℝ}

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {o : X → Phase T}
    {f : X → ℝ} {N A c W t : ℝ} {k q : Phase T → ℝ}

/-- Observation of arbitrary norm.
The constant is chosen before both the front measure and the test.
This includes the zero observable. -/
theorem holder_test (h : T.FiniteHorizon) :
    ∃ B > 0, ∀ {R : ℝ}, 1 ≤ R → ∀ {c t : ℝ}, 0 < c → 0 ≤ t →
      ∀ {ν : Measure X} {o : X → Phase T} {f : X → ℝ} {N : ℝ},
      TestBound h ν o f (N*(R*exp (-c*t))) →
      TestBound h ν o (fun _ => 1) (R*exp (-c*t)) →
      ν univ = 1 → Measurable o → AEStronglyMeasurable f ν →
      0 ≤ N → (∀ᵐ x ∂ν, |f x| ≤ N) →
      ∀ {α : ℝ}, 0 < α → α ≤ 1 → ∀ {g : Phase T → ℝ} {L : ℝ}, HolderControl g α L →
      |(∫ x, f x * g (o x) ∂ν) - (∫ x, f x ∂ν) * (∫ p, g p ∂vol h)| ≤
        B*R*exp (-(α*c/2)*t)*N*L := by
  obtain ⟨B,hB,h'⟩ := TestBound.unit_holder (X := X) h
  refine ⟨B,hB,?_⟩
  intro R hR c t hc ht ν o f N hw h₁ hn ho hf hN hb α ha ha' g L hg
  rcases hg.nonneg.eq_or_lt with hL | hL
  · have hz : g = fun _ => 0 := funext fun p => norm_le_zero_iff.mp ((hg.bound p).trans hL.ge)
    simp [hz,← hL]
  have hu : HolderControl (fun x => g x / L) α 1 := by
    refine ⟨zero_le_one,fun x => ?_,fun x y => ?_⟩
    · rw [norm_div,Real.norm_of_nonneg hL.le]
      exact (div_le_one hL).mpr (hg.bound x)
    rw [← sub_div,norm_div,Real.norm_of_nonneg hL.le,one_mul,div_le_iff₀ hL,mul_comm]
    exact hg.variation x y
  have hh := h' hR hc ht hw h₁ hn ho hf hN hb ha ha' hu
  simp only [← mul_div_assoc,integral_div,← sub_div,abs_div,abs_of_pos hL] at hh
  exact ((div_le_iff₀ hL).mp hh).trans_eq (by ring)

end Flows.Billiards3D.Front
