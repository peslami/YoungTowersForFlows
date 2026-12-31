module

public import Flows.Anosov.Scales.ScalesReverseSRB

/-! # Returning to the original direction -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A} {I : Set ℝ}
    {c d p q k η : ℝ}

omit [MeasurableSpace M] in
/-- Double exchange of the circuit.
Recover the original ordered rectangle. -/
theorem twice_exchanged (U : Passage.Box A) {a b z t : ℝ}
    (ha : a ∈ labels U) (hb : b ∈ labels U) (hz : z ∈ labels U) (ht : t ∈ labels U) :
    (A.backward.backward.coefficients (exchange (exchange U)).b).time a b z t =
      (A.coefficients U.b).time a b z t := by
  have h₁ := swapped_time (U := U) (c := (exchange U).b) (reverse_disk U.b) ha hb hz ht
  have h₂ := swapped_time (U := exchange U) (c := (exchange (exchange U)).b)
    (reverse_disk (exchange U).b) (x := z) (z := t) (y := a) (u := b) hz ht ha hb
  exact h₂.trans h₁

/-- Forward estimate.
Apply the reversed estimate on the exchanged disk. -/
theorem forward_one_end (B : MeasuredBox μ (exchange U))
    (hl : LengthBounds B.σ (labels (exchange U))) (hk : 0 < k)
    (ht : ∀ a b z t : ℝ, a < b → z < t →
      Icc a b ⊆ ball (0:ℝ) (exchange U).r → Icc z t ⊆ ball (0:ℝ) (exchange U).r →
      |(A.backward.coefficients (exchange U).b).time a b z t| =
        k * B.m.real (Icc a b ×ˢ Icc z t))
    (hi : I ⊆ ball (0:ℝ) U.r) (hj : Icc c d ⊆ ball (0:ℝ) U.r)
    (hJ : Icc p q ⊆ Icc c d) (hpq : p < q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ Z : Set ℝ, OneEnd U I Z c d p q η := by
  obtain ⟨η,hη,hη',h⟩ := reversed_one_end B hl hk ht hi hj hJ hpq
  refine ⟨η,hη,hη',?_⟩
  intro Z
  obtain ⟨L,hL,C,hC,ε,hε,H⟩ := h Z
  refine ⟨L,hL,C,hC,ε,hε,?_⟩
  intro a b hab hQ hx hw
  have h₁ := (hQ.trans hi).trans (inner_labels U)
  have h₂ := hj.trans (inner_labels U)
  have HH {z t} (hz : z ∈ Icc c d) (ht : t ∈ Icc c d) :=
    twice_exchanged U (h₁ (left_mem_Icc.mpr hab.le)) (h₁ (right_mem_Icc.mpr hab.le))
      (h₂ hz) (h₂ ht)
  obtain ⟨⟨z,hz,t,ht',hh⟩,hu⟩ := H a b hab hQ hx hw
  refine ⟨⟨z,hz,t,ht',?_⟩,?_⟩
  · rwa [HH (hJ hz) (hJ ht')] at hh
  intro y hy v hv
  rw [← HH hy hv]
  exact hu y hy v hv

end Flows.Anosov.Scales
