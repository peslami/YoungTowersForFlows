module

public import Flows.Anosov.Scales.ScalesOneEndSRB
public import Flows.Anosov.RelativeMotion.ScalesExchange

/-! # Proportionality in the reversed coordinates -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {U : Passage.Box A} {I : Set ℝ}
    {c d p q k : ℝ}

/-- Exchange of the circuit identity.
Reverse both coordinates and transfer the rectangle measure. -/
theorem exchange_srb (B : MeasuredBox μ U)
    (ht : ∀ a b z t : ℝ, a < b → z < t →
      Icc a b ⊆ ball (0:ℝ) U.r → Icc z t ⊆ ball (0:ℝ) U.r →
      |(A.coefficients U.b).time a b z t| = k * B.m.real (Icc a b ×ˢ Icc z t)) :
    ∀ a b z t : ℝ, a < b → z < t →
      Icc a b ⊆ ball (0:ℝ) (exchange U).r → Icc z t ⊆ ball (0:ℝ) (exchange U).r →
      |(A.backward.coefficients (exchange U).b).time a b z t| =
        k * (exchange_measured B).m.real (Icc a b ×ˢ Icc z t) := by
  intro a b z t hab hzt hQ hE
  have hi := hQ.trans (inner_labels U)
  have hj := hE.trans (inner_labels U)
  have h := swapped_time (U := U) (c := (exchange U).b) (reverse_disk U.b)
    (hj (left_mem_Icc.mpr hzt.le)) (hj (right_mem_Icc.mpr hzt.le))
    (hi (left_mem_Icc.mpr hab.le)) (hi (right_mem_Icc.mpr hab.le))
  rw [h,ht z t a b hzt hab hE hQ]
  change _ = k * (B.m.map Prod.swap).real _
  have hr : Prod.swap ⁻¹' (Icc a b ×ˢ Icc z t) = Icc z t ×ˢ Icc a b := by
    ext x
    exact and_comm
  rw [Measure.real,Measure.real,Measure.map_apply measurable_swap
    (measurableSet_Icc.prod measurableSet_Icc),hr]

/-- Reversed estimate.
Use the length comparison in the exchanged horizontal direction. -/
theorem reversed_one_end (B : MeasuredBox μ U) (hl : LengthBounds B.σ (labels U))
    (hk : 0 < k)
    (ht : ∀ a b z t : ℝ, a < b → z < t →
      Icc a b ⊆ ball (0:ℝ) U.r → Icc z t ⊆ ball (0:ℝ) U.r →
      |(A.coefficients U.b).time a b z t| = k * B.m.real (Icc a b ×ˢ Icc z t))
    (hi : I ⊆ ball (0:ℝ) U.r) (hj : Icc c d ⊆ ball (0:ℝ) U.r)
    (hJ : Icc p q ⊆ Icc c d) (hpq : p < q) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ Z : Set ℝ, OneEnd (exchange U) I Z c d p q η :=
  one_end_of_srb (exchange_measured B) hl hk (exchange_srb B ht) hi hj hJ hpq

end Flows.Anosov.Scales
