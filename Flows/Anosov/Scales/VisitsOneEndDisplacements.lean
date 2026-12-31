module

public import Flows.Anosov.Scales.VisitsShiftDisplacements
public import Flows.Anosov.Scales.ScalesOneEndCrossing

/-! # Combining the crossing and image estimates -/

@[expose] public section
open Set MeasureTheory Real Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flows.Anosov.Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {I Z : Set ℝ} {c d p q η ε₀ C : ℝ}
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] {w : ℝ → ℝ → ℝ}

/-- Fixed first point.
Combine the triple measure with the geometric estimates. -/
theorem fixed_one_end_displacements (h : OneEnd U I Z c d p q η)
    (he : 0 < η) (he' : η ≤ 1) (hi : I ⊆ ball (0:ℝ) U.r)
    (hI : OrdConnected I) (hz : IsCompact Z) (hZ : Z ⊆ interior I)
    (hj : Icc c d ⊆ ball (0:ℝ) U.r)
    (hJ : Icc p q ⊆ Icc c d) (hpq : p < q) (hν : IntervalBounds ν I)
    (hσ : σ univ = 1) (hn : σ (Icc p q) = 1) (hb : IntervalBounds σ (Icc p q))
    (hε : 0 < ε₀) (hC : 0 ≤ C)
    (hw : ∀ ε ∈ Ioc 0 ε₀,
      Integrable (w ε) ν ∧ Integrable (fun x => w ε x ^ 2) ν ∧
      (∀ᵐ x ∂ν, 0 < w ε x) ∧
      ∀ᵐ v ∂ν, ∀ a b : ℝ, a < b → Icc a b ⊆ I → v ∈ Icc a b →
        (∫ x in Icc a b, w ε x ^ 2 ∂ν) ≤ C * w ε v ^ 2 * ν.real (Icc a b)) :
    Shift.FixedFirst (A.coefficients U.b).time I (Icc c d) Z ν σ w :=
  Shift.fixed_displacements hν hI.measurableSet hz hZ he hε hC hw
    (one_end_crossing h he he' hi hI (hZ.trans interior_subset) hj hJ hpq hσ hn hb)

/-- Dyadic scales.
Keep the same family of measures at every admissible weight. -/
theorem one_end_displacements (h : OneEnd U I Z c d p q η)
    (he : 0 < η) (he' : η ≤ 1) (hi : I ⊆ ball (0:ℝ) U.r)
    (hI : OrdConnected I) (hz : IsCompact Z) (hZ : Z ⊆ interior I)
    (hj : Icc c d ⊆ ball (0:ℝ) U.r)
    (hJ : Icc p q ⊆ Icc c d) (hpq : p < q) (hν : IntervalBounds ν I)
    (hσ : σ univ = 1) (hn : σ (Icc p q) = 1) (hb : IntervalBounds σ (Icc p q))
    (hε : 0 < ε₀) (hC : 0 ≤ C)
    (hw : ∀ ε ∈ Ioc 0 ε₀,
      Integrable (w ε) ν ∧ Integrable (fun x => w ε x ^ 2) ν ∧
      (∀ᵐ x ∂ν, 0 < w ε x) ∧
      ∀ᵐ v ∂ν, ∀ a b : ℝ, a < b → Icc a b ⊆ I → v ∈ Icc a b →
        (∫ x in Icc a b, w ε x ^ 2 ∂ν) ≤ C * w ε v ^ 2 * ν.real (Icc a b)) :
    Displacements (A.coefficients U.b).time I (Icc c d) Z ν σ w :=
  (fixed_one_end_displacements h he he' hi hI hz hZ hj hJ hpq hν hσ hn hb hε hC hw).displacements

end Flows.Anosov.Visits
