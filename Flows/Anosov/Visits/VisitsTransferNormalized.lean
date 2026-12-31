module

public import Flows.Anosov.Visits.VisitsMarginalBounds

/-! # Comparison on restricted intervals -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse

/-- Normalized integral comparison.
Use the lower bound on the assigned mass in the denominator. -/
theorem transfer_normalized {ν ξ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ξ]
    {I Q : Set ℝ} {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hu : ξ ≤ ENNReal.ofReal B • ν.restrict I)
    (hl : ν.real Q ≤ C * ξ.real Q) (hq : Q ⊆ I) (hp : 0 < ν.real Q)
    (f : ℝ → ℝ≥0∞) :
    (∫⁻ u, f u ∂((ξ Q)⁻¹ • ξ.restrict Q)) ≤
      ENNReal.ofReal (B*C) * (∫⁻ u, f u ∂((ν Q)⁻¹ • ν.restrict Q)) := by
  have hm : ξ.restrict Q ≤ ENNReal.ofReal B • ν.restrict Q := by
    have h := Measure.restrict_mono Subset.rfl hu (s := Q)
    rwa [Measure.restrict_smul,Measure.restrict_restrict_of_subset hq] at h
  have hv := pos_of_mul_pos_right (hp.trans_le hl) hC.le
  have h₁ : (ξ Q)⁻¹ * ENNReal.ofReal B ≤ ENNReal.ofReal (B*C) * (ν Q)⁻¹ := by
    have he : (ξ.real Q)⁻¹ * B ≤ B*C * (ν.real Q)⁻¹ := by
      rw [inv_mul_eq_div,← div_eq_mul_inv]
      exact (div_le_div_iff₀ hv hp).mpr ((mul_le_mul_of_nonneg_left hl hB.le).trans_eq
        (mul_assoc _ _ _).symm)
    have h' := ENNReal.ofReal_le_ofReal he
    rwa [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_inv_of_pos hp,ofReal_measureReal,
      ofReal_measureReal] at h'
  have hi := lintegral_mono' hm (le_refl f)
  rw [lintegral_smul_measure,smul_eq_mul] at hi
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_smul_measure,smul_eq_mul]
  exact (mul_le_mul_right hi _).trans (by rw [← mul_assoc,← mul_assoc]; exact mul_le_mul_left h₁ _)

end Flows.Anosov.Visits
