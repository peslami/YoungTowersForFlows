import Flows.Billiards3D.Transport.TransportWeights

/-! # Variation bounds on the transported signed densities -/

open Billiard3D MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

namespace Transport
variable {U : Type} [MeasurableSpace U] {μ : Measure U}
  {r q θ A B C : ℝ} {χ : ℕ → U → ℝ} {d z : ℕ → U → ℝ → ℝ}


/-- Clock contribution against a bounded observation. -/
theorem size_test {f g : ℝ → ℝ} {c : ℝ} (hf : Integrable f)
    (hc : |c| ≤ 1) (hg : ∀ s, |g s| ≤ 1) :
    ‖∫ s, c * f s * g s‖ ≤ size f := by
  refine norm_integral_le_of_norm_le hf.abs (ae_of_all _ fun s => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) (hg s)).trans
    (mul_le_of_le_one_left (abs_nonneg _) hc)

variable [IsFiniteMeasure μ] (H : Evolution μ χ d z r q θ A B C)
include H

/-- For Lemma 22.11. Variation of the signed corrections.
Bounded tests may depend on both the label and the clock. -/
theorem Evolution.correction (k : ℕ) (g : U → ℝ → ℝ) (hg : ∀ u s, |g u s| ≤ 1) :
    |∫ u, ∫ s, z k u s * g u s ∂volume ∂μ| ≤ μ.real univ * (B*r*q^k) := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (B*r*q^k)) ?_).trans ?_
  · filter_upwards [H.int k,H.error k] with u hi he
    simpa only [one_mul] using (size_test hi.2 (le_of_eq abs_one) (hg u)).trans he
  · rw [integral_const,smul_eq_mul]

/-- Variation of the discarded weight.
Earlier signed corrections are estimated on the very same labels. -/
theorem Evolution.omission (k : ℕ) (g : U → ℝ → ℝ) (hg : ∀ u s, |g u s| ≤ 1) :
    |∫ u, ∫ s, (1-χ k u)*d k u s * g u s ∂volume ∂μ| ≤
      (A+B*r*(1-q)⁻¹)*(C*r*θ^k) := by
  let S := {u | χ k u ≠ 1}
  have hS : MeasurableSet S := H.small k
  have hz : 0 ≤ A+B*r*(1-q)⁻¹ := add_nonneg H.constants.1
    (mul_nonneg (mul_nonneg H.constants.2.1 H.scale) (inv_nonneg.mpr (sub_nonneg.mpr H.ratio.2.le)))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((integrable_const (A+B*r*(1-q)⁻¹)).indicator hS) ?_).trans ?_
  · filter_upwards [H.int k,H.range k,H.uniform k] with u hi hu he
    by_cases hx : u ∈ S
    · rw [indicator_of_mem hx]
      exact (size_test hi.1 (by rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
                                exact sub_le_self _ hu.1) (hg u)).trans he
    · have he : χ k u = 1 := not_not.mp hx
      rw [indicator_of_notMem hx]
      simp [he]
  · rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (H.discarded k) hz

end Transport
end Flows.Billiards3D.Front.Rotation
