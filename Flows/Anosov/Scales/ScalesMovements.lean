module

public import Flows.Anosov.Scales.ScalesStablePair
public import Flows.Anosov.Scales.VisitsDisplacement

/-! # Ordered movements when the first label is fixed -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A} {I Z : Set ℝ} {a b c d p q η C L r s K : ℝ}

/-- One-sided movements.
Estimate both movements and the circuit with multiplier one. -/
theorem movements (he : 0 < η) (he' : η ≤ 1) (hs : 0 < s) (hs' : s ≤ 1)
    (hb : b ∈ Icc (a+s) (a+2*s)) (hc : 0 ≤ C)
    (hk : 2 ≤ K) (hk' : 2*C ≤ K) (hk'' : 2*C*(q-p)^η ≤ K)
    (hj : Icc p q ⊆ Icc c d)
    (hu : ∀ z ∈ Icc c d, ∀ t ∈ Icc c d,
      |(A.coefficients U.b).time a b z t| ≤ C * (b-a) * |t-z|^η) :
    Movement (A.coefficients U.b).time (Icc c d) η K s a a 1 ∧
    Movement (A.coefficients U.b).time (Icc c d) η K s a b 1 ∧
    ∀ z ∈ Icc p q, ∀ t ∈ Icc p q, |(A.coefficients U.b).time a b z t| ≤ K*s := by
  have hk₀ : 0 ≤ K := by linarith
  have h₀ : s*1 ≤ K := by linarith
  have h₁ : s ≤ s^η := by simpa using rpow_le_rpow_of_exponent_ge hs hs' he'
  have h₂ : |a-b| ≤ K*(s*1)^η := by
    rw [mul_one]
    have h := mul_le_mul hk h₁ hs.le hk₀
    exact (show |a-b| ≤ 2*s from abs_le.mpr
      ⟨by linarith [hb.2],by linarith [hb.1]⟩).trans h
  have h₃ : C*(b-a) ≤ 2*C*s := by nlinarith [hb.2]
  refine ⟨⟨h₀,by rw [sub_self,abs_zero]; positivity,?_⟩,⟨h₀,h₂,?_⟩,?_⟩
  · intro y hy z hz
    simp only [Circulation.Form.time,intervalIntegral.integral_same,neg_zero,zero_sub,
      add_zero,neg_add_cancel,abs_zero]
    positivity
  · intro y hy z hz
    refine (hu _ hy _ hz).trans ?_
    rw [abs_sub_comm,mul_one]
    exact mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_right hk' hs.le))
      (by positivity)
  intro y hy z hz
  have hw : |z-y| ≤ q-p := abs_le.mpr ⟨by linarith [hy.2,hz.1],by linarith [hy.1,hz.2]⟩
  refine (hu _ (hj hy) _ (hj hz)).trans ?_
  calc
    _ ≤ 2*C*s*(q-p)^η := by gcongr
    _ = 2*C*(q-p)^η*s := by ring
    _ ≤ K*s := mul_le_mul_of_nonneg_right hk'' hs.le

end Flows.Anosov.Scales
