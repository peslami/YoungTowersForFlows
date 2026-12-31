module

public import Flows.Anosov.RelativeMotion.RelativeWidthTransfer

/-! # Stable derivative at the terminal step -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y c d z G l : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Stable derivative constant.
Combine the distortion losses with the terminal width threshold. -/
def Parameters.stableBound (P : Parameters A) (G l : ℝ) :=
  exp P.D * (exp P.osc / l * G)

/-- Reference estimate.
Divide the product estimate by the unstable expansion. -/
theorem AtReference.stable_center (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) :
    |deriv (coord S.g n) y| ≤ exp P.osc / l * G * (d-c) * j n := by
  have hp := h.product n le_rfl
  rw [abs_mul] at hp
  exact (transfer hw.positive (sub_pos.mpr hw.order).le (abs_nonneg _)
    (h.growth hw) hp).trans_eq (by ring)

/-- Uniform stable estimate.
Change the stable label using the ratio bound. -/
theorem AtReference.stable_derivative (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (hz : z ∈ J) :
    |deriv (coord S.g n) z| ≤ P.stableBound G l * (d-c) * j n := by
  have hh := (h.ratios n le_rfl z hz).1
  have hr := (abs_of_pos ((exp_pos _).trans_le hh.1)).trans_le hh.2
  have hn := ((P.regular h.tracked).2.derivative le_rfl (h.inside h.stable)).2.1
  have ht := mul_le_mul hr (h.stable_center hw) (abs_nonneg _) (exp_pos _).le
  rw [← abs_mul,rho,div_mul_cancel₀ _ hn] at ht
  exact ht.trans_eq (by unfold Parameters.stableBound; ring)

/-- Nonnegative constant.
Record the sign needed for multiplication of bounds. -/
theorem Parameters.stable_nonneg (P : Parameters A) (hG : 0 < G) (hl : 0 < l) :
    0 ≤ P.stableBound G l := by
  unfold stableBound
  positivity

end Flows.Anosov.Relative
