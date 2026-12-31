module

public import Flows.Anosov.RelativeMotion.PassageBoundedShift
public import Flows.Anosov.RelativeMotion.RelativeFull

/-! # Pullback of the mixed time derivative -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {n i : ℕ} {S : Itinerary A n} {x y z : ℝ}

/-- Mixed derivative.
Read the mixed derivative on the current disk. -/
def mixed (S : Itinerary A n) (i : ℕ) (x z : ℝ) :=
  rate (S.a i) (coord S.f i x,coord S.g i z)

/-- Pullback term.
Include the two signed coordinate derivatives. -/
def term (S : Itinerary A n) (i : ℕ) (x z : ℝ) :=
  deriv (coord S.f i) x * deriv (coord S.g i) z * mixed S i x z

/-- Normalization of the stable factor.
Extract the stable derivative at the reference label. -/
theorem term_eq (hy : deriv (coord S.g i) y ≠ 0) (x z : ℝ) :
    term S i x z = deriv (coord S.f i) x * deriv (coord S.g i) y *
      rho S.g i y z * mixed S i x z := by
  rw [term,rho,mul_assoc _ (deriv _ y),mul_div_cancel₀ _ hy]

/-- Product constant.
Control the unprojected and projected bounds simultaneously. -/
def productBound (D H B L K : ℝ) := L * max (exp D*H) (exp D*K + 2*B*H)

/-- Product estimate.
Separate the two errors in the normalized product. -/
theorem product_bound {u v a b c D H B L K J q : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hJ : 0 ≤ J) (hq : 0 ≤ q) (hc : |c| ≤ L*J) (ha : |a| ≤ exp D)
    (hb : |a-b| ≤ 2*B*q) (hu : |u| ≤ H) (hv : |v| ≤ H) (hk : |u-v| ≤ K*q) :
    |c*a*u| ≤ productBound D H B L K * J ∧
      |c*a*u - b*(c*v)| ≤ productBound D H B L K * q * J := by
  constructor
  · rw [abs_mul,abs_mul,mul_assoc]
    exact (mul_le_mul hc ((mul_le_mul ha hu (abs_nonneg _) (exp_pos D).le).trans
      (le_max_left _ (exp D*K+2*B*H))) (by positivity) (by positivity)).trans_eq (by
        unfold productBound; ring)
  rw [show c*a*u - b*(c*v) = c*(a*(u-v)+(a-b)*v) by ring,abs_mul]
  have h := (abs_add_le _ _).trans (add_le_add
    ((abs_mul _ _).trans_le (mul_le_mul ha hk (abs_nonneg _) (exp_pos D).le))
    ((abs_mul _ _).trans_le (mul_le_mul hb hv (abs_nonneg _) (by positivity))))
  have h' := h.trans_eq (show exp D*(K*q)+(2*B*q)*H = (exp D*K+2*B*H)*q by ring)
  exact (mul_le_mul hc (h'.trans (mul_le_mul_of_nonneg_right (le_max_right (exp D*H) _) hq))
    (abs_nonneg _) (by positivity)).trans_eq (by unfold productBound; ring)

end Flows.Anosov.Relative
