module

public import Flows.Anosov.RelativeMotion.RelativeStableTransfer

/-! # The terminal term in the coefficient difference -/

@[expose] public section
open Set Real Metric
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Box A} {n : ℕ} {P : Parameters A} {R : Slice U n P.r}
    {S : Itinerary A n} {x y a b c d z G l : ℝ} {J : Set ℝ} {w : ℝ → ℝ} {j : ℕ → ℝ}

/-- Terminal remainder.
Multiply the terminal coefficient difference by the accumulated stable derivative. -/
def remainder (S : Itinerary A n) (a b z : ℝ) :=
  deriv (coord S.g n) z * difference S n a b z

/-- Direct constant.
Collect the constants for the unprojected remainder. -/
def Parameters.direct (P : Parameters A) (G l : ℝ) := P.stableBound G l * P.C
/-- Discounted constant.
Include the error from changing the normalizing ratio. -/
def Parameters.discount (P : Parameters A) (G l : ℝ) :=
  P.stableBound G l * (2*P.C*P.L^P.α) + P.B*P.direct G l

/-- Direct terminal bound.
Retain the power of the final separation. -/
theorem AtReference.direct (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ J) :
    |remainder S a b z| ≤ P.direct G l * (d-c) *
      dist (coord S.f n b) (coord S.f n a)^P.α * j n := by
  have hn := P.stable_nonneg h.bound hw.positive
  have hd := sub_pos.mpr hw.order
  have hj := h.positive n
  rw [remainder,abs_mul]
  exact (mul_le_mul (h.stable_derivative hw hz)
    (terminal_direct P.signed h.tracked ha hb (h.inside hz)) (abs_nonneg _)
    (by positivity)).trans_eq (by unfold Parameters.direct; ring)

/-- Geometric terminal bound.
Control the remainder after either subtraction. -/
theorem AtReference.discount (h : AtReference P R S x y J w j G)
    (hw : Reached (P := P) R S c d l) (ha : a ∈ R.I) (hb : b ∈ R.I) (hz : z ∈ J)
    {t : ℝ} (ht : dist (rho S.g n y z) t ≤ P.B*P.q^n) :
    |remainder S a b z - t * remainder S a b y| ≤ P.discount G l * (d-c) *
      dist (coord S.f n b) (coord S.f n a)^P.α * (P.q^n*j n) := by
  have hn := P.stable_nonneg h.bound hw.positive
  have hd := sub_pos.mpr hw.order
  have hj := h.positive n
  have hq := P.positive
  have hB := P.error
  have hu := ((P.regular h.tracked).2.derivative le_rfl (h.inside h.stable)).2.1
  have hr := terminal_discount P.double P.constant.le h.tracked ha hb (h.inside hz)
    (h.inside h.stable) P.length P.interval P.second
    ((P.widths U n R S h.tracked n le_rfl).2 _ (h.inside hz) _ (h.inside h.stable))
  have he : remainder S a b z - t * remainder S a b y =
      deriv (coord S.g n) z * (difference S n a b z - difference S n a b y) +
      (rho S.g n y z - t) * remainder S a b y := by
    rw [sub_mul,mul_sub,remainder,remainder,← mul_assoc (rho _ _ _ _),rho,
      div_mul_cancel₀ _ hu]
    ring
  rw [he]
  rw [Real.dist_eq] at ht
  have h₁ := mul_le_mul (h.stable_derivative hw hz) hr (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul ht (h.direct hw ha hb h.stable) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold Parameters.discount
  ring

end Flows.Anosov.Relative
