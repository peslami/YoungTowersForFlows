module

public import Flows.Anosov.Geometry.Display
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # Changing slope coordinates on a cone -/

@[expose] public section
open Filter Set
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Normal

/-- Slope in the projected frame.
Divide the second component by the first. -/
def ratio (P Q : ℝ × ℝ) (r : ℝ) := (P.2 + r*Q.2) / (P.1 + r*Q.1)
/-- Derivative of the slope change.
Use the determinant of the two projected axes. -/
def jac (P Q : ℝ × ℝ) (r : ℝ) := (P.1*Q.2 - P.2*Q.1) / (P.1 + r*Q.1)^2

/-- Frame bounds.
Require the two projected axes to stay near the coordinate axes up to sign. -/
def Close (P Q : ℝ × ℝ) : Prop :=
  (3/4 < |P.1| ∧ |P.1| < 5/4 ∧ |P.2| < 1/4) ∧
    (3/4 < |Q.2| ∧ |Q.2| < 5/4 ∧ |Q.1| < 1/4)

variable {P Q P' Q' : ℝ × ℝ} {r s a : ℝ}

/-- Denominator bounds.
The first component stays away from zero throughout the unit cone. -/
theorem Close.den (h : Close P Q) (hr : |r| ≤ 1) :
    1/2 < |P.1 + r*Q.1| ∧ |P.1 + r*Q.1| < 3/2 := by
  have h₀ : |r*Q.1| ≤ |Q.1| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hr
  obtain ⟨⟨hp,hp',_⟩,_,_,hq⟩ := h
  have h₁ := abs_add_le P.1 (r*Q.1)
  have h₂ := abs_add_le (P.1 + r*Q.1) (-(r*Q.1))
  rw [add_neg_cancel_right,abs_neg] at h₂
  constructor <;> linarith

/-- Determinant bounds.
The product of the two large components dominates the other product. -/
theorem Close.det (h : Close P Q) :
    1/2 < |P.1*Q.2 - P.2*Q.1| ∧ |P.1*Q.2 - P.2*Q.1| < 2 := by
  obtain ⟨⟨hp,hp',hp''⟩,hq,hq',hq''⟩ := h
  have h₀ : 3/4 * (3/4) < |P.1*Q.2| := by
    rw [abs_mul]
    exact mul_lt_mul_of_pos_of_nonneg hp.le hq (by norm_num) (abs_nonneg _)
  have h₁ : |P.1*Q.2| < 5/4 * (5/4) := by
    rw [abs_mul]
    exact mul_lt_mul_of_nonneg_of_pos hp' hq'.le (abs_nonneg _) (by norm_num)
  have h₂ : |P.2*Q.1| < 1/4 * (1/4) := by
    rw [abs_mul]
    exact mul_lt_mul_of_nonneg_of_pos hp'' hq''.le (abs_nonneg _) (by norm_num)
  have h₃ := abs_add_le (P.1*Q.2-P.2*Q.1) (P.2*Q.1)
  rw [sub_add_cancel] at h₃
  have h₄ := abs_sub_le (P.1*Q.2) 0 (P.2*Q.1)
  rw [sub_zero,zero_sub,abs_neg] at h₄
  constructor <;> linarith

/-- Slope derivative formula.
Apply the quotient rule on the cone. -/
theorem Close.deriv (h : Close P Q) (hr : |r| ≤ 1) :
    HasDerivAt (ratio P Q) (jac P Q r) r := by
  have hn : P.1 + r*Q.1 ≠ 0 := abs_pos.mp (lt_trans (by norm_num) (h.den hr).1)
  have ht := ((hasDerivAt_id' r).mul_const Q.2).const_add P.2
  have hb := ((hasDerivAt_id' r).mul_const Q.1).const_add P.1
  convert ht.div hb hn using 1
  · rfl
  unfold jac
  ring

/-- Uniform distortion.
Bound the absolute derivative above and away from zero. -/
theorem Close.distortion (h : Close P Q) (hr : |r| ≤ 1) :
    1/5 ≤ |jac P Q r| ∧ |jac P Q r| ≤ 8 := by
  obtain ⟨h₁,h₂⟩ := h.den hr
  obtain ⟨h₃,h₄⟩ := h.det
  rw [jac,abs_div,abs_pow]
  have hp : 0 < |P.1 + r*Q.1|^2 := pow_pos (lt_trans (by norm_num) h₁) _
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> nlinarith

/-- Transfer of a derivative bound.
Differentiate the conjugacy of the two slope actions at the chosen line. -/
theorem Close.transfer (h : Close P Q) (h' : Close P' Q')
    (hr : |r| ≤ 1) (hs : |a*r| ≤ 1) {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d (ratio P Q r))
    (he : ∀ᶠ z in 𝓝 r, f (ratio P Q z) = ratio P' Q' (a*z)) :
    |d| ≤ 40 * |a| := by
  have h₀ := hd.comp r (h.deriv hr)
  have h₁ := (h'.deriv hs).comp r ((hasDerivAt_id' r).const_mul a)
  have e : d * jac P Q r = jac P' Q' (a*r) * (a*1) :=
    h₀.unique (h₁.congr_of_eventuallyEq he)
  have e' := congrArg abs e
  rw [abs_mul,abs_mul,mul_one] at e'
  have hl := mul_le_mul_of_nonneg_left (h.distortion hr).1 (abs_nonneg d)
  have hu := mul_le_mul_of_nonneg_right (h'.distortion hs).2 (abs_nonneg a)
  linarith

end Flows.Anosov.Flow.Normal
