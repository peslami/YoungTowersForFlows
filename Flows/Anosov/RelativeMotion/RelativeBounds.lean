module

public import Flows.Anosov.Passages.PassageWidth
public import Mathlib.Analysis.Calculus.Darboux

/-! # Relative derivatives in the stable coordinate -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Relative
open Passage

/-- Relative derivative.
Divide the signed derivative of the coordinate change by its value at the reference label. -/
def rho (g : ℕ → ℝ → ℝ) (i : ℕ) (y z : ℝ) :=
  deriv (coord g i) z / deriv (coord g i) y

variable {g : ℕ → ℝ → ℝ} {J : Set ℝ} {i n : ℕ} {y z m H η ν R : ℝ}

/-- Positivity.
Use the intermediate value property of the derivative on the entire interval. -/
theorem positive (h : Regular g J n m H η) (ho : OrdConnected J)
    (hi : i ≤ n) (hy : y ∈ J) (hz : z ∈ J) : 0 < rho g i y z := by
  have hd (x) (hx : x ∈ J) := h.derivative hi hx
  have hc := ho.image_deriv (fun x hx => (hd x hx).1)
  have hn : (0 : ℝ) ∉ deriv (coord g i) '' J := by
    rintro ⟨x,hx,he⟩
    exact (hd x hx).2.1 he
  have ha := mem_image_of_mem (deriv (coord g i)) hy
  have hb := mem_image_of_mem (deriv (coord g i)) hz
  rcases (hd y hy).2.1.lt_or_gt with h₁ | h₁ <;>
    rcases (hd z hz).2.1.lt_or_gt with h₂ | h₂
  · exact div_pos_of_neg_of_neg h₂ h₁
  · exact (hn (hc.out ha hb ⟨h₁.le,h₂.le⟩)).elim
  · exact (hn (hc.out hb ha ⟨h₂.le,h₁.le⟩)).elim
  exact div_pos h₂ h₁

/-- Uniform distortion bound.
Apply the two logarithmic distortion inequalities to the positive ratio. -/
theorem bounds (h : Regular g J n m H η) (ho : OrdConnected J)
    (hν : 0 < ν) (hR : 0 ≤ R)
    (hi : i ≤ n) (hy : y ∈ J) (hz : z ∈ J)
    (hlen : ∀ j < n, dist (coord g j z) (coord g j y) ≤ R * exp (-ν*j)) :
    let D := distortionBound m H η ν R
    rho g i y z ∈ Icc (exp (-D)) (exp D) := by
  have he := h.oscillation hν hR hi hz hy (k := id) (Or.inl rfl) hlen
  have hp := positive h ho hi hy hz
  have hs : log (rho g i y z) =
      log |deriv (coord g i) z| - log |deriv (coord g i) y| := by
    rw [← abs_of_pos hp,rho,abs_div,log_div (abs_pos.mpr (h.derivative hi hz).2.1).ne'
      (abs_pos.mpr (h.derivative hi hy).2.1).ne']
  rw [← hs,abs_le] at he
  exact ⟨(exp_le_exp.mpr he.1).trans_eq (exp_log hp),
    (exp_log hp).symm.trans_le (exp_le_exp.mpr he.2)⟩

end Flows.Anosov.Relative
