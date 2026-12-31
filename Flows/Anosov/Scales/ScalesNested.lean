module

public import Flows.Anosov.Scales.ScalesCommon
public import Flows.Anosov.Scales.ScalesSubrectangle

/-! # Comparison of nested scales -/

@[expose] public section
open Real
noncomputable section
namespace Flows.Anosov.Scales

/-- Scale.
Add the two short sides and the absolute circuit. -/
def scale (w s T : ℝ) := w + s + |T|

/-- Lower estimate.
Retain exponential control of the loss at the smaller scale. -/
theorem lower {u v r m M T D : ℝ} (hu : 0 ≤ u)
    (hm : 0 ≤ m) (h₁ : m ≤ 1) (hM : 0 ≤ M)
    (hw : m*u ≤ v) (hr : m ≤ r) (h : r*|T| ≤ M*(|D|+u)) :
    m^2 * (u + |T|) ≤ (1+M) * (v + |D|) := by
  have hs : m*|T| ≤ M*(|D|+u) :=
    (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans h
  have ha : m^2*u ≤ v := by
    rw [sq,mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hm hu) h₁).trans hw
  have hb : m^2*|T| ≤ M*(|D|+v) := by
    calc
      _ = m*(m*|T|) := by ring
      _ ≤ m*(M*(|D|+u)) := mul_le_mul_of_nonneg_left hs hm
      _ = M*(m*|D|+m*u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_of_le_one_left (abs_nonneg _) h₁) hw) hM
  linarith [abs_nonneg D]

/-- Upper estimate.
Use the common Hölder exponent. -/
theorem upper {u v r M η T D : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r)
    (hM : 0 ≤ M) (hη : 0 < η) (he : η ≤ 1) {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hw : v ≤ M*exp (-(b*t))*u) (hr' : r ≤ M*exp (-(b*t)))
    (h : |D| ≤ M*(u+|T|)*r^η) :
    v + |D| ≤ (M + M*M^η) * exp (-(b*η*t)) * (u + |T|) := by
  have hx : exp (-(b*t)) ≤ exp (-(b*η*t)) :=
    exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right he (mul_nonneg hb ht)])
  have hy : r^η ≤ M^η * exp (-(b*η*t)) := by
    refine (rpow_le_rpow hr hr' hη.le).trans_eq ?_
    rw [mul_rpow hM (exp_pos _).le,← exp_mul,show -(b*t)*η = -(b*η*t) by ring]
  have ha : v ≤ M * exp (-(b*η*t)) * (u + |T|) := by
    refine hw.trans ?_
    gcongr
    exact le_add_of_nonneg_right (abs_nonneg T)
  refine (add_le_add ha (h.trans (mul_le_mul_of_nonneg_left hy (by positivity)))).trans_eq ?_
  ring

/-- Nested scales.
Combine the estimates for both short sides and the circuit. -/
theorem nested_scales {l B M b η : ℝ} (hl : 0 < l) (hB : 0 < B)
    (hM : 0 < M) (hb : 0 < b) (hη : 0 < η) (he : η ≤ 1) :
    ∃ L C A c : ℝ, 0 < L ∧ 0 < C ∧ 0 < A ∧ 0 < c ∧
    ∀ tQ tD : ℕ, tQ ≤ tD → ∀ w s T w' s' D r : ℝ, 0 ≤ w+s →
      let k := ((tD-tQ:ℕ) : ℝ)
      l*exp (-(B*k)) ≤ r → r ≤ M*exp (-(b*k)) →
      l*exp (-(B*k))*(w+s) ≤ w'+s' → w'+s' ≤ M*exp (-(b*k))*(w+s) →
      r*|T| ≤ M*(|D|+(w+s)) → |D| ≤ M*scale w s T*r^η →
      L*exp (-(C*k))*scale w s T ≤ scale w' s' D ∧
      scale w' s' D ≤ A*exp (-(c*k))*scale w s T := by
  let a := min l 1
  have ha : 0 < a := lt_min hl one_pos
  refine ⟨a^2/(1+M),2*B,M+M*M^η,b*η,by positivity,by positivity,by positivity,
    by positivity,?_⟩
  intro tQ tD _ w s T w' s' D r hw k hr hr' hs hs' h h'
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hd : a*exp (-(B*k)) ≤ l*exp (-(B*k)) :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (exp_pos _).le
  have hm : a*exp (-(B*k)) ≤ 1 :=
    (mul_le_of_le_one_right ha.le (exp_le_one_iff.mpr (by nlinarith))).trans (min_le_right _ _)
  have hpos := (mul_pos hl (exp_pos (-(B*k)))).le.trans hr
  refine ⟨?_,upper hw hpos hM.le hη he hb.le hk hs' hr' h'⟩
  have hlow := lower hw (by positivity) hm hM.le
    ((mul_le_mul_of_nonneg_right hd hw).trans hs) (hd.trans hr) h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 1+M)]
  rw [mul_pow,sq (exp _),← exp_add,show -(B*k) + -(B*k) = -(2*B*k) by ring] at hlow
  exact hlow.trans_eq (mul_comm _ _)

end Flows.Anosov.Scales
