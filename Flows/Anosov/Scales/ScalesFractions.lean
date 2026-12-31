module

public import Flows.Anosov.RelativeMotion.RelativeFiniteBounds

/-! # Relative fractions in a transported interval -/

@[expose] public section
open Real Set
noncomputable section
namespace Flows.Anosov.Scales
open Relative Passage
variable {g : ℕ → ℝ → ℝ} {a b c D m H η : ℝ} {n : ℕ}

/-- Displacement of endpoints.
Multiply the relative length by the signed normalizing derivative. -/
theorem displacement (h : Passage.Regular g (Icc a b) n m H η) (hc : c ∈ Icc a b)
    (hw : Weight (Icc a b) D (rho g n c)) {x z : ℝ} (hx : x ∈ Icc a b)
    (hz : z ∈ Icc a b) :
    coord g n z - coord g n x = deriv (coord g n) c * ell (rho g n c) x z := by
  rw [ell_finite h hw.interval le_rfl hx hz, mul_div_cancel₀ _
    (h.derivative le_rfl hc).2.1]

/-- Fraction of a transported interval.
Cancel the common normalization in the signed quotient. -/
theorem normalized_fraction (h : Passage.Regular g (Icc a b) n m H η) (hc : c ∈ Icc a b)
    (hw : Weight (Icc a b) D (rho g n c)) (hab : a < b)
    {x z : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) :
    ell (rho g n c) x z / ell (rho g n c) a b =
      ∫ u in x..z, |deriv (coord g n) u| / |coord g n b - coord g n a| := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  rw [displacement h hc hw ha hb,abs_mul,abs_of_pos (hw.positive ha hb hab),
    ell,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro u hu
  have hp := Relative.positive h hw.interval le_rfl hc (hw.interval.uIcc_subset hx hz hu)
  dsimp only
  rw [← abs_of_pos hp,rho,abs_div,div_div]

/-- Fraction of the width.
Use absolute values to allow orientation reversal. -/
theorem width_fraction (h : Passage.Regular g (Icc a b) n m H η) (hc : c ∈ Icc a b)
    (hw : Weight (Icc a b) D (rho g n c)) (hab : a < b)
    {x z : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) :
    |ell (rho g n c) x z / ell (rho g n c) a b| =
      |coord g n z - coord g n x| / |coord g n b - coord g n a| := by
  have hn := abs_pos.mpr (h.derivative le_rfl hc).2.1
  rw [displacement h hc hw hx hz, displacement h hc hw
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le), abs_mul, abs_mul, abs_div,
    mul_div_mul_left _ _ hn.ne']

/-- Lower bound for the relative fraction.
Use both distortion inequalities. -/
theorem fraction_lower {p : ℝ → ℝ} (hp : Weight (Icc a b) D p) (hab : a < b)
    {x z : ℝ} (hx : x ∈ Icc a b) (hz : z ∈ Icc a b) :
    exp (-D) / exp D * (|z-x| / (b-a)) ≤ |ell p x z / ell p a b| := by
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hu := (hp.increasing ha hb hab.le).2
  have hl := (hp.absolute hx hz).1
  rw [abs_div,abs_of_pos (hp.positive ha hb hab),div_mul_div_comm,
    mul_comm (exp D),mul_comm (exp (-D))]
  exact div_le_div₀ (abs_nonneg _) hl (hp.positive ha hb hab) hu

end Flows.Anosov.Scales
