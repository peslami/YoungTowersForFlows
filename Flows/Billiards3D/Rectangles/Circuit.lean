import Flows.Billiards3D.Rectangles.CircuitSides
import Flows.Billiards3D.Rectangles.Clauses

/-! # Proposition 18.1, Q7. The circuit estimate for the actual flight series -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section

variable {T : Table} {β b B lam R e κ : ℝ}

namespace Circuit
open Curvature

/-- Size error. -/
theorem size_error (hR : 1 ≤ R) (he : 0 < e) (he' : e ≤ 1) (hκ : κ ∈ Ioc (0:ℝ) 1) :
    4*R*(R*e)^3 + (2*(R*e)^3 + 4*(R*e^(1+κ))*(R*e)) ≤ 40*R^4 * e^(2+κ) := by
  have hp := zero_lt_one.trans_le hR
  have h₁ : e^3 ≤ e^(2+κ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge he he' (by push_cast; linarith [hκ.2])
  have h₂ : R^3 ≤ R^4 := pow_le_pow_right₀ hR (by norm_num)
  have h₃ : R^2 ≤ R^4 := pow_le_pow_right₀ hR (by norm_num)
  have h₄ : e^(1+κ) * e = e^(2+κ) := by
    rw [← Real.rpow_add_one he.ne',show 1+κ+1 = 2+κ by ring]
  calc
    _ = 4*R^4 * e^3 + 2*R^3 * e^3 + 4*R^2 * (e^(1+κ)*e) := by ring
    _ ≤ 4*R^4 * e^(2+κ) + 2*R^4 * e^(2+κ) + 4*R^4 * e^(2+κ) := by
      rw [h₄]
      gcongr
    _ ≤ _ := by linarith only [show 0 ≤ R^4*e^(2+κ) by positivity]

/-- Reverse chord. -/
theorem reverse_chord (w u : Orbit T) : ‖dq u w 0‖ = ‖dq w u 0‖ := norm_sub_rev _ _

end Circuit

namespace Block
open Curvature Circuit

variable {M : Type} [MetricSpace M] [MeasurableSpace M] {S : Projection T M} {A : Block S}
    {H : A.I × A.J → ℝ} {C : ℝ}

/-- Displacement around the circuit.
The vectors X and Y are the differences of the unstable and stable coordinates.
In Y the curvature difference has already been applied. -/
theorem circuit_bound (D : Control T) (h₁ : A.Q1 H C)
    (ha : Alignment T lam β b B) (hb : 0 < b) (hB : B ≤ R) (hR : 1 ≤ R)
    (he : 0 < e) (he' : e ≤ 1) (hκ : κ ∈ Ioc (0:ℝ) 1)
    (z : Orbit T) (X Y : E3) (x x' : A.I) (y v : A.J) (hY : ‖Y‖ ≤ R*e) :
    let P := A.orbitAt (x,y)
    let Q := A.orbitAt (x',y)
    let U := A.orbitAt (x',v)
    let V := A.orbitAt (x,v)
    (Slow P β b ∧ ‖dv z P 0‖ ≤ R*e) → (Slow Q β b ∧ ‖dv z Q 0‖ ≤ R*e) →
    (Slow U β b ∧ ‖dv z U 0‖ ≤ R*e) → (Slow V β b ∧ ‖dv z V 0‖ ≤ R*e) →
    UnstableSide z P Q X (R*e) (R*e^(1+κ)) → UnstableSide z V U X (R*e) (R*e^(1+κ)) →
    StableSide z P V Y (R*e) (R*e^(1+κ)) → StableSide z Q U Y (R*e) (R*e^(1+κ)) →
    |A.circuit x x' y v + ⟪X,Y⟫| ≤ 40*R^4 * e^(2+κ) := by
  intro P Q U V hp hq hu hv hPQ hVU hPV hQU
  have hr := zero_lt_one.trans_le hR
  have h (w u : Orbit T) (hz : ‖dq w u 0‖ ≤ R*e) :
      B*‖dq w u 0‖^3 ≤ R*(R*e)^3 := by gcongr
  have h₂ := abs_le.mp ((ha.past P Q (h₁.2.1 y x x') (hp.1.pair hb le_rfl Q _)).2.2.trans
    (h P Q hPQ.chord))
  have h₃ := abs_le.mp ((ha.future Q U (h₁.1 x' y v) (hq.1.pair hb le_rfl U _)).2.2.trans
    (h Q U hQU.chord))
  have h₄ := abs_le.mp ((ha.past U V (h₁.2.1 v x' x) (hu.1.pair hb le_rfl V _)).2.2.trans
    (h U V ((reverse_chord V U).trans_le hVU.chord)))
  have h₅ := abs_le.mp ((ha.future V P (h₁.1 x v y) (hv.1.pair hb le_rfl P _)).2.2.trans
    (h V P ((reverse_chord P V).trans_le hPV.chord)))
  have h₆ := abs_le.mp (area_error D hp.2 hq.2 hu.2 hv.2 hY hPQ hVU hPV hQU)
  change |backward P Q 0 + forward Q U 0 + backward U V 0 + forward V P 0 + ⟪X,Y⟫| ≤ _
  refine le_trans ?_ (size_error hR he he' hκ)
  rw [abs_le]
  constructor <;> linarith only [h₂,h₃,h₄,h₅,h₆]

end Block
end Flows.Billiards3D.Section
