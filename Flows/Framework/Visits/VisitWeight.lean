module

public import Flows.Framework.Visits.VisitEnvelope

/-! # An integrable weight for frequent visits

The envelope is finite almost everywhere. On its exceptional set use
one as the weight. This modification does not increase the integral.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework.Visits
variable {X : Type*} {F : X → X} {Z : Set X} {w : X → ℝ} {C c ε : ℝ}
variable {a A : ℝ}

/-- One-step shift of the envelope. Each term at
the image comes from a term one index longer at the original point. -/
theorem envelope_step (F : X → X) (Z : Set X) (A ε : ℝ) (x : X) :
    envelope F Z A ε (F x) ≤
    ENNReal.ofReal (Real.exp (ε * (A * Z.indicator (fun _ => 1) x - 1))) *
      envelope F Z A ε x := by
  unfold envelope
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro n
  apply le_iSup_of_le (n+1)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, count_head]
  apply le_of_eq
  congr 2
  push_cast
  ring

/-- Real weight. At an infinite supremum the
real conversion gives zero and the maximum restores the lower bound. -/
noncomputable def weight (F : X → X) (Z : Set X) (A ε : ℝ) (x : X) : ℝ :=
  max 1 (envelope F Z A ε x).toReal

/-- Finite values. At every finite envelope value
the conversion preserves the value exactly. -/
theorem weight_eq {x : X} (h : envelope F Z A ε x ≠ ⊤) :
    weight F Z A ε x = (envelope F Z A ε x).toReal := by
  apply max_eq_right
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono h (one_le_envelope F Z A ε x)

variable [MeasurableSpace X] {ν : Measure X}

/-- Integral bound. The ratio of the geometric
series is independent of the small weight parameter. -/
noncomputable def cost (C c : ℝ) : ℝ≥0∞ :=
  1 + ENNReal.ofReal C * (1 - ENNReal.ofReal (Real.exp (-c/2)))⁻¹

/-- Finite cost. The exponential ratio is strictly
less than one. -/
theorem cost_finite (C : ℝ) (hc : 0 < c) : cost C c ≠ ⊤ := by
  have h : ENNReal.ofReal (Real.exp (-c/2)) < 1 :=
    ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt h).ne')⟩

/-- Integral of the envelope. Integrate the
exceptional contributions term by term. -/
theorem envelope_integral (hf : Measurable F) (hz : MeasurableSet Z) (hν : ν univ = 1)
    (ha : 0 < a) (hC : 0 < C) (he : 0 < ε) (he' : ε ≤ c/2)
    (h : ∀ n : ℕ, 1 ≤ n → ν {x | count F Z n x < a*n} ≤ ENNReal.ofReal (C*Real.exp (-c*n))) :
    (∫⁻ x, envelope F Z a⁻¹ ε x ∂ν) ≤ cost C c := by
  have hm (n : ℕ) : Measurable (excess F Z a ε n) :=
    measurable_const.indicator (measurableSet_lt (measurable_count hf hz n) measurable_const)
  refine (lintegral_mono (envelope_le F Z ha he)).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const,hν,one_mul,
    lintegral_tsum (fun n => (hm n).aemeasurable)]
  have heach := tsum_le_tsum (fun n => excess_integral hf hz hC he' n (h n))
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric] at heach
  exact add_le_add_right heach _

/-- One-step real inequality. Invariance allows use
of the finite envelope at the point and its image simultaneously. -/
theorem weight_step (hf : MeasurePreserving F ν ν) (hz : MeasurableSet Z)
    (hi : (∫⁻ x, envelope F Z A ε x ∂ν) ≠ ⊤) :
    ∀ᵐ x ∂ν, weight F Z A ε (F x) ≤
      Real.exp (ε * (A * Z.indicator (fun _ => 1) x - 1)) * weight F Z A ε x := by
  have hn := ae_lt_top (measurable_envelope hf.measurable hz A ε) hi
  filter_upwards [hn,hf.quasiMeasurePreserving.ae hn] with x hx hy
  rw [weight_eq hy.ne,weight_eq hx.ne]
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx.ne)
    (envelope_step F Z A ε x)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at he

end Flows.Framework.Visits
