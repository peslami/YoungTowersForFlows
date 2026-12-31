module

public import Flows.Framework.Obstructions.ObstructionForward
public import Flows.Framework.Obstructions.ObstructionIntegral

/-! # Endpoint corrections in the renewal identity -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    (x₀ : X) (y₀ : Y)


variable {b : Option ℕ → ℝ} {z : ℂ} {n : Option ℕ} {f g : X → ℂ} {D G : ℝ}

/-- Initial endpoint correction.
After cancellation the exponent contains only the
displacement from the return frequency. -/
def initial (z : ℂ) (x : X) := Complex.exp (z*correction T y₀ x)

/-- Measurability of the initial correction. -/
theorem initial_measurable (z : ℂ) : Measurable (initial T y₀ z) := by
  have hm : Measurable (correction T y₀) := T.shift.comp (measurable_id.prodMk measurable_const)
  exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm)).cexp

/-- Uniform control of the initial correction.
Use the local exponential estimate for nearby values
and the supremum bound for the rest. -/
theorem initial_control :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → Control T (initial T y₀ z) D := by
  obtain ⟨K,hK⟩ := T.bounded
  have hp := Real.exp_pos K
  refine ⟨2*Real.exp K,by positivity,fun z hz => ?_⟩
  have hb (x : X) : ‖initial T y₀ z x‖ ≤ Real.exp K := by
    refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (hK x y₀)
  have ho (x v : X) : ‖initial T y₀ z x - initial T y₀ z v‖ ≤ 2*Real.exp K := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hb _) (hb _))
  refine ⟨by positivity,fun x => (hb x).trans (by linarith),ho,fun x v => ?_⟩
  let u : ℂ := z * ↑(correction T y₀ x - correction T y₀ v)
  have hu : ‖u‖ ≤ T.C * dist x v ^ T.ζ := by
    unfold u
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hz).trans (T.regular x v y₀)
  have he : initial T y₀ z x = Complex.exp u * initial T y₀ z v := by
    unfold initial u
    rw [← Complex.exp_add,Complex.ofReal_sub]
    ring_nf
  have ha : ‖initial T y₀ z x - initial T y₀ z v‖ ≤ 2*‖u‖*Real.exp K := by
    rcases le_total ‖u‖ 1 with h|h
    · rw [he,← sub_one_mul,norm_mul]
      exact mul_le_mul (Complex.norm_exp_sub_one_le h) (hb v) (norm_nonneg _) (by positivity)
    exact (ho _ _).trans (mul_le_mul_of_nonneg_right (by linarith) hp.le)
  exact ha.trans (by
    linarith only [mul_le_mul_of_nonneg_right hu hp.le,mul_nonneg (norm_nonneg u) hp.le])

/-- Terminal test after a residual word.
Take the remaining returns after all complete blocks. -/
def terminal (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (j : ℕ) (x : X) :=
  elapsedPhase T y₀ (parameter b n z) j x * initial T y₀ (-z) (T.F^[j] x)

/-- Exact phase cancellation.
The positive exponent occurs at the initial future. -/
theorem cancel (b : Option ℕ → ℝ) (n : Option ℕ) (z : ℂ) (j : ℕ) (x : X) :
    initial T y₀ z x * terminal T y₀ b n z j x =
      phaseTest T y₀ (b n) x * Complex.exp (-parameter b n z * elapsed T.F T.B.timeS j x) *
        phaseTest T y₀ (-(b n)) (T.F^[j] x) := by
  unfold initial terminal elapsedPhase phaseTest cost parameter
  simp only [initial,← Complex.exp_add]
  push_cast
  congr 1
  ring

end
end Flows.Framework.YoungStructure.Obstruction
