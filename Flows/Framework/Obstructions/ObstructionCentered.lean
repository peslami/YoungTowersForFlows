module

public import Flows.Framework.Obstructions.ObstructionTransfer
public import Flows.Framework.Criteria.WordComparison

/-! # Contraction after subtracting the value at a fixed future -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
namespace Flows.Framework.YoungStructure.Obstruction
noncomputable section
open Past Tower
variable {M X Y ι : Type*} [MetricSpace M] [MeasurableSpace M]
    [MetricSpace X] [MetricSpace Y] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] {ψ : BorelFlow M} (T : YoungStructure ψ X Y ι)
    {f : X → ℂ} {D L H : ℝ}

/-- Scale of a corrected function.
Fix the ratio of the Hölder and oscillation bounds
before choosing the length of the block. -/
structure Control (f : X → ℂ) (D : ℝ) : Prop where
  positive : 0 ≤ D
  bound : ∀ x, ‖f x‖ ≤ D
  osc : ∀ x z, ‖f x - f z‖ ≤ D
  holder : ∀ x z, ‖f x - f z‖ ≤ 8*T.C*D * dist x z ^ T.ζ

/-- Contraction factor.
Reserve half the oscillation gain for the perturbation. -/
def factor := 1 - Real.exp (-T.C)/4

/-- Admissible block.
Only the uniform distortion constant determines the required contraction. -/
def Long := 8*T.C*T.lam^T.ζ ≤ 1/2

/-- Small perturbation.
Measure the change from unit coefficients in the weighted sum. -/
def Close (u : ι → ℂ) := Size T (fun i => u i - 1) (Real.exp (-T.C)/8)

/-- Transfer modulo constants.
Each application returns a function vanishing at the reference point. -/
def centered (x₀ : X) (u : ι → ℂ) (f : X → ℂ) (x : X) :=
  transfer T u f x - transfer T u f x₀

/-- Strict contraction factor. -/
theorem factor_range : 3/4 ≤ factor T ∧ factor T < 1 := by
  have he := Real.exp_le_one_iff.mpr (show -T.C ≤ 0 by linarith [T.constant])
  unfold factor
  constructor <;> linarith [Real.exp_pos (-T.C)]

variable {T} {u : ι → ℂ}

/-- Perturbed oscillation.
The common fraction pays for the matched terms and
the perturbation at both endpoints. -/
theorem Control.oscillation (h : Control T f D) (ht : Long T) (hu : Close T u) (x z : X) :
    ‖transfer T u f x - transfer T u f z‖ ≤ factor T*D := by
  have hp := h.positive
  have hc := T.constant
  have he := Real.exp_pos (-T.C)
  rw [Size.split hu h.bound x,Size.split hu h.bound z,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    (Obstruction.oscillation T h.bound h.osc h.holder (by positivity) x z)
    ((norm_sub_le _ _).trans (add_le_add (Size.bound hu h.bound x).2
      (Size.bound hu h.bound z).2))).trans ?_)
  unfold factor
  unfold Long at ht
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hp) he.le]

/-- Perturbed variation.
The centering constant cancels from the difference. -/
theorem Control.variation (h : Control T f D) (ht : Long T) (hu : Close T u) (x z : X) :
    ‖transfer T u f x - transfer T u f z‖ ≤ 8*T.C*(factor T*D) * dist x z ^ T.ζ := by
  have hp := h.positive
  have hc := T.constant
  have hH : 0 ≤ 8*T.C*D := by positivity
  have he := Real.exp_le_one_iff.mpr (show -T.C ≤ 0 by linarith)
  rw [Size.split hu h.bound x,Size.split hu h.bound z,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    (Obstruction.variation T h.bound h.holder hH x z)
    (Size.variation hu h.bound h.holder hH x z)).trans ?_)
  rw [← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hl := T.distortion.factor.le
  unfold Long at ht
  calc
    _ ≤ 3 * (T.C*D + 8*T.C*D*T.lam^T.ζ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ ≤ _ := by
      linarith only [hp,mul_le_mul_of_nonneg_right ht hp,
        mul_le_mul_of_nonneg_right hc hp,
        mul_le_mul_of_nonneg_right (factor_range T).1 (show 0 ≤ T.C*D by positivity)]

/-- Uniform contraction of the centered transfer.
The same factor applies to every admissible multiplier. -/
theorem Control.step (h : Control T f D) (ht : Long T) (hu : Close T u) (x₀ : X) :
    Control T (centered T x₀ u f) (factor T*D) := by
  refine ⟨mul_nonneg (by linarith [(factor_range T).1]) h.positive,
    fun x => h.oscillation ht hu x x₀,?_,?_⟩
  · intro x z
    rw [centered,centered,sub_sub_sub_cancel_right]
    exact h.oscillation ht hu x z
  intro x z
  rw [centered,centered,sub_sub_sub_cancel_right]
  exact h.variation ht hu x z

end
end Flows.Framework.YoungStructure.Obstruction
