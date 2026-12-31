module

public import Flows.Framework.Recovery.WeightedIntegral
public import Flows.Framework.Profiles.HeightContinuity

/-! # Height norms in measurable families -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}

/-- Height norm of a representative.
Use the square root of the squared integral. Its interpretation
as a norm requires square integrability. -/
def heightSize (f : ℝ → ℝ) := Real.sqrt (∫ s, f s ^ 2)

/-- Agreement with the space norm.
The integral does not depend on the representative. -/
theorem heightSize_eq (h : MemLp f 2 volume) : heightSize f = ‖h.toLp f‖ := by
  unfold heightSize
  rw [integral_congr_ae (h.coeFn_toLp.symm.mono fun s he => congrArg (· ^ 2) he),
    height_norm_sq,Real.sqrt_sq (norm_nonneg _)]

/-- Norm comparison. Take square roots of
the height estimate with a nonnegative upper bound. -/
theorem HeightBound.size (h : HeightBound f K) : heightSize f ≤ K :=
  (Real.sqrt_le_iff.mpr ⟨h.1,h.2.2⟩)

/-- Measurability in the past.
Integrate the joint measurable square over the height variable. -/
theorem measurable_heightSize {Y : Type*} [MeasurableSpace Y] {F : Y → ℝ → ℝ}
    (h : Measurable (Function.uncurry F)) : Measurable fun y => heightSize (F y) :=
  Real.continuous_sqrt.measurable.comp
    (h.pow_const (2 : ℕ)).stronglyMeasurable.integral_prod_right'.measurable

/-- Height tail.
Keep both endpoints of the region outside the central interval. -/
def heightTail (b : ℝ) (f : ℝ → ℝ) := heightSize ({s : ℝ | b ≤ |s|}.indicator f)

/-- Measurability of the tail norm.
Restrict the height before integrating its square. -/
theorem measurable_heightTail {Y : Type*} [MeasurableSpace Y] {F : Y → ℝ → ℝ}
    (h : Measurable (Function.uncurry F)) (b : ℝ) :
    Measurable fun y => heightTail b (F y) := by
  apply measurable_heightSize (F := fun y => {s : ℝ | b ≤ |s|}.indicator (F y))
  have hs : MeasurableSet {s : ℝ | b ≤ |s|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  convert h.indicator (measurable_snd hs) using 1
  ext p
  simp [Function.uncurry,indicator]

end
end Flows.Framework
