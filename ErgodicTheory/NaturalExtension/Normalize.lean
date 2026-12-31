module

public import ErgodicTheory.NaturalExtension.Gibbs
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Pointwise normalization of the branch weights

The integrated identity gives normalization on a dense set. Comparing
all weights to those at the same nearby future controls their entire
sum, including the case of a countably infinite alphabet.
-/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Flows.Framework
variable {ι X Y : Type*}

/-- Sum comparison. A common bound on the logarithms
passes to both sides of the countable sum. -/
theorem total_sandwich {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {d : ℝ} (hd : ∀ i, |Real.log (a i) - Real.log (b i)| ≤ d)
    (hn : ∑' i, ENNReal.ofReal (b i) = 1) :
    ENNReal.ofReal (Real.exp (-d)) ≤ ∑' i, ENNReal.ofReal (a i) ∧
    (∑' i, ENNReal.ofReal (a i)) ≤ ENNReal.ofReal (Real.exp d) := by
  have he (t : ℝ) : (∑' i, ENNReal.ofReal (Real.exp (t + Real.log (b i)))) =
      ENNReal.ofReal (Real.exp t) := by
    simp_rw [Real.exp_add, Real.exp_log (hb _), ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [ENNReal.tsum_mul_left, hn, mul_one]
  constructor
  · rw [← he (-d)]
    apply tsum_le_tsum
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact (Real.exp_le_exp.mpr (le_sub_iff_add_le.mp (abs_le.mp (hd i)).1)).trans_eq
      (Real.exp_log (ha i))
  · rw [← he d]
    apply tsum_le_tsum
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact (Real.exp_log (ha i)).symm.le.trans
      (Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (abs_le.mp (hd i)).2))

variable [MetricSpace X] [MeasurableSpace X] [Countable ι]
  {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X}
  {A : ι → Set X} {ν : Measure X}

/-- Pointwise normalization. This justifies the cylinder
construction even at a specified future in an exceptional set. -/
theorem StripLaw.total [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] (h : StripLaw B q F A ν)
    {ζ C : ℝ} (hζ : 0 < ζ)
    (hd : ∀ i x y, |Real.log (q i x) - Real.log (q i y)| ≤ C * dist x y ^ ζ) (x : X) :
    ∑' i, ENNReal.ofReal (q i x) = 1 := by
  let d (y : X) := C * dist x y ^ ζ
  have hc : Continuous d := continuous_const.mul
    ((continuous_const.dist continuous_id).rpow_const fun _ => .inr hζ.le)
  let S := ∑' i, ENNReal.ofReal (q i x)
  let E : Set X := {y | ENNReal.ofReal (Real.exp (-(d y))) ≤ S ∧
    S ≤ ENNReal.ofReal (Real.exp (d y))}
  have hclosed : IsClosed E :=
    (isClosed_le (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hc.neg))
      continuous_const).inter
      (isClosed_le continuous_const (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hc)))
  have hsub : {y | ∑' i, ENNReal.ofReal (q i y) = 1} ⊆ E := by
    intro y hy
    exact total_sandwich (fun i => h.positive i x) (fun i => h.positive i y)
      (fun i => hd i x y) hy
  have hx := closure_minimal hsub hclosed ((Measure.dense_of_ae h.total_ae) x)
  have hv : 1 ≤ S ∧ S ≤ 1 := by
    simpa [E,d,Real.zero_rpow hζ.ne'] using hx
  exact le_antisymm hv.2 hv.1

end Flows.Framework
