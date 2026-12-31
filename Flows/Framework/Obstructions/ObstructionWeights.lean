module

public import Flows.Framework.Obstructions.ObstructionAverages
public import Flows.Framework.Criteria.WordComparison

/-! # Estimates for the untwisted transfer -/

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

/-- Pointwise weight series.
Use full support to obtain normalization at every future. -/
theorem weights (x : X) : HasSum (fun i => T.q i x) 1 := by
  let _ := T.countable
  let _ := T.support
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  have ht := T.strips.total T.distortion.exponent T.distortion.logs x
  have hh := ENNReal.hasSum_toReal (ht.trans_ne ENNReal.one_ne_top)
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),ht,ENNReal.toReal_one] at hh
  exact hh.congr_fun fun i => (ENNReal.toReal_ofReal (T.strips.positive i x).le).symm

/-- Overlap from distortion.
The fraction retained is uniform over all pairs of futures. -/
theorem fraction (i : ι) (x z : X) :
    Real.exp (-T.C)*T.q i z ≤ T.q i x := by
  have hl : LogRegular (T.q i) T.ζ T.C := ⟨T.strips.positive i,T.distortion.logs i⟩
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact hl.global T.distortion.diameter T.distortion.exponent
    (zero_le_one.trans T.constant) z x

omit [MeasurableSpace X] in
/-- Difference of positive weights.
Use the tangent inequality at zero on the log ratio. -/
theorem relative {p q t : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ht : |Real.log p - Real.log q| ≤ t) : |p-q| ≤ (p+q)*t := by
  have h0 := (abs_nonneg _).trans ht
  have hu {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : Real.log a - Real.log b ≤ t) :
      a-b ≤ a*t := by
    have he := Real.add_one_le_exp (Real.log b - Real.log a)
    rw [Real.exp_sub,Real.exp_log hb,Real.exp_log ha,le_div_iff₀ ha] at he
    nlinarith [mul_le_mul_of_nonneg_right hs ha.le]
  exact abs_sub_le_iff.mpr ⟨(hu hp hq (abs_le.mp ht).2).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hq.le) h0),
    (hu hq hp (by linarith [(abs_le.mp ht).1])).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp.le) h0)⟩

/-- Untwisted transfer on complex functions.
This formula also applies to any grouped tower. -/
def applyZero (f : X → ℂ) (x : X) := ∑' i, (T.q i x : ℂ)*f (T.B.inverse i x)

/-- Oscillation after one transfer.
The coefficient of the Hölder seminorm decreases with
the contraction rate of the inverse branches. -/
theorem oscillation (hf : ∀ x, ‖f x‖ ≤ L) (hd : ∀ x z, ‖f x - f z‖ ≤ D)
    (hh : ∀ x z, ‖f x - f z‖ ≤ H * dist x z ^ T.ζ) (hH : 0 ≤ H) (x z : X) :
    ‖applyZero T f x - applyZero T f z‖ ≤
      (1-Real.exp (-T.C))*D + Real.exp (-T.C)*(H*T.lam^T.ζ) := by
  refine overlap (fun i => (T.strips.positive i x).le) (weights T x)
    (fun i => (T.strips.positive i z).le) (weights T z) (Real.exp_pos _).le
    (fun i => fraction T i x z) (fun i => hf _) (fun i => hf _) (fun i j => hd _ _) ?_
  intro i
  exact (hh _ _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
    ((T.distortion.contracts i x z).trans (mul_le_of_le_one_right T.distortion.factor.le
      (T.distortion.diameter _ _))) T.distortion.exponent.le) hH)

end
end Flows.Framework.YoungStructure.Obstruction
