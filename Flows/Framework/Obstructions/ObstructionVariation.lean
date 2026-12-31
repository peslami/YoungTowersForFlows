module

public import Flows.Framework.Obstructions.ObstructionWeights
public import Flows.Framework.Criteria.WordComparison

/-! # Hölder variation under transfer -/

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

/-- Common upper bound.
Evaluate all the branch weights at one fixed point. -/
theorem upper (i : ι) (x z : X) : T.q i x ≤ Real.exp T.C * T.q i z := by
  have he := fraction T i z x
  rwa [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at he

/-- Weighted branch difference.
Keep the reference weight at the same point for every
pair of arguments and every complex multiplier. -/
theorem branch (hf : ∀ x, ‖f x‖ ≤ L)
    (hh : ∀ x z, ‖f x - f z‖ ≤ H * dist x z ^ T.ζ)
    (hH : 0 ≤ H) (i : ι) (x z : X) :
    ‖(T.q i x : ℂ)*f (T.B.inverse i x) - T.q i z*f (T.B.inverse i z)‖ ≤
      (T.q i x + T.q i z) * ((T.C*L + H*T.lam^T.ζ) * dist x z ^ T.ζ) := by
  have hp := (T.strips.positive i x).le
  have hq := (T.strips.positive i z).le
  have ht := T.distortion.factor.le
  have hc := T.distortion.contracts i x z
  have h₁ := relative (T.strips.positive i x) (T.strips.positive i z) (T.distortion.logs i x z)
  have h₂ := (hh _ _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hc T.distortion.exponent.le) hH)
  rw [Real.mul_rpow ht dist_nonneg] at h₂
  rw [show (T.q i x : ℂ)*f (T.B.inverse i x) - T.q i z*f (T.B.inverse i z) =
    ↑(T.q i x - T.q i z)*f (T.B.inverse i x) +
    T.q i z*(f (T.B.inverse i x) - f (T.B.inverse i z)) by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hq]
  have hC := T.constant
  exact (add_le_add (mul_le_mul h₁ (hf _) (norm_nonneg _) (by positivity))
    (mul_le_mul (le_add_of_nonneg_left hp) h₂ (norm_nonneg _) (add_nonneg hp hq))).trans_eq
      (by ring)

/-- Hölder estimate.
The contribution from the original seminorm decreases
with the contraction of the branches. -/
theorem variation (hf : ∀ x, ‖f x‖ ≤ L)
    (hh : ∀ x z, ‖f x - f z‖ ≤ H * dist x z ^ T.ζ)
    (hH : 0 ≤ H) (x z : X) :
    ‖applyZero T f x - applyZero T f z‖ ≤
      2 * (T.C*L + H*T.lam^T.ζ) * dist x z ^ T.ζ := by
  have hs (x : X) := (average (fun i => (T.strips.positive i x).le)
    (weights T x) (f := fun i => f (T.B.inverse i x)) (fun _ => hf _)).1
  have hm := ((weights T x).add (weights T z)).mul_right
    ((T.C*L + H*T.lam^T.ζ) * dist x z ^ T.ζ)
  unfold applyZero
  rw [← (hs x).tsum_sub (hs z)]
  have ha := ((hs x).sub (hs z)).norm
  exact (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum (fun i => branch T hf hh hH i x z) hm.summable).trans_eq
      (hm.tsum_eq.trans (by ring)))

end
end Flows.Framework.YoungStructure.Obstruction
