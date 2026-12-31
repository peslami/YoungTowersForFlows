module

public import Flows.Framework.InvariantDensity.HolderSubsequence

/-! # Cesàro means of the transfer iterates

The mean with index zero contains the initial function alone.
All the means retain the same bounds as the individual iterates.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}

/-- Transfer mean. Average the first
`n+1` iterates, including the zeroth iterate. -/
noncomputable def transferMean (B : BranchData X Y ι) (q : ι → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  ((n+1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), (transfer B q)^[j] (fun _ => 1) x

namespace ReferenceLaw
variable [Countable ι]
variable (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C)
include g d

/-- Regularity of the means. The common ratio
estimate passes to positive finite averages and their mass is one. -/
theorem means (n : ℕ) :
    RegularDensity μ (transferMean B q n) ζ (distortionBound lam ζ C) := by
  let u := fun j => (transfer B q)^[j] (fun _ => 1)
  let s := Finset.range (n+1)
  have hn : (0 : ℝ) < ↑(n+1 : ℕ) := by positivity
  have hp (j : ℕ) (x : X) : 0 < u j x := (g.iterates d j).pos x
  have hm (j : ℕ) : Measurable (u j) := (g.iterates d j).measurable
  refine ⟨LogRegular.of_compare ?_ ?_,?_,?_⟩
  · intro x
    exact mul_pos (inv_pos.mpr hn) (Finset.sum_pos (fun j _ => hp j x)
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)))
  · intro x y
    unfold transferMean
    rw [mul_left_comm (Real.exp _),Finset.mul_sum _ _ (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      (g.iterates d j).compare x y) (inv_pos.mpr hn).le
  · exact measurable_const.mul (Finset.measurable_fun_sum s (fun i _ => hm i))
  · have he (x : X) : ENNReal.ofReal (transferMean B q n x) =
        ENNReal.ofReal ((↑(n+1 : ℕ) : ℝ)⁻¹) * ∑ j ∈ s, ENNReal.ofReal (u j x) := by
      rw [transferMean,ENNReal.ofReal_mul (inv_pos.mpr hn).le,
        ENNReal.ofReal_sum_of_nonneg (fun j _ => (hp j x).le)]
    have hi (j : ℕ) : (∫⁻ x, ENNReal.ofReal (u j x) ∂μ) = 1 := (g.iterates d j).mass
    simp_rw [he]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum s (f := fun j x => ENNReal.ofReal (u j x))
        (fun j _ => (hm j).ennreal_ofReal),ENNReal.ofReal_inv_of_pos hn,
      ENNReal.ofReal_natCast]
    simp_rw [hi]
    rw [Finset.sum_const,nsmul_eq_mul,mul_one,show s.card = n+1 from Finset.card_range _]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)

/-- Uniform bounds on means. The same lower and
upper bounds apply at every future. -/
theorem mean_bounds (n : ℕ) (x : X) :
    Real.exp (-distortionBound lam ζ C) ≤ transferMean B q n x ∧
    transferMean B q n x ≤ Real.exp (distortionBound lam ζ C) :=
  (g.means d n).bounds d.diameter d.exponent d.geometric.1 g.mass (g.means d n).mass x

end ReferenceLaw
end Flows.Framework
