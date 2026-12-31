module

public import Flows.Anosov.RelativeMotion.RelativeIncrement
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Continuity at finite depth -/

@[expose] public section
open Set Real Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Passage
variable {g : ℕ → ℝ → ℝ} {J : Set ℝ} {i n : ℕ} {y z m H η ν R : ℝ}

/-- Continuity of a single derivative.
Use Hölder variation along the stable coordinate. -/
theorem continuous_step (h : Regular g J n m H η) (hi : i < n) :
    ContinuousOn (fun z => deriv (g i) (coord g i z)) J := by
  intro z hz
  have hc := (h.derivative hi.le hz).1.continuousAt
  have hd : Tendsto (fun x => H * dist (coord g i x) (coord g i z) ^ η)
      (𝓝[J] z) (𝓝 0) := by
    have ht := tendsto_const_nhds (x := H) |>.mul
      ((Real.continuous_rpow_const h.exponent.le).continuousAt.tendsto.comp
        (hc.tendsto.dist (tendsto_const_nhds (x := coord g i z))))
    simpa [Real.zero_rpow h.exponent.ne',Function.comp_def] using ht.mono_left
      (nhdsWithin_le_nhds (s := J))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hd
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.dist_eq]
  exact h.variation i hi x hx z hz

/-- Continuity of the composite derivative.
Apply the product rule for successive coordinate changes. -/
theorem continuous_derivative (h : Regular g J n m H η) (hi : i ≤ n) :
    ContinuousOn (deriv (coord g i)) J := by
  induction i with
  | zero => simpa [coord] using (continuousOn_const (s := J) (c := (1:ℝ)))
  | succ i ih =>
    apply ((continuous_step h hi).mul (ih (Nat.le_of_succ_le hi))).congr
    intro z hz
    rw [coord,deriv_comp z (h.diff i hi z hz) (h.derivative (Nat.le_of_succ_le hi) hz).1]
    rfl

/-- Continuity of the normalized derivative.
Keep the denominator fixed. -/
theorem continuous_ratio (h : Regular g J n m H η) (hi : i ≤ n) (y : ℝ) :
    ContinuousOn (rho g i y) J :=
  (continuous_derivative h hi).div_const _

end Flows.Anosov.Relative
