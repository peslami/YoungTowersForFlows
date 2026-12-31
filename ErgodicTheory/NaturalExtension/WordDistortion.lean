module

public import ErgodicTheory.NaturalExtension.RelativeScale
public import ErgodicTheory.NaturalExtension.Words
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Uniform distortion on finite prefixes

The geometric series of variations of the logarithms controls every
finite prefix. Its sum also gives a pointwise limit of the logarithmic
weight ratios on the entire sequence space.
-/

@[expose] public section
open Filter Topology

namespace Flows.Framework.Past

variable {ι X Y : Type*} [MetricSpace X]

/-- Distortion hypotheses. The branch and logarithmic
bounds are those of (F3) and (F4) with the same exponent and factor. -/
structure Distortion (B : BranchData X Y ι) (q : ι → X → ℝ) (lam ζ C : ℝ) : Prop where
  diameter : ∀ x y : X, dist x y ≤ 1
  positive : ∀ i x, 0 < q i x
  factor : 0 < lam
  strict : lam < 1
  exponent : 0 < ζ
  constant : 0 ≤ C
  contracts : ∀ i x y, dist (B.inverse i x) (B.inverse i y) ≤ lam * dist x y
  logs : ∀ i x y, |Real.log (q i x) - Real.log (q i y)| ≤ C * dist x y ^ ζ

/-- Distortion constant. Its denominator is positive
by contraction of the inverse branches. -/
noncomputable def distortionBound (lam ζ C : ℝ) := C / (1 - lam ^ ζ)

variable {B : BranchData X Y ι} {q : ι → X → ℝ} {lam ζ C : ℝ}

/-- Geometric sum. This identity absorbs the first
symbol's contribution at each induction step. -/
theorem Distortion.geometric (h : Distortion B q lam ζ C) :
    0 ≤ distortionBound lam ζ C ∧
    C + distortionBound lam ζ C * lam ^ ζ = distortionBound lam ζ C := by
  have ht := sub_pos.mpr (Real.rpow_lt_one h.factor.le h.strict h.exponent)
  unfold distortionBound
  exact ⟨div_nonneg h.constant ht.le,by field_simp; ring⟩

/-- Finite distortion. Constants are independent of
the length and the symbols in the prescribed word. -/
theorem Distortion.finite (h : Distortion B q lam ζ C) (w : List ι) (x y : X) :
    |Real.log (weight B q w x) - Real.log (weight B q w y)| ≤
      distortionBound lam ζ C * dist x y ^ ζ := by
  induction w generalizing x y with
  | nil =>
    simp only [weight,sub_self,abs_zero]
    exact mul_nonneg h.geometric.1 (Real.rpow_nonneg dist_nonneg _)
  | cons i w ih =>
    rw [weight,weight,Real.log_mul (h.positive i _).ne' (weight_pos B q h.positive _ _).ne',
      Real.log_mul (h.positive i _).ne' (weight_pos B q h.positive _ _).ne',add_sub_add_comm]
    have hb := (ih (B.inverse i x) (B.inverse i y)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (h.contracts i x y) h.exponent.le) h.geometric.1)
    rw [Real.mul_rpow h.factor.le dist_nonneg] at hb
    refine (abs_add_le _ _).trans ((add_le_add (h.logs i x y) hb).trans_eq ?_)
    rw [← mul_assoc,← add_mul,h.geometric.2]

/-- One-symbol variation. Both initial futures
are pulled back along exactly the same prefix. -/
noncomputable def variation (B : BranchData X Y ι) (q : ι → X → ℝ)
    (x y : X) (u : ℕ → ι) (n : ℕ) :=
  Real.log (q (u n) (B.back (pastWord u n) x)) -
    Real.log (q (u n) (B.back (pastWord u n) y))

/-- Logarithmic ratio. This series is defined on
all pasts, without a choice of a negligible set. -/
noncomputable def logRatio (B : BranchData X Y ι) (q : ι → X → ℝ)
    (x y : X) (u : ℕ → ι) := ∑' n, variation B q x y u n

/-- Summable distortion. The nth summand is bounded
by the geometric majorant from the diameter of the nth inverse image. -/
theorem Distortion.summable (h : Distortion B q lam ζ C) (x y : X) (u : ℕ → ι) :
    Summable (variation B q x y u) := by
  apply Summable.of_norm_bounded ((summable_geometric_of_lt_one
    (Real.rpow_pos_of_pos h.factor ζ).le
    (Real.rpow_lt_one h.factor.le h.strict h.exponent)).mul_left C)
  intro n
  rw [Real.norm_eq_abs]
  have hd := BranchData.back_dist h.factor.le h.diameter h.contracts (pastWord u n) x y
  rw [show (pastWord u n).length = n by simp [pastWord]] at hd
  unfold variation
  refine (h.logs _ _ _).trans (mul_le_mul_of_nonneg_left ?_ h.constant)
  rw [← pow_rpow_swap h.factor.le]
  exact Real.rpow_le_rpow dist_nonneg hd h.exponent.le

/-- Telescoping. On each cylinder the partial sum is
the logarithmic ratio of its two masses. -/
theorem Distortion.partial_sum (h : Distortion B q lam ζ C) (x y : X) (u : ℕ → ι) (n : ℕ) :
    ∑ j ∈ Finset.range n, variation B q x y u j =
    Real.log (weight B q (pastWord u n) x) - Real.log (weight B q (pastWord u n) y) := by
  induction n with
  | zero => simp [pastWord,weight]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,weight_succ,weight_succ,
      Real.log_mul (weight_pos B q h.positive _ _).ne' (h.positive _ _).ne',
      Real.log_mul (weight_pos B q h.positive _ _).ne' (h.positive _ _).ne']
    unfold variation
    ring

/-- Limit of logarithmic ratios. Convergence holds for
every sequence in the full shift. -/
theorem Distortion.limit (h : Distortion B q lam ζ C) (x y : X) (u : ℕ → ι) :
    Tendsto (fun n => Real.log (weight B q (pastWord u n) x) -
      Real.log (weight B q (pastWord u n) y)) atTop (𝓝 (logRatio B q x y u)) := by
  simp_rw [← h.partial_sum]
  exact (h.summable x y u).hasSum.tendsto_sum_nat

/-- Limit distortion. The finite-word bound passes to
the limit without changing its constant. -/
theorem Distortion.bound (h : Distortion B q lam ζ C) (x y : X) (u : ℕ → ι) :
    |logRatio B q x y u| ≤ distortionBound lam ζ C * dist x y ^ ζ :=
  le_of_tendsto (h.limit x y u).abs (Eventually.of_forall fun _ => h.finite _ _ _)

/-- Difference of log ratios. The reference future
cancels before the limit is taken. -/
theorem Distortion.difference (h : Distortion B q lam ζ C) (x y z : X) (u : ℕ → ι) :
    logRatio B q x z u - logRatio B q y z u = logRatio B q x y u := by
  have hh := (h.limit x z u).sub (h.limit y z u)
  simp only [sub_sub_sub_cancel_right] at hh
  exact tendsto_nhds_unique hh (h.limit x y u)

end Flows.Framework.Past
