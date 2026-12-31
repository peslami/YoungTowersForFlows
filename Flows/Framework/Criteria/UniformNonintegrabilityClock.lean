module

public import Flows.Framework.Criteria.UniformNonintegrabilitySeries
public import Flows.Framework.Criteria.RecodedMeasure

/-! # The centered roof series and the difference of origins -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework.IntervalBranches
noncomputable section
open Past
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {D : IntervalBranches ι} {u : X → ℝ}

/-- Interval coordinate. Only the future
variable is put in the interval coordinate u. -/
structure Presents (D : IntervalBranches ι) (T : YoungStructure ψ X Y ι) (u : X → ℝ) : Prop where
  inside : ∀ x, u x ∈ D.I
  injective : Injective u
  inverse : ∀ i x, D.h i (u x) = u (T.B.inverse i x)
  roof : ∀ i x, D.R i (u x) = T.B.timeS (T.B.inverse i x)

namespace Presents
variable (h : D.Presents T u)
include h

/-- Inverse compositions in the interval. -/
theorem point_eq (a : ℕ → ι) (n : ℕ) (x : X) :
    D.point a n (u x) = u (T.B.back (pastWord a n) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [point,comp_apply,ih,h.inverse,word_succ,BranchData.back_append]

/-- Telescoping the clocks. Along a common past,
the unstable time is identical for the two futures. -/
theorem partial_clock (a : ℕ → ι) (y : ℕ → Y)
    (hy : ∀ j, y j = T.B.stable (a j) (y (j+1))) (x z : X) (n : ℕ) :
    (∑ j ∈ Finset.range n, D.term a (u z) j (u x)) =
      T.B.shift x (y 0) - T.B.shift z (y 0) -
      (T.B.shift (T.B.back (pastWord a n) x) (y n) -
       T.B.shift (T.B.back (pastWord a n) z) (y n)) := by
  induction n with
  | zero => simp [pastWord,BranchData.back]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,term,h.point_eq,h.point_eq,h.roof,h.roof,
      word_succ,BranchData.back_append,BranchData.back_append,
      T.strip_estimates.time (a n) _ (y (n+1)),T.strip_estimates.time (a n) _ (y (n+1)),
      ← hy n]
    ring

/-- Infinite clock identity. The final shift
difference tends to zero in the original future metric. -/
theorem shift_eq (a : ℕ → ι) (y : ℕ → Y)
    (hy : ∀ j, y j = T.B.stable (a j) (y (j+1))) (x z : X) :
    T.B.shift x (y 0) - T.B.shift z (y 0) = D.potential a (u z) (u x) := by
  have he : Tendsto (fun n => T.B.shift (T.B.back (pastWord a n) x) (y n) -
      T.B.shift (T.B.back (pastWord a n) z) (y n)) atTop (𝓝 0) := by
    have hd := T.distortion
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hd.factor.le hd.strict
    have ht' : Tendsto (fun n : ℕ => T.C * (T.lam^n) ^ T.ζ) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hd.exponent.ne'] using
        (ht.rpow_const (Or.inr hd.exponent.le)).const_mul T.C
    apply squeeze_zero_norm _ ht'
    intro n
    rw [Real.norm_eq_abs]
    refine (T.regular _ _ _).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg ?_ hd.exponent.le) hd.constant)
    simpa only [pastWord,List.length_ofFn] using
      BranchData.back_dist hd.factor.le hd.diameter hd.contracts (pastWord a n) x z
  have hl := (D.uniform a (h.inside z)).1.tendsto_at (h.inside x)
  simp_rw [h.partial_clock a y hy x z] at hl
  exact (sub_zero _).symm.trans (tendsto_nhds_unique (tendsto_const_nhds.sub he) hl)

variable (V : T.Realization)
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

/-- Identity on the retained pasts.
Every retained past admits the full sequence of earlier tails. -/
theorem symbolic_shift (a : V.retained) (x z : X) :
    V.recode.B.shift x a - V.recode.B.shift z a = D.potential a.val (u z) (u x) := by
  apply h.shift_eq a.val (fun n => V.project (V.drop^[n] a)) _ x z
  intro j
  have he (n k : ℕ) : (V.drop^[n] a).val k = a.val (k+n) := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact (ih (k+1)).trans (by rw [show k+1+n=k+(n+1) by omega])
  rw [iterate_succ_apply']
  have hh := congrArg V.project (V.head_drop (V.drop^[j] a))
  rw [V.project_push,he,zero_add] at hh
  exact hh

/-- Displacement integral. For the present order
of the four terms the second past enters with positive sign. -/
theorem displacement_integral (a b : V.retained) (x z : X) :
    displacement V.recode.B.shift x z a b =
      ∫ t in u x..u z, D.gradient b.val t - D.gradient a.val t := by
  have hi (v : V.retained) : IntervalIntegrable (D.gradient v.val) volume (u x) (u z) := by
    apply ContinuousOn.intervalIntegrable
    exact (D.continuous_series v.val (h.inside x)).2.mono
      (D.convex.ordConnected.uIcc_subset (h.inside x) (h.inside z))
  rw [intervalIntegral.integral_sub (hi b) (hi a),
    D.integral _ (h.inside x) (h.inside x) (h.inside z),
    D.integral _ (h.inside x) (h.inside x) (h.inside z)]
  simp only [← h.symbolic_shift V,displacement]
  ring

end Presents
end
end Flows.Framework.IntervalBranches
