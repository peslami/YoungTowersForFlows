module

public import Flows.Framework.Criteria.UniformNonintegrabilityLower

/-! # The upper displacement estimate in the symbolic metric -/

@[expose] public section
open MeasureTheory Set Filter Function Topology
namespace Flows.Framework.IntervalBranches.Presents
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {D : IntervalBranches ι} {u : X → ℝ}
variable (h : D.Presents T u)
include h

/-- Contraction in the interval coordinate. -/
theorem back_bound (w : List ι) (x z : X) :
    |u (T.B.back w x) - u (T.B.back w z)| ≤ D.lam ^ w.length * |u x-u z| := by
  induction w generalizing x z with
  | nil => simp [BranchData.back]
  | cons i w ih =>
    have hh := D.convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (D.branch i) (fun y hy => (Real.norm_eq_abs _).le.trans (D.contracts i y hy))
        (h.inside z) (h.inside x)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,h.inverse,h.inverse] at hh
    rw [List.length_cons,pow_succ,mul_assoc]
    exact (ih _ _).trans (mul_le_mul_of_nonneg_left hh (pow_nonneg D.positive.le _))

variable (V : T.Realization)
variable [TopologicalSpace ι] [DiscreteTopology ι]
attribute [local instance] PiNat.metricSpace

/-- Bound without a common past. Both pasts
give the same geometric bound on a difference of origins. -/
theorem size_pair (x z : X) (a b : V.retained) :
    |displacement V.recode.B.shift x z a b| ≤ 2 * (D.K * (1-D.lam)⁻¹) * |u x-u z| := by
  unfold displacement
  rw [show ∀ p q r : ℝ, p-q+r = p-(q-r) from fun _ _ _ => by ring]
  have hh (v : V.retained) : |V.recode.B.shift z v - V.recode.B.shift x v| ≤
      D.K * (1-D.lam)⁻¹ * |u x-u z| := by
    rw [h.symbolic_shift V,abs_sub_comm (u x)]
    exact D.potential_bound _ (h.inside x) (h.inside z)
  rw [mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add (hh b) (hh a))

/-- Symbolic regularity. The common prefix
acts on both futures before applying the preceding estimate. -/
theorem size :
    ∃ η : ℝ, 0 < η ∧ ∀ x z a b, |displacement V.recode.B.shift x z a b| ≤
      2*(D.K*(1-D.lam)⁻¹)*|u x-u z| * dist a b ^ η := by
  let η := Real.logb (1/2) D.lam
  have hp : 0 < η := Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num)
    D.positive D.strict
  refine ⟨η,hp,fun x z a b => ?_⟩
  by_cases he : a = b
  · subst b
    simp [displacement,sub_eq_add_neg,add_assoc,Real.zero_rpow hp.ne']
  have hpre : CommonPrefixes V.recode.B id :=
    commonPrefixes_subtype id (fun a => V.tail_mem a.property) V.head_drop
  obtain ⟨w,y,v,hd,ha,hb⟩ := hpre a b he
  change a = _ at ha
  change b = _ at hb
  rw [hd,ha,hb,V.recode.strip_estimates.word,pow_rpow_swap (by norm_num : (0:ℝ) ≤ 1/2),
    Real.rpow_logb (by norm_num) (by norm_num) D.positive]
  have hpos : 0 ≤ 2*(D.K*(1-D.lam)⁻¹) :=
    mul_nonneg (by norm_num) (mul_nonneg D.bound (inv_nonneg.mpr (sub_nonneg.mpr D.strict.le)))
  refine (h.size_pair V _ _ y v).trans ?_
  rw [mul_assoc _ |u x-u z|,mul_comm |u x-u z|]
  exact mul_le_mul_of_nonneg_left (h.back_bound w x z) hpos

end
end Flows.Framework.IntervalBranches.Presents
