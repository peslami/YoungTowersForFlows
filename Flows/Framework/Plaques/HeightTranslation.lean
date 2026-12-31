module

public import Flows.Framework.Plaques.HeightEdges

/-! # Translation estimates with moving endpoints -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {u w : ℝ → ℝ} {K L A a b v α : ℝ}
noncomputable section
open Thickening

/-- Squared power. Use a common exponent for
the integral and the square of its norm bound. -/
theorem double_exponent {r : ℝ} (hr : 0 ≤ r) (α : ℝ) :
    r ^ (2*α) = (r ^ α)^2 := by
  rw [mul_comm,Real.rpow_mul hr,Real.rpow_two]

/-- Translation of a truncated function.
The two endpoint terms cost at most four times the translation
length times the squared supremum bound. -/
theorem cut_translation (hm : Measurable u) (hb : ∀ s, |u s| ≤ K)
    (hv : |v| ≤ 1) (ha : α ≤ 1/2)
    (he : (∫ s in Ioo a b ∩ {s | s-v ∈ Ioo a b}, (u s - u (s-v))^2) ≤
      K^2 * |v| ^ (2*α)) :
    HeightBound (fun s => (Ioo a b).indicator u s - (Ioo a b).indicator u (s-v))
      (3*K * |v| ^ α) := by
  let S := Ioo a b ∩ {s | s-v ∈ Ioo a b}
  have hs : MeasurableSet S := measurableSet_Ioo.inter
    ((measurable_id.sub measurable_const) measurableSet_Ioo)
  have hk := (abs_nonneg _).trans (hb 0)
  have hu : Integrable (S.indicator (fun s => (u s - u (s-v))^2)) := by
    apply (integrable_indicator_iff hs).mpr
    refine (integrableOn_const (s := Ioo a b) (C := (K+K)^2)
      (by simp [Real.volume_Ioo])).mono_set (show S ⊆ Ioo a b from inter_subset_left)
      |>.mono' ((hm.sub (hm.comp (measurable_id.sub measurable_const))).pow_const
        (2:ℕ)).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hb _) (hb _))) _
  obtain ⟨ia,ea⟩ := window_integral a (abs_nonneg v)
  obtain ⟨ib,eb⟩ := window_integral b (abs_nonneg v)
  have ht := hm.indicator (measurableSet_Ioo (a := a) (b := b))
  refine HeightBound.majorize (ht.sub (ht.comp (measurable_id.sub measurable_const)))
    (hu.add ((ia.add ib).const_mul (K^2))) (edge_bound hb a b v) (by positivity) ?_
  have hi : Integrable (fun s => K^2 * (window a |v| s + window b |v| s)) :=
    (ia.add ib).const_mul _
  simp only [Pi.add_apply]
  rw [integral_add hu hi,integral_indicator hs,
    integral_const_mul,integral_add ia ib,ea,eb]
  have hp : |v| ≤ |v| ^ (2*α) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge_of_imp
      (abs_nonneg v) hv (show 2*α ≤ 1 by linarith) (by norm_num)
  rw [double_exponent (abs_nonneg _)] at hp he
  unfold S
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg K),mul_nonneg (sq_nonneg K) (abs_nonneg v)]

end
end Flows.Framework
