module

public import Flows.Framework.Profiles.QuarterDifference

/-! # The two estimates for a dyadic input -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section

variable [MetricSpace X]

/-- Small height at fine scales.
Use the translation estimate at the negative width. -/
theorem Profile.Regular.quarter_height (h : u.Regular K α R) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (x : X) : HeightBound ((u.quarter r).value x) (K * r^α) := by
  have ht := h.translate x (-r) (by rwa [abs_neg,abs_of_nonneg hr])
  simp only [abs_neg,abs_of_nonneg hr,sub_neg_eq_add] at ht
  exact ht.scale (a := 1/4) (by rw [abs_of_pos (by norm_num)]; linarith [ht.1])

/-- Two bounds for variation.
Taking the future difference first preserves the distance factor.
Taking the height difference first preserves the scale factor. -/
theorem Profile.Regular.quarter_variation (h : u.Regular K α R) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (x z : X) :
    let w := fun s => (u.quarter r).value x s - (u.quarter r).value z s
    HeightBound w (K * dist x z ^ α) ∧ HeightBound w (K * r ^ α) := by
  have ht (p : X) := h.translate p (-r) (by rwa [abs_neg,abs_of_nonneg hr])
  simp only [abs_neg,abs_of_nonneg hr,sub_neg_eq_add] at ht
  have hm (p : X) : Measurable (fun s => u.value p s - u.value p (s+r)) :=
    (u.slice p).sub ((u.slice p).comp (measurable_id.add measurable_const))
  constructor
  · have he := (h.future x z).quarter ((u.slice x).sub (u.slice z)) r
    convert he using 1
    ext s
    simp only [quarter]
    ring
  have he := (ht x).pair_quarter (ht z) (hm x) (hm z)
  simpa only [quarter,mul_sub] using he

end
end Flows.Framework
