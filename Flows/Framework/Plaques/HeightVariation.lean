module

public import Flows.Framework.Plaques.HeightTranslation

/-! # Comparing two weighted restrictions to the same interval -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {u w : ℝ → ℝ} {K L A a b v α : ℝ}
noncomputable section

/-- Difference on the same interval.
The common truncation restricts the squared difference to the overlap. -/
theorem cut_difference (hm : Measurable u) (hn : Measurable w)
    (hu : ∀ s, |u s| ≤ K) (hw : ∀ s, |w s| ≤ K) (hl : b-a ≤ 1)
    (ha : 0 ≤ A) (he : (∫ s in Ioo a b, |u s - w s|^2) ≤ A^2) :
    HeightBound (fun s => (Ioo a b).indicator u s - (Ioo a b).indicator w s) A := by
  have hi := short_height (hm.sub hn) (fun s => (abs_sub _ _).trans (add_le_add (hu s) (hw s))) hl
  have e : (fun s => (Ioo a b).indicator u s - (Ioo a b).indicator w s) =
      (Ioo a b).indicator (fun s => u s - w s) := by
    ext s
    by_cases hs : s ∈ Ioo a b <;> simp [hs]
  rw [e]
  refine ⟨ha,hi.2.1,?_⟩
  have eq : (fun s => ((Ioo a b).indicator (fun s => u s - w s) s)^2) =
      (Ioo a b).indicator (fun s => |u s - w s|^2) := by
    ext s
    by_cases hs : s ∈ Ioo a b <;> simp [hs]
  rw [eq,integral_indicator measurableSet_Ioo]
  exact he

/-- Variation of a weighted function.
Separate the change in the observable from the change in its weight. -/
theorem weighted_difference {p q d : ℝ} (hm : Measurable u) (hn : Measurable w)
    (hd : HeightBound (fun s => u s - w s) (K*d)) (hw : HeightBound w K)
    (hp : |p| ≤ L) (hq : |p-q| ≤ A*d) (hc : 2*(L+A)*K*d ≤ b) :
    HeightBound (fun s => p*u s - q*w s) b := by
  have h₁ := hd.scale (mul_le_mul_of_nonneg_right hp hd.1)
  have h₂ := hw.scale (mul_le_mul_of_nonneg_right hq hw.1)
  have he : (fun s => p*u s - q*w s) =
      (fun s => p*(u s-w s) + (p-q)*w s) := by ext s; ring
  rw [he]
  apply h₁.add_bound h₂ (measurable_const.mul (hm.sub hn)) (measurable_const.mul hn)
  linarith

end
end Flows.Framework
