module

public import Flows.Framework.Plaques.HeightEstimates

/-! # Boundary terms under a translation of a truncated function -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {u w : ℝ → ℝ} {K L A a b v α : ℝ}
noncomputable section
open Thickening

/-- Boundary majorant. Away from the overlap,
a nonzero difference requires a crossing of one endpoint. -/
theorem edge_bound (hb : ∀ s, |u s| ≤ K) (a b v s : ℝ) :
    ((Ioo a b).indicator u s - (Ioo a b).indicator u (s-v)) ^ 2 ≤
      (Ioo a b ∩ {s | s-v ∈ Ioo a b}).indicator (fun r => (u r - u (r-v))^2) s +
        K^2 * (window a |v| s + window b |v| s) := by
  have hz (p : ℝ) : 0 ≤ window p |v| s := by
    simp only [window,indicator,Pi.one_apply]
    split <;> norm_num
  have hn := mul_nonneg (sq_nonneg K) (add_nonneg (hz a) (hz b))
  have he : (s ∈ Ioo a b ↔ s-v ∈ Ioo a b) ∨ 1 ≤ window a |v| s + window b |v| s := by
    by_cases h : s ∈ Icc (a-|v|) (a+|v|)
    · exact Or.inr (le_add_of_le_of_nonneg (by simp [window,h]) (hz b))
    by_cases j : s ∈ Icc (b-|v|) (b+|v|)
    · exact Or.inr (le_add_of_nonneg_of_le (hz a) (by simp [window,j]))
    left
    simp only [mem_Icc,not_and_or,not_le] at h j
    simp only [mem_Ioo]
    have := le_abs_self v
    have h' := neg_le_abs v
    rcases h with h | h <;> rcases j with j | j <;>
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  have hd (r) : u r ^ 2 ≤ K^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hb r) 2
  by_cases h : s ∈ Ioo a b <;> by_cases j : s-v ∈ Ioo a b
  · simpa [indicator,h,j,-mem_Ioo] using le_add_of_nonneg_right (a := (u s - u (s-v))^2) hn
  · have hw := he.resolve_left (by simp [h,j])
    simpa [indicator,h,j,-mem_Ioo] using (hd s).trans (le_mul_of_one_le_right (sq_nonneg K) hw)
  · have hw := he.resolve_left (by simp [h,j])
    simpa [indicator,h,j,-mem_Ioo] using (hd (s-v)).trans (le_mul_of_one_le_right (sq_nonneg K) hw)
  simpa [indicator,h,j,-mem_Ioo] using hn

end
end Flows.Framework
