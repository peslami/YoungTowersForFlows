module

public import Flows.Framework.Profiles.TentArea
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Length of the overlap in two successive interval averages -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}

/-- Overlap length. The two intervals have the
same length. Their common length decreases linearly with the
distance between their right endpoints. -/
theorem overlap_length (r s t : ℝ) :
    volume.real (Icc (s-r) s ∩ Icc (t-r) t) = max (r-|s-t|) 0 := by
  rw [Icc_inter_Icc,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal']
  rcases le_total s t with h | h
  · rw [max_eq_right (by linarith : s-r ≤ t-r),min_eq_left h,abs_of_nonpos (by linarith)]
    ring_nf
  rw [max_eq_left (by linarith : t-r ≤ s-r),min_eq_right h,abs_of_nonneg (by linarith)]
  ring_nf

/-- Moving interval integrand.
At left endpoint v retain the function between v and v+r. -/
def movingInterval (r : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) :=
  (Icc p.1 (p.1+r)).indicator f p.2

/-- Integration over left endpoints.
For fixed t the admissible left endpoints lie between t-r and t. -/
theorem moving_overlap (r s t : ℝ) (f : ℝ → ℝ) :
    (∫ v in Icc (s-r) s, movingInterval r f (v,t)) =
      max (r-|s-t|) 0 * f t := by
  have he : (fun v => movingInterval r f (v,t)) =
      (Icc (t-r) t).indicator (fun _ => f t) := by
    funext v
    have h : t ∈ Icc v (v+r) ↔ v ∈ Icc (t-r) t := by
      simp only [mem_Icc]
      constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
    simp only [movingInterval,indicator,h]
  rw [he,setIntegral_indicator measurableSet_Icc,setIntegral_const,
    smul_eq_mul,overlap_length]

end
end Flows.Framework
