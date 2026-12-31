module

public import Flows.Framework.Profiles.TentLimit
public import Flows.Framework.Plaques.ScaleInterpolation

/-! # Triangular averages of profiles -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile

/-- Support of a height average.
Only points within the width of the support can contribute. -/
theorem average_support {f : ℝ → ℝ} (hs : ∀ s, R ≤ |s| → f s = 0)
    (r : ℝ) (s : ℝ) (h : R+r ≤ |s|) :
    tentAverage r f s = 0 := by
  have he (t : ℝ) : tent r (s-t) * f t = 0 := by
    by_cases ht : R ≤ |t|
    · rw [hs t ht,mul_zero]
    have ha := abs_add_le (s-t) t
    rw [sub_add_cancel] at ha
    rw [tent_zero (show r ≤ |s-t| by linarith),zero_mul]
  simp only [tentAverage,he,integral_zero]

/-- Profile average. Smooth each height fiber
with a common positive width, retaining the past. -/
def average (u : Profile X Y) (r : ℝ) (hr : 0 < r) : Profile X Y where
  past := u.past
  value x := tentAverage r (u.value x)
  measurable := by
    have hm : Measurable (fun p : (X × ℝ) × ℝ =>
        tent r (p.1.2-p.2) * u.value p.1.1 p.2) :=
      ((continuous_tent r).measurable.comp
        ((measurable_snd.comp measurable_fst).sub measurable_snd)).mul
          (u.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  bounded := by
    obtain ⟨R,K,hR,hK,hs,hu⟩ := u.bounded
    exact ⟨R+r,K,by linarith,hK,fun x => average_support (hs x) r,
      fun x => (hu x).average (u.slice x) hr⟩

/-- Output profile.
For positive indices take the difference with the right translate
of the smoothed profile. -/
def output (u : Profile X Y) (Q : ℝ) (i : ℕ) : Profile X Y :=
  let r := dyadicWidth Q i
  let w := u.average r (by unfold r dyadicWidth; positivity)
  if i = 0 then w else (w.quarter (-r)).scale 4

/-- Output value. The scaling cancels the
quarter factor in the translated difference. -/
theorem output_eq (u : Profile X Y) (Q : ℝ) (i : ℕ) (x : X) (s : ℝ) :
    (u.output Q i).value x s = heightOutput Q i (u.value x) s := by
  by_cases hi : i = 0
  · simp [output,heightOutput,hi,average]
  simp only [output,heightOutput,ite_eq_right hi,scale,quarter,average,← sub_eq_add_neg]
  ring

/-- Plaque coordinate. Neither operation changes
the unstable plaque. -/
theorem input_output_past (u : Profile X Y) (Q : ℝ) (i : ℕ) :
    ((u.scaleInput Q i).output Q i).past = u.past := by
  by_cases hi : i = 0 <;> simp [output,scaleInput,hi,average,quarter,scale]

end Profile
end
end Flows.Framework
