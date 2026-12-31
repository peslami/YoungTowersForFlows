module

public import Flows.Framework.Profiles.OutputMass

/-! # Scaling and translation of the window operators -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section
open scoped Topology
namespace Profile

/-- Output plaque.
The past coordinate is unchanged by smoothing and differencing. -/
theorem output_past (u : Profile X Y) (Q : ℝ) (i : ℕ) : (u.output Q i).past = u.past := by
  by_cases h : i = 0 <;> simp [output,h,average,quarter,scale]

/-- Scaled output. A scalar passes through the
convolution and the difference of the two translates. -/
theorem output_scale (u : Profile X Y) (Q : ℝ) (i : ℕ) (a : ℝ) (x : X) (s : ℝ) :
    ((u.scale a).output Q i).value x s = a * (u.output Q i).value x s := by
  have he (r t : ℝ) : tentAverage r ((u.scale a).value x) t =
      a * tentAverage r (u.value x) t := by
    unfold tentAverage
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only [scale]; ring)
  rw [output_eq,output_eq]
  simp only [heightOutput,he]
  split <;> ring

/-- Translated output. The translation commutes
with each smoothing and difference. -/
theorem output_shift (u : Profile X Y) (Q : ℝ) (i : ℕ) (v : ℝ) (x : X) (s : ℝ) :
    ((u.shift v).output Q i).value x s = (u.output Q i).value x (s-v) := by
  have he (r t : ℝ) : tentAverage r ((u.shift v).value x) t =
      tentAverage r (u.value x) (t-v) := by
    rw [tent_translations,tent_translations]
    exact integral_congr_ae (Eventually.of_forall fun b => by
      simp only [shift,sub_right_comm t b v])
  simp only [output_eq,heightOutput,he,sub_right_comm s (dyadicWidth Q i) v]

variable [MeasurableSpace M]

/-- Change of observation time.
After smoothing the translation still adds the signed shift. -/
theorem observe_output_shift (u : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (ν : Measure X) (Q : ℝ) (i : ℕ) (v t : ℝ) (g : M → ℝ) :
    ((u.shift v).output Q i).observe ψ o ν t g =
      (u.output Q i).observe ψ o ν (t+v) g := by
  rw [← observe_shift]
  simp only [observe,output_shift,output_past]
  simp only [shift,output_past]

end Profile
end
end Flows.Framework
