module

public import Flows.Framework.Decay.ScalarAmplitude

/-! # Centered observations of complex amplitudes -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.ComplexProfile
noncomputable section
variable {X Y M : Type*} [MeasurableSpace X] [MeasurableSpace M] {ψ : BorelFlow M}
    {o : X × Y → M} {ν : Measure X} {w : Profile X Y} {u : ComplexProfile X Y}
    {g : M → ℂ} {Q t γ B : ℝ} {j : ℕ}

/-- Complex centered observation.
Extend the real observation bilinearly. Each real term uses the same
reference at index zero and the same output operator at every index. -/
def centered (u : ComplexProfile X Y) (w : Profile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (ν : Measure X) (Q : ℝ) (j : ℕ) (t : ℝ) (g : M → ℂ) : ℂ :=
  ⟨u.re.centered w ψ o ν Q j t (fun x => (g x).re) -
    u.im.centered w ψ o ν Q j t (fun x => (g x).im),
   u.re.centered w ψ o ν Q j t (fun x => (g x).im) +
    u.im.centered w ψ o ν Q j t (fun x => (g x).re)⟩

/-- Real input.
The two centered observations are coordinates of one complex number. -/
theorem centered_real (v : Profile X Y) (w : Profile X Y) (ψ : BorelFlow M)
    (o : X × Y → M) (ν : Measure X) (Q : ℝ) (j : ℕ) (t : ℝ) (g : M → ℂ) :
    |v.centered w ψ o ν Q j t (fun x => (g x).re)| ≤
      ‖(ofReal v).centered w ψ o ν Q j t g‖ ∧
    |v.centered w ψ o ν Q j t (fun x => (g x).im)| ≤
      ‖(ofReal v).centered w ψ o ν Q j t g‖ := by
  let z := (ofReal v).centered w ψ o ν Q j t g
  simpa only [z,centered,(ofReal_parts v).1,(ofReal_parts v).2,Profile.centered_scale,
    zero_mul,add_zero,sub_zero] using And.intro (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

variable [MetricSpace X]

/-- Combining estimates.
A common bound on the two real tests for every real input
controls the complex observation with the same parameters. -/
theorem centered_bound (hu : u.Amplitude γ 1)
    (hr : ∀ v : Profile X Y, v.Amplitude γ 1 →
      |v.centered w ψ o ν Q j t (fun x => (g x).re)| ≤ B)
    (hi : ∀ v : Profile X Y, v.Amplitude γ 1 →
      |v.centered w ψ o ν Q j t (fun x => (g x).im)| ≤ B) :
    ‖u.centered w ψ o ν Q j t g‖ ≤ 4*B := by
  have h₁ : u.re.Amplitude γ 1 := hu.part Complex.reCLM Complex.abs_re_le_norm
  have h₂ : u.im.Amplitude γ 1 := hu.part Complex.imCLM Complex.abs_im_le_norm
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  unfold centered
  exact (add_le_add ((abs_sub _ _).trans (add_le_add (hr _ h₁) (hi _ h₂)))
    ((abs_add_le _ _).trans (add_le_add (hi _ h₁) (hr _ h₂)))).trans_eq (by ring)

end
end Flows.Framework.ComplexProfile
