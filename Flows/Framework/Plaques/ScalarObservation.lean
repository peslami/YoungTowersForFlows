module

public import Flows.Framework.Plaques.ScalarProfile

/-! # Integrals of complex profiles -/

@[expose] public section
open MeasureTheory Set Function
namespace Flows.Framework.ComplexProfile
noncomputable section
variable {X Y M : Type*} [MeasurableSpace X] {ν : Measure X} {L : ℝ}

/-- Complex mass.
The future marginal and height measure form a product. -/
def mass (u : ComplexProfile X Y) (ν : Measure X) :=
  ∫ z, uncurry u.value z ∂ν.prod volume

/-- Integrability.
The real and imaginary parts have a common height majorant. -/
theorem integrable (u : ComplexProfile X Y) (hn : ν univ = 1) :
    Integrable (uncurry u.value) (ν.prod volume) :=
  ((YoungStructure.profile_integrable hn u.re).abs.add
    (YoungStructure.profile_integrable hn u.im).abs).mono' u.measurable.aestronglyMeasurable
      (.of_forall fun _ => Complex.norm_le_abs_re_add_abs_im _)

/-- Coordinate masses.
In each projection the height integral is taken first. -/
theorem mass_parts (u : ComplexProfile X Y) (hn : ν univ = 1) :
    (u.mass ν).re = u.re.mass ν ∧ (u.mass ν).im = u.im.mass ν := by
  let _ : IsFiniteMeasure ν := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  have he (v : Profile X Y) : v.mass ν = ∫ z, uncurry v.value z ∂ν.prod volume :=
    (integral_prod _ (YoungStructure.profile_integrable hn v)).symm
  rw [he,he]
  exact integral_parts (u.integrable hn)

variable [MeasurableSpace Y] [MeasurableSpace M] (ψ : BorelFlow M)
    {o : X × Y → M} {g : M → ℂ}

/-- Complex observation.
Multiply the profile and test directly at the translated time. -/
def observe (u : ComplexProfile X Y) (ψ : BorelFlow M) (o : X × Y → M)
    (ν : Measure X) (t : ℝ) (g : M → ℂ) :=
  ∫ z, u.value z.1 z.2 * g (ψ.act (t+z.2) (o (z.1,u.past))) ∂ν.prod volume

/-- Coordinates of an observation.
All four real products are integrable before applying Fubini. -/
theorem observe_parts (u : ComplexProfile X Y) (ho : Measurable o) (hn : ν univ = 1)
    (t : ℝ) (hg : Measurable g) (hb : ∀ p, ‖g p‖ ≤ L) :
    (u.observe ψ o ν t g).re = u.re.observe ψ o ν t (fun p => (g p).re) -
      u.im.observe ψ o ν t (fun p => (g p).im) ∧
    (u.observe ψ o ν t g).im = u.re.observe ψ o ν t (fun p => (g p).im) +
      u.im.observe ψ o ν t (fun p => (g p).re) := by
  let _ : IsFiniteMeasure ν := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  let f (z : X × ℝ) := g (ψ.act (t+z.2) (o (z.1,u.past)))
  have hm : Measurable f := hg.comp (ψ.measurable.comp
    ((measurable_const.add measurable_snd).prodMk (ho.comp (measurable_fst.prodMk measurable_const))))
  have hi : Integrable (fun z => ‖uncurry u.value z‖ * ‖f z‖) (ν.prod volume) := by
    refine ((u.integrable hn).norm.mul_const L).mono'
      (u.measurable.norm.mul hm.norm).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have he (p q : ℂ →L[ℝ] ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) (hq : ∀ z, |q z| ≤ ‖z‖) :
      (u.part p hp).observe ψ o ν t (fun x => q (g x)) =
      ∫ z, p (uncurry u.value z) * q (f z) ∂ν.prod volume := by
    have hj : Integrable (fun z => p (uncurry u.value z) * q (f z)) (ν.prod volume) := by
      refine hi.mono' (((p.continuous.measurable.comp u.measurable).mul
        (q.continuous.measurable.comp hm)).aestronglyMeasurable) (.of_forall fun z => ?_)
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hp _) (hq _) (abs_nonneg _) (norm_nonneg _)
    exact (integral_prod _ hj).symm
  obtain ⟨hr,hi'⟩ := bilinear_parts u.measurable hm hi
  exact ⟨hr.trans (congrArg₂ (· - ·)
    (he Complex.reCLM Complex.reCLM Complex.abs_re_le_norm Complex.abs_re_le_norm).symm
    (he Complex.imCLM Complex.imCLM Complex.abs_im_le_norm Complex.abs_im_le_norm).symm),
    hi'.trans (congrArg₂ (· + ·)
    (he Complex.reCLM Complex.imCLM Complex.abs_re_le_norm Complex.abs_im_le_norm).symm
    (he Complex.imCLM Complex.reCLM Complex.abs_im_le_norm Complex.abs_re_le_norm).symm)⟩

end
end Flows.Framework.ComplexProfile
