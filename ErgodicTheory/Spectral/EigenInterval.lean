module

public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Eigenfunctions on vertical intervals -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {b L : ℝ} {f : ℝ → ℂ}

/-- Vertical interval.
Fix one height where the eigenfunction relation holds for
almost every translation. Translation invariance then gives
the same coefficient at almost every height in the interval. -/
theorem eigen_interval (hL : 0 < L)
    (h : ∀ᵐ s ∂volume.restrict (Ico 0 L), ∀ᵐ t ∂volume, s+t ∈ Ico 0 L →
      f (s+t) = Complex.exp (↑(b*t)*Complex.I) * f s) :
    ∃ z : ℂ, ∀ᵐ s ∂volume.restrict (Ico 0 L),
      f s = Complex.exp (↑(b*s)*Complex.I) * z := by
  have : (ae (volume.restrict (Ico 0 L))).NeBot :=
    ae_restrict_neBot.mpr (by rw [Real.volume_Ico,sub_zero]; exact (ENNReal.ofReal_pos.mpr hL).ne')
  obtain ⟨u,hu⟩ := h.exists
  refine ⟨Complex.exp (-(↑(b*u)*Complex.I)) * f u,(ae_restrict_iff' measurableSet_Ico).mpr ?_⟩
  filter_upwards [(measurePreserving_sub_right volume u).quasiMeasurePreserving.ae hu]
    with s hs
  intro hmem
  change u + (s-u) ∈ Ico 0 L →
    f (u+(s-u)) = Complex.exp (↑(b*(s-u))*Complex.I) * f u at hs
  rw [add_sub_cancel] at hs
  rw [hs hmem,← mul_assoc,← Complex.exp_add,mul_sub,Complex.ofReal_sub,sub_mul,sub_eq_add_neg]

/-- Coefficient of a vertical section.
Average the profile after removing the phase. The formula
depends on no choice of a base height. -/
def eigenCoefficient (b L : ℝ) (f : ℝ → ℂ) : ℂ :=
  L⁻¹ • ∫ s in Ico 0 L, Complex.exp (-(↑(b*s)*Complex.I)) * f s

/-- Identification of the coefficient.
The integrand is constant almost everywhere, and the interval
has Lebesgue measure equal to its positive length. -/
theorem eigenCoefficient_eq (hL : 0 < L) {z : ℂ}
    (h : ∀ᵐ s ∂volume.restrict (Ico 0 L),
      f s = Complex.exp (↑(b*s)*Complex.I) * z) :
    eigenCoefficient b L f = z := by
  have he : (fun s => Complex.exp (-(↑(b*s)*Complex.I)) * f s)
      =ᵐ[volume.restrict (Ico 0 L)] fun _ => z := by
    filter_upwards [h] with s hs
    rw [hs,← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]
  rw [eigenCoefficient,integral_congr_ae he,setIntegral_const,Measure.real,
    Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hL.le,inv_smul_smul₀ hL.ne']

variable {X : Type*} [MeasurableSpace X] {R : X → ℝ} {F : X × ℝ → ℂ}

/-- Measurability for variable roof lengths.
Use the indicator of the region below the roof in the integral
over the full height line. -/
theorem measurable_eigenCoefficient (hR : Measurable R) (hF : Measurable F) (b : ℝ) :
    Measurable fun x => eigenCoefficient b (R x) (fun s => F (x,s)) := by
  let S := {p : X × ℝ | p.2 ∈ Ico 0 (R p.1)}
  have hs : MeasurableSet S := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hR.comp measurable_fst))
  let H := fun p : X × ℝ => Complex.exp (-(↑(b*p.2)*Complex.I)) * F p
  have hm : Measurable H :=
    (((measurable_const.mul measurable_snd).complex_ofReal.mul measurable_const).neg.cexp).mul hF
  have hi : Measurable fun x => ∫ s, S.indicator H (x,s) ∂volume :=
    (hm.indicator hs).stronglyMeasurable.integral_prod_right'.measurable
  have he (x) : (fun s => S.indicator H (x,s)) =
      (Ico 0 (R x)).indicator (fun s => H (x,s)) := by
    funext s
    by_cases h : s ∈ Ico 0 (R x)
    · rw [indicator_of_mem (show (x,s) ∈ S from h),indicator_of_mem h]
    rw [indicator_of_notMem (show (x,s) ∉ S from h),indicator_of_notMem h]
  simp only [he,integral_indicator measurableSet_Ico] at hi
  exact hR.inv.smul hi

/-- Measurable vertical representation.
For almost every base point, keep the interval restriction on
both the starting and the translated height. -/
theorem eigen_interval_family {μ : Measure X}
    (hR : Measurable R) (hL : ∀ᵐ x ∂μ, 0 < R x) (hF : Measurable F)
    (h : ∀ᵐ x ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 (R x)), ∀ᵐ t ∂volume,
      s+t ∈ Ico 0 (R x) → F (x,s+t) = Complex.exp (↑(b*t)*Complex.I) * F (x,s)) :
    ∃ Z : X → ℂ, Measurable Z ∧ ∀ᵐ x ∂μ, ∀ᵐ s ∂volume.restrict (Ico 0 (R x)),
      F (x,s) = Complex.exp (↑(b*s)*Complex.I) * Z x := by
  refine ⟨_,measurable_eigenCoefficient hR hF b,?_⟩
  filter_upwards [hL,h] with x hx he
  obtain ⟨z,hz⟩ := eigen_interval (f := fun s => F (x,s)) hx he
  rw [eigenCoefficient_eq hx hz]
  exact hz

end
end Flows.Framework
