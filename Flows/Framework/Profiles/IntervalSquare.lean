module

public import Flows.Framework.Profiles.TentLimit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Integrals of translates on an interval -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {r Q : ℝ} {f : ℝ → ℝ}
variable {K : ℝ}

/-- Square of an interval integral.
Integrate the nonnegative square obtained by subtracting the mean. -/
theorem interval_square (hr : 0 < r)
    (hf : IntegrableOn f (Ioc 0 r)) (hi : IntegrableOn (fun s => f s ^ 2) (Ioc 0 r)) :
    (∫ s in Ioc 0 r, f s)^2 ≤ r * ∫ s in Ioc 0 r, f s ^ 2 := by
  let a := ∫ s in Ioc 0 r, f s
  let μ := (volume : Measure ℝ).restrict (Ioc 0 r)
  have hc : Integrable (fun _ => a^2) μ :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have h := integral_mono (hf.const_mul (2*r*a)) ((hi.const_mul (r^2)).add hc)
    (fun s => by simp only [Pi.add_apply]; nlinarith [sq_nonneg (r*f s-a)])
  simp only [Pi.add_apply] at h
  rw [integral_add (hi.const_mul _) hc,integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hr.le] at h
  apply le_of_mul_le_mul_left _ hr
  unfold a at h
  linarith

/-- Integrated translated square.
At fixed translation the integral on the full line is unchanged.
Fubini then supplies the factor of the interval length. -/
theorem translated_square (hr : 0 < r) (hm : Measurable f)
    (hi : Integrable (fun s => f s ^ 2)) :
    Integrable (fun s => ∫ v in Ioc 0 r, f (s+v)^2) ∧
    (∫ s, ∫ v in Ioc 0 r, f (s+v)^2) = r * ∫ s, f s ^ 2 := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 r)
  let G := fun p : ℝ × ℝ => f (p.1+p.2)^2
  have hg : Measurable G := (hm.comp (measurable_fst.add measurable_snd)).pow_const _
  have ht (v : ℝ) : Integrable (fun s => G (s,v)) := hi.comp_add_right v
  have he (v : ℝ) : (∫ s, G (s,v)) = ∫ s, f s ^ 2 :=
    integral_add_right_eq_self (fun s => f s^2) v
  have hj : Integrable G (volume.prod μ) := by
    apply (integrable_prod_iff' hg.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall ht,?_⟩
    have hp (p : ℝ × ℝ) : 0 ≤ G p := sq_nonneg _
    simp only [Real.norm_of_nonneg (hp _),he]
    exact integrableOn_const (by simp [Real.volume_Ioc])
  refine ⟨hj.integral_prod_left,?_⟩
  change (∫ s, ∫ v, G (s,v) ∂μ) = _
  rw [← integral_prod G hj,integral_prod_symm G hj]
  simp_rw [he]
  unfold μ
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal hr.le]

end
end Flows.Framework
