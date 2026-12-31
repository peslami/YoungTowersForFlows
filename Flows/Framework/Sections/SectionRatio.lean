module

public import Flows.Framework.Sections.SectionLaw
public import Flows.Framework.Suspension.DensityVersion

/-! # Integrating the four-point density ratio -/

@[expose] public section
open Set Function Filter MeasureTheory Real
open scoped Classical ENNReal
noncomputable section
namespace Flows.Framework.SectionAgreement
variable {X Y : Type*} [MeasurableSpace Y] {m : Measure Y} {A L : ℝ}

/-- Comparison at a fixed past. Integrate in the
second past against the normalized past measure. The two integrals
of the density sections are one. -/
theorem integrate_ratio {f g : Y → ℝ} {y : Y}
    (hf : (∫ v, f v ∂m) = 1) (hg : (∫ v, g v ∂m) = 1)
    (hy : 0 < g y) (hu : g y ≤ L) (ha : 0 ≤ A)
    (hp : ∀ᵐ v ∂m, 0 < f v)
    (he : ∀ᵐ v ∂m, |f y*g v/(f v*g y)-1| ≤ A) :
    dist (f y) (g y) ≤ A * L := by
  have hi := integrable_of_integral_eq_one hf
  have hj := integrable_of_integral_eq_one hg
  have hh : ∀ᵐ v ∂m, ‖f y*g v - g y*f v‖ ≤ A*L*f v := by
    filter_upwards [hp,he] with v hv h
    rw [div_sub_one (mul_pos hv hy).ne',abs_div,abs_of_pos (mul_pos hv hy),
      div_le_iff₀ (mul_pos hv hy)] at h
    rw [Real.norm_eq_abs,mul_comm (g y)]
    refine h.trans ?_
    rw [mul_comm (f v),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu ha) hv.le
  have ht := norm_integral_le_of_norm_le ((hi.const_mul (A*L))) hh
  rw [integral_sub (hj.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,hf,hg,mul_one,mul_one,mul_one] at ht
  exact ht

variable [MetricSpace X] [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure m] {H : X → Y → ℝ}

/-- Admissible past sections. The ratio bound holds for
almost every pair of futures and almost every second past. -/
theorem ratio_sections (hl : 1 ≤ L) (ha : 0 ≤ A)
    (hb : ∀ᵐ p ∂ν.prod m, H p.1 p.2 ∈ Icc L⁻¹ L)
    (hf : ∀ᵐ x ∂ν, (∫ y, H x y ∂m) = 1)
    (hg : ∀ᵐ y ∂m, (∫ x, H x y ∂ν) = 1)
    (he : ∀ᵐ y ∂m, ∀ᵐ p ∂ν.prod ν, ∀ᵐ v ∂m,
      |H p.1 y * H p.2 v / (H p.1 v * H p.2 y) - 1| ≤ A * dist p.1 p.2) :
    ∀ᵐ y ∂m, Representative.Section ν (A*L) 1 L (fun x => H x y) := by
  have hL := inv_pos.mpr (zero_lt_one.trans_le hl)
  have hu := Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap
    (μ := m) (ν := ν)).quasiMeasurePreserving.ae hb)
  filter_upwards [hu,hg,he] with y hy hh ht
  refine ⟨hy,hh,?_⟩
  filter_upwards [ht,Measure.quasiMeasurePreserving_fst.ae hf,Measure.quasiMeasurePreserving_snd.ae hf,
    Measure.quasiMeasurePreserving_snd.ae hy,Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod hb)]
    with p he₁ hf₁ hf₂ hu₂ hb₁
  rw [Real.rpow_one,mul_right_comm]
  exact integrate_ratio hf₁ hf₂ (hL.trans_le hu₂.1) hu₂.2 (mul_nonneg ha dist_nonneg)
    (hb₁.mono fun _ h => hL.trans_le h.1) he₁

end Flows.Framework.SectionAgreement
