import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Prod

/-! # A bounded representative of the section density -/

open MeasureTheory Set Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {C : ℝ} {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Two-sided bounds on the density.
The exceptional set can be assigned the value one. -/
theorem bounded_density (hC : 1 ≤ C)
    (hu : μ ≤ ENNReal.ofReal C • ν) (hl : ν ≤ ENNReal.ofReal C • μ) :
    ∃ H : X → ℝ, Measurable H ∧ (∀ p, C⁻¹ ≤ H p ∧ H p ≤ C) ∧
      μ = ν.withDensity (fun p => ENNReal.ofReal (H p)) := by
  let K := ENNReal.ofReal C
  have hc := zero_lt_one.trans_le hC
  have hK : K ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hK' : K ≠ ∞ := ENNReal.ofReal_ne_top
  have ha : μ ≪ ν := by
    intro s hs
    exact nonpos_iff_eq_zero.mp ((hu s).trans (by rw [smul_apply,smul_eq_mul,hs,mul_zero]))
  have h₁ : μ.rnDeriv ν ≤ᵐ[ν] (fun _ => K) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
      (fun s hs _ => ?_)
    rw [setLIntegral_const,← withDensity_apply _ hs,μ.withDensity_rnDeriv_eq ν ha]
    exact hu s
  have h₂ : (fun _ => K⁻¹) ≤ᵐ[ν] μ.rnDeriv ν := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const (fun s hs _ => ?_)
    rw [setLIntegral_const,← withDensity_apply _ hs,μ.withDensity_rnDeriv_eq ν ha]
    refine (mul_le_mul_right (hl s) K⁻¹).trans_eq ?_
    change K⁻¹ * (K * μ s) = _
    rw [← mul_assoc,ENNReal.inv_mul_cancel hK hK',one_mul]
  let H := fun x => (μ.rnDeriv ν x).toReal
  let A := H ⁻¹' Icc C⁻¹ C
  have hm : Measurable H := (μ.measurable_rnDeriv ν).ennreal_toReal
  have he : ∀ᵐ x ∂ν, x ∈ A ∧ ENNReal.ofReal (H x) = μ.rnDeriv ν x := by
    filter_upwards [h₁,h₂] with x hx hy
    have hp := ne_top_of_le_ne_top hK' hx
    have ht := ENNReal.toReal_mono hp hy
    have ht' := ENNReal.toReal_mono hK' hx
    change ((ENNReal.ofReal C)⁻¹).toReal ≤ H x at ht
    rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal hc.le] at ht
    change H x ≤ (ENNReal.ofReal C).toReal at ht'
    rw [ENNReal.toReal_ofReal hc.le] at ht'
    exact ⟨⟨ht,ht'⟩,ENNReal.ofReal_toReal hp⟩
  classical
  refine ⟨A.piecewise H (fun _ => 1),hm.piecewise (hm measurableSet_Icc) measurable_const,?_,?_⟩
  · intro p
    by_cases hp : p ∈ A
    · rw [piecewise_eq_of_mem _ _ _ hp]
      exact hp
    rw [piecewise_eq_of_notMem _ _ _ hp]
    exact ⟨inv_le_one_of_one_le₀ hC,hC⟩
  refine (μ.withDensity_rnDeriv_eq ν ha).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [he] with x hx
  rw [piecewise_eq_of_mem _ _ _ hx.1,hx.2]

end Flows.Billiards3D.Section
