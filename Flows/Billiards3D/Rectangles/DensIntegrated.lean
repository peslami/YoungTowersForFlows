import Flows.Billiards3D.Rectangles.DensCross

/-! # DensIntegrated -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Density
variable {X Y K : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {H : X × Y → ℝ} {r : ℕ → ℝ}
    {P : Prefix X K} {C t : ℝ}

/-- Integrate over the second past at fixed futures
and fixed first past. Both sections have integral one. -/
theorem integrated [IsFiniteMeasure ν] (hν : ν univ = 1)
    (hH : Measurable H) (hC : 1 ≤ C) (hb : ∀ p, C⁻¹ ≤ H p ∧ H p ≤ C)
    (hx : ∀ x, ∫ y, H (x,y) ∂ν = 1) {x u : X} {y : Y}
    (h : ∀ᵐ v ∂ν, |H (x,y)*H (u,v)/(H (x,v)*H (u,y))-1| ≤ t) :
    |H (x,y)-H (u,y)| ≤ t*(C*C) := by
  have hp : 0 < C := zero_lt_one.trans_le hC
  have hpos (p) := (inv_pos.mpr hp).trans_le (hb p).1
  have hi (w : X) : Integrable (fun v => H (w,v)) ν := by
    apply (integrable_const C).mono'
      (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact Eventually.of_forall fun v => by
      change ‖H (w,v)‖ ≤ C
      rw [Real.norm_eq_abs,abs_of_pos (hpos _)]
      exact (hb _).2
  have h₀ : ∀ᵐ v ∂ν, ‖H (x,y)*H (u,v)-H (x,v)*H (u,y)‖ ≤ t*(C*C) := by
    filter_upwards [h] with v hv
    rw [Real.norm_eq_abs]
    exact cancel (mul_pos (hpos _) (hpos _))
      (mul_le_mul (hb _).2 (hb _).2 (hpos _).le hp.le) hv
  have hh := norm_integral_le_of_norm_le_const h₀
  rw [integral_sub ((hi u).const_mul _) ((hi x).mul_const _),integral_const_mul,
    integral_mul_const,hx,hx,mul_one,one_mul,Real.norm_eq_abs,Measure.real,hν,
    ENNReal.toReal_one,mul_one] at hh
  exact hh

end Flows.Billiards3D.Section.Density
