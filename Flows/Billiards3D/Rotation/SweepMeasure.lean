import Flows.Billiards3D.Rotation.SweepProduct

/-! # Weighted integration in plane, tilt and time -/

open Billiard3D MeasureTheory Set Metric Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

variable {m ψ : E2 → ℝ} {κ : ℝ → ℝ}
local notation "Y" => E2 × E2 × ℝ

/-- The product measure in the three variables. -/
def parameters (m ψ : E2 → ℝ) (κ : ℝ → ℝ) : Measure Y :=
  (weightedVolume m).prod ((weightedVolume ψ).prod (weightedVolume κ))

/-- Finiteness of each factor. -/
theorem UnitWeight.finite {U : Type} [MeasureSpace U] {w : U → ℝ} (h : UnitWeight w) :
    IsFiniteMeasure (weightedVolume w) := ⟨by rw [h.measure]; exact ENNReal.one_lt_top⟩

/-- Unit mass on the product. -/
theorem parameters_total (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ) :
    parameters m ψ κ univ = 1 := by
  have := hp.finite
  have := hk.finite
  simp [parameters,Measure.prod_apply,hm.measure,hp.measure,hk.measure]

/-- Unfolding the three weights. -/
theorem parameters_integral (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ)
    {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂parameters m ψ κ) =
      ∫⁻ u, ∫⁻ a, ∫⁻ s, ENNReal.ofReal (m u*ψ a*κ s) * f (u,a,s) := by
  have := hp.finite
  have := hk.finite
  rw [parameters,lintegral_prod _ hf.aemeasurable,
    weightedVolume,lintegral_withDensity_eq_lintegral_mul _ hm.meas.ennreal_ofReal
      hf.lintegral_prod_right']
  refine lintegral_congr fun u => ?_
  have hu : Measurable (fun x : E2 × ℝ => f (u,x)) := hf.comp (measurable_const.prodMk measurable_id)
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ hu.aemeasurable,weightedVolume,
    lintegral_withDensity_eq_lintegral_mul _ hp.meas.ennreal_ofReal hu.lintegral_prod_right',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun a => ?_
  have hs : Measurable (fun s : ℝ => f (u,a,s)) :=
    hu.comp (measurable_const.prodMk measurable_id)
  simp only [Pi.mul_apply]
  rw [weightedVolume,lintegral_withDensity_eq_lintegral_mul _ hk.meas.ennreal_ofReal hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun s => ?_
  simp only [Pi.mul_apply,ENNReal.ofReal_mul (hp.nonneg a),
    ENNReal.ofReal_mul (hm.nonneg u),mul_assoc]

/-- Plane integration at fixed tilt and time. -/
theorem parameters_real (hm : UnitWeight m) (hp : UnitWeight ψ) (hk : UnitWeight κ)
    {f : Y → ℝ} (hf : Integrable f (parameters m ψ κ)) :
    (∫ x, f x ∂parameters m ψ κ) =
      ∫ a, ψ a * ∫ s, κ s * ∫ u, m u * f (u,a,s) := by
  have := hm.finite
  have := hp.finite
  have := hk.finite
  rw [parameters,integral_prod_symm f hf,integral_prod _ hf.integral_prod_right,hp.integrate]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  simp only [hk.integrate,hm.integrate]

end Flows.Billiards3D.Front.Rotation
