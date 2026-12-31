module

public import ErgodicTheory.Spectral.EigenFuture
public import ErgodicTheory.Spectral.EigenCrossing
public import ErgodicTheory.Suspension.Roof
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Square integrability of the eigenfunction on the base -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
noncomputable section
variable {P : Type*} [MeasurableSpace P] {m : Measure P}
    {F : P × ℝ → ℂ} {r : P → ℝ} {Z : P → ℂ} {b c : ℝ}

/-- Square integral along the roof.
Undo the normalization of the tower measure before integrating
over the half-open interval above each base point. -/
theorem eigen_roof_square (hr : Measurable r)
    (h0 : (∫⁻ p, ENNReal.ofReal (r p) ∂m) ≠ 0)
    (hf : (∫⁻ p, ENNReal.ofReal (r p) ∂m) ≠ ⊤)
    (hi : MemLp F 2 (lift m r)) :
    Integrable (fun p => ∫ s in Ico 0 (r p), ‖F (p,s)‖ ^ 2) m := by
  have hu := hi.smul_measure hf
  rw [lift,smul_smul,ENNReal.mul_inv_cancel h0 hf,one_smul] at hu
  have hj := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hk := ((integrable_indicator_iff (measurable_region hr)).mpr hj).integral_prod_left
  refine hk.congr (Eventually.of_forall fun p => ?_)
  change (∫ s, (Ico 0 (r p)).indicator (fun t => ‖F (p,t)‖ ^ 2) s) = _
  exact integral_indicator measurableSet_Ico

/-- Square integrability of the vertical coefficient.
The exponential has modulus one. Dividing the height integral
by the uniform positive lower bound controls the square of the
coefficient at almost every base point. -/
theorem eigen_integrability (hr : Measurable r) (hc : 0 < c) (hl : ∀ᵐ p ∂m, c ≤ r p)
    (h0 : (∫⁻ p, ENNReal.ofReal (r p) ∂m) ≠ 0)
    (hf : (∫⁻ p, ENNReal.ofReal (r p) ∂m) ≠ ⊤)
    (hz : Measurable Z) (hi : MemLp F 2 (lift m r))
    (hv : ∀ᵐ p ∂m, ∀ᵐ s ∂volume.restrict (Ico 0 (r p)),
      F (p,s) = Complex.exp (↑(b*s)*Complex.I) * Z p) :
    MemLp Z 2 m := by
  apply (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mpr
  apply ((eigen_roof_square hr h0 hf hi).div_const c).mono_nonneg
    (hz.norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [hl,hv] with p hp he
  have hu : (fun s => ‖F (p,s)‖ ^ 2) =ᵐ[volume.restrict (Ico 0 (r p))]
      (fun _ => ‖Z p‖ ^ 2) := by
    filter_upwards [he] with s hs
    rw [hs,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  rw [integral_congr_ae hu,setIntegral_const,Measure.real,Real.volume_Ico,sub_zero,
    ENNReal.toReal_ofReal (hc.le.trans hp),smul_eq_mul,le_div_iff₀ hc,mul_comm]
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

/-- Square integrability on a factor.
A measurable representative on the target has the same square
integral as its composition with the measure preserving map. -/
theorem eigen_factor_memLp {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {μ : Measure A} {ν : Measure X} {π : A → X} {U : A → ℂ} {W : X → ℂ}
    (hp : MeasurePreserving π μ ν) (hi : MemLp U 2 μ)
    (hw : Measurable W) (he : U =ᵐ[μ] W ∘ π) :
    MemLp W 2 ν := by
  rw [← hp.map_eq]
  exact (memLp_map_measure_iff hw.aestronglyMeasurable hp.measurable.aemeasurable).mpr
    (hi.ae_eq he)

/-- Square integrable future coefficient.
Use the finite joint measure to apply the integral approximation
argument. Recover the square bound from the future marginal. -/
theorem NaturalExtension.eigen_future_memLp {X Y ι : Type*}
    [MetricSpace X] [MeasurableSpace X] [MeasurableSpace ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {T : X → X} {A : ι → Set X}
    {ν : Measure X} {ζ : ℝ} {phase : X → ℂ} {U : X × (ℕ → ι) → ℂ}
    (E : NaturalExtension B q T A ν ζ)
    (hp : Measurable phase) (hu : ∀ x, ‖phase x‖ = 1) (hi : MemLp U 2 E.m)
    (he : ∀ᵐ p ∂E.m, U (forward T E.label p) = phase p.1 * U p) :
    ∃ W : X → ℂ, Measurable W ∧ MemLp W 2 ν ∧ U =ᵐ[E.m] W ∘ Prod.fst := by
  let _ : IsFiniteMeasure E.m := ⟨by rw [← Measure.snd_univ,E.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨W,hw,_,hw'⟩ := E.eigen_future hp hu (hi.integrable (by norm_num)) he
  exact ⟨W,hw,eigen_factor_memLp ⟨measurable_fst,E.marginal⟩ hi hw hw',hw'⟩

end
end Flows.Framework
