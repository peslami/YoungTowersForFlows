module

public import Flows.Framework.Eigenfunctions.EigenVariation
public import Flows.Framework.Plaques.UnstableRegular

/-! # Approximation by functions of the past -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Topology
open scoped NNReal
variable {b : ℝ} {W g : X → ℂ} {K : ℝ≥0}

/-- Approximation at a reference future.
Use the same inverse depth and reference future for every past. -/
def pastApprox (b : ℝ) (g : X → ℂ) (n : ℕ) (z : X) (y : ℕ → ι) : ℂ :=
  Complex.exp (↑(b*elapsed tail V.previousTime n y)*Complex.I) *
    V.correctedEigen b g ((backward T.B)^[n] (z,y))

/-- Integrability on the past.
Both phases have modulus one and the past marginal has mass one. -/
theorem pastApprox_integrable (b : ℝ) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ K)
    (n : ℕ) (z : X) : Integrable (V.pastApprox b g n z) V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  have ht := measurable_elapsed measurable_tail V.measurable_previousTime n
  have hm : Measurable (V.pastApprox b g n z) :=
    (((measurable_const.mul ht).complex_ofReal.mul measurable_const).cexp).mul
      ((V.measurable_correctedEigen b hg).comp
        ((V.E.inverse_preserves.iterate n).measurable.comp (measurable_const.prodMk measurable_id)))
  apply (integrable_const (K : ℝ)).mono' hm.aestronglyMeasurable
  refine .of_forall fun y => ?_
  rw [pastApprox,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,V.norm_correctedEigen]
  exact hb _

/-- Pointwise comparison.
Separate the error of approximating the future coefficient
from the error of changing the future at the earlier return. -/
theorem pastApprox_bound
    (he : ∀ᵐ x ∂T.ν, W (T.F x) = Complex.exp (↑(b*T.B.timeS x)*Complex.I) * W x)
    (n : ℕ) (z : X) {δ : ℝ}
    (hd : ∀ x : X, ∀ y : ℕ → ι,
      ‖V.correctedEigen b g ((backward T.B)^[n] (x,y)) -
        V.correctedEigen b g ((backward T.B)^[n] (z,y))‖ ≤ δ) :
    ∀ᵐ p ∂V.E.m, ‖V.correctedEigen b W p - V.pastApprox b g n z p.2‖ ≤
      ‖(W-g) ((backward T.B)^[n] p).1‖ + δ := by
  filter_upwards [V.eigen_backward he n] with p hp
  rw [hp,pastApprox,← mul_sub,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V.correctedEigen b g ((backward T.B)^[n] p)) _).trans
  refine add_le_add ?_ (hd p.1 p.2)
  rw [correctedEigen,correctedEigen,← mul_sub,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact le_rfl

end
end Flows.Framework.YoungStructure.Realization
