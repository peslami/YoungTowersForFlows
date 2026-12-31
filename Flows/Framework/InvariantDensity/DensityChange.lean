module

public import Flows.Framework.InvariantDensity.TransferFixed

/-! # Reweighting the reference measure

A positive regular density preserves null sets and integrability.
The adjusted branch weight compares the density at the departure
and arrival coordinates.
-/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
open Past Tower
variable {X Y ι : Type*}
open Topology
variable [MeasurableSpace X] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {μ : Measure X}
variable [MetricSpace X] {lam ζ C D : ℝ} {f : X → ℝ}

/-- Density adjustment. Use the original
reference measure and every original inverse branch. -/
noncomputable def adjustedMeasure (μ : Measure X) (h : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (h x)

/-- Adjusted branch weights. The density
at the departure appears in the numerator. -/
noncomputable def adjustedWeight (B : BranchData X Y ι) (q : ι → X → ℝ)
    (h : X → ℝ) (i : ι) (x : X) : ℝ := q i x * h (B.inverse i x) / h x

namespace RegularDensity
variable {h : X → ℝ} (v : RegularDensity μ h ζ D)
include v

/-- Mass after reweighting. No additional
normalizing factor is required. -/
theorem adjusted_mass : adjustedMeasure μ h univ = 1 := by
  rw [adjustedMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,v.mass]

/-- Equivalence of measures. The density has no
zeros, so even the reverse absolute continuity holds. -/
theorem equivalent : μ ≪ adjustedMeasure μ h := by
  intro s hs
  have he := (ae_withDensity_iff v.measurable.ennreal_ofReal).mp
    (measure_eq_zero_iff_ae_notMem.mp hs)
  exact measure_eq_zero_iff_ae_notMem.mpr
    (he.mono fun x hx => hx (ENNReal.ofReal_pos.mpr (v.pos x)).ne')

/-- Integrability after reweighting. The same
estimate applies to the stable time and its exponential. -/
theorem adjusted_integrable (hd : ∀ x y : X, dist x y ≤ 1) (hz : 0 < ζ)
    (hD : 0 ≤ D) (hm : μ univ = 1) (hi : Integrable f μ) :
    Integrable f (adjustedMeasure μ h) := by
  apply (hi.smul_measure (c := ENNReal.ofReal (Real.exp D)) ENNReal.ofReal_ne_top).mono_measure
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun x =>
    ENNReal.ofReal_le_ofReal (v.bounds hd hz hD hm v.mass x).2)

end RegularDensity
namespace ReferenceLaw
variable {h : X → ℝ} (g : ReferenceLaw B q F A μ) (v : RegularDensity μ h ζ D)
include g v

/-- Measurable adjusted weights. The density and
its composition with each inverse branch are measurable. -/
theorem adjusted_measurable (i : ι) : Measurable (adjustedWeight B q h i) :=
  ((g.measurable i).mul (v.measurable.comp (g.inverse i))).div v.measurable

/-- Weighted change of variables. Multiplication
by the density at the arrival cancels the denominator. -/
theorem adjusted_change (hp : ∀ i x, 0 < q i x) (i : ι) (u : X → ℝ≥0∞)
    (hu : Measurable u) :
    (∫⁻ x in A i, u x ∂adjustedMeasure μ h) =
      ∫⁻ x, ENNReal.ofReal (adjustedWeight B q h i x) * u (B.inverse i x)
        ∂adjustedMeasure μ h := by
  have hm : Measurable (fun x => ENNReal.ofReal (adjustedWeight B q h i x) *
      u (B.inverse i x)) :=
    (g.adjusted_measurable v i).ennreal_ofReal.mul (hu.comp (g.inverse i))
  rw [adjustedMeasure,restrict_withDensity (g.sets i),
    lintegral_withDensity_eq_lintegral_mul _ v.measurable.ennreal_ofReal hu,
    lintegral_withDensity_eq_lintegral_mul _ v.measurable.ennreal_ofReal hm,
    g.change i _ (v.measurable.ennreal_ofReal.mul hu)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply]
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (hp i x).le,
    ← ENNReal.ofReal_mul (v.pos x).le,adjustedWeight,mul_div_cancel₀ _ (v.pos x).ne']

end ReferenceLaw
end Flows.Framework
