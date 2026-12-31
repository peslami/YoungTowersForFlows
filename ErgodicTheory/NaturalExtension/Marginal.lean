module

public import ErgodicTheory.NaturalExtension.NormalizeDensity
public import ErgodicTheory.NaturalExtension.Return

/-! # Density relative to the two marginal measures

The average over futures changes the reference measure on pasts into
the second marginal. Dividing by it therefore gives the conditional
density at each future, including futures in exceptional strips.
-/

@[expose] public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace Flows.Framework.Past
variable {ι X Y : Type*} [MeasurableSpace X] [MetricSpace X] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Countable ι] [Nonempty ι]
    {B : BranchData X Y ι} {q : ι → X → ℝ} {F : X → X} {A : ι → Set X}
    {ν : Measure X} [IsFiniteMeasure ν] {K : X → Measure (ℕ → ι)} {lam ζ C : ℝ}

/-- Stable marginal. Integrate the reference density
over all futures before restricting to a measurable set of pasts. -/
theorem CylinderMass.marginal (h : CylinderMass B q K) (g : StripLaw B q F A ν)
    (d : Distortion B q lam ζ C) (z : X) :
    (ν ⊗ₘ h.kernel g).snd = (K z).withDensity (average B q ν z) := by
  let _ : IsFiniteMeasure (K z) := ⟨by rw [h.mass]; exact ENNReal.one_lt_top⟩
  refine Measure.ext fun T ht => ?_
  rw [Measure.snd_apply ht, show Prod.snd ⁻¹' T = (univ : Set X) ×ˢ T by ext; simp,
    Measure.compProd_apply_prod MeasurableSet.univ ht, Measure.restrict_univ,
    withDensity_apply _ ht]
  calc
    _ = ∫⁻ x, ∫⁻ u in T, ENNReal.ofReal (ratio B q z x u) ∂K z ∂ν :=
      lintegral_congr fun x =>
        (congrArg (fun μ : Measure (ℕ → ι) => μ T)
          (h.relative d g.inverse g.measurable z x)).trans (withDensity_apply _ ht)
    _ = _ := lintegral_lintegral_swap (f := fun x u => ENNReal.ofReal (ratio B q z x u))
      (d.ratio_measurable g.inverse g.measurable z).ennreal_ofReal.aemeasurable

/-- Conditional measure. The reference density factors
pointwise through the stable marginal. -/
theorem CylinderMass.conditional (h : CylinderMass B q K) (g : StripLaw B q F A ν)
    (d : Distortion B q lam ζ C) (hν : ν univ = 1) (z x : X) :
    K x = (ν ⊗ₘ h.kernel g).snd.withDensity
      (fun u => ENNReal.ofReal (density B q ν z x u)) := by
  have hd : Measurable fun u => ENNReal.ofReal (density B q ν z x u) :=
    ((d.density_measurable ν g.inverse g.measurable z).comp
      ((measurable_const (a := x)).prodMk measurable_id)).ennreal_ofReal
  rw [h.marginal g d z, h.relative d g.inverse g.measurable z x]
  refine Measure.ext fun T ht => ?_
  rw [withDensity_apply _ ht, withDensity_apply _ ht,
    setLIntegral_withDensity_eq_setLIntegral_mul (K z)
      (d.average_measurable ν g.inverse g.measurable z) hd ht]
  refine lintegral_congr fun u => ?_
  have h0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le (d.average_bounds hν z u).1
  rw [Pi.mul_apply, d.density_eq hν, mul_comm, ENNReal.div_mul_cancel h0.ne'
    (d.average_finite hν z u).1]

/-- Integral in the past. Evaluate the conditional
measure on the entire space of pasts. -/
theorem CylinderMass.density_past (h : CylinderMass B q K) (g : StripLaw B q F A ν)
    (d : Distortion B q lam ζ C) (hν : ν univ = 1) (z x : X) :
    (∫⁻ u, ENNReal.ofReal (density B q ν z x u) ∂(ν ⊗ₘ h.kernel g).snd) = 1 := by
  have e := h.mass x
  rw [h.conditional g d hν z x, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at e
  exact e

/-- Joint measure. The rectangle identity follows by
integrating the conditional measures over the prescribed futures. -/
theorem CylinderMass.joint (h : CylinderMass B q K) (g : StripLaw B q F A ν)
    (d : Distortion B q lam ζ C) (hν : ν univ = 1) (z : X) :
    ν ⊗ₘ h.kernel g = (ν.prod (ν ⊗ₘ h.kernel g).snd).withDensity
      (fun p => ENNReal.ofReal (Function.uncurry (density B q ν z) p)) := by
  refine Measure.ext_prod fun {S T} hs ht => ?_
  rw [Measure.compProd_apply_prod hs ht, withDensity_apply _ (hs.prod ht),
    setLIntegral_prod _ (d.density_measurable ν g.inverse g.measurable z).ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun x =>
    (congrArg (fun μ : Measure (ℕ → ι) => μ T)
      (h.conditional g d hν z x)).trans (withDensity_apply _ ht)

end Flows.Framework.Past
