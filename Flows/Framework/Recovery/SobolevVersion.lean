module

public import Flows.Framework.Recovery.MeanAssembly

/-! # Jointly measurable representatives of Sobolev families -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework
noncomputable section
variable {f g : ℝ → ℝ} {a b d K L c : ℝ}
open Function
open scoped Topology
variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} {F : Z → ℝ → ℝ}
namespace SobolevLine

/-- Continuity of the chosen representative.
Use absolute continuity on an interval containing the point in its interior. -/
theorem continuous_value (h : SobolevLine f) : Continuous h.value := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  apply (h.local_ac (s-1) (s+1)).continuousOn.continuousAt
  rw [uIcc_of_le (by linarith : s-1 ≤ s+1)]
  exact Icc_mem_nhds (by linarith) (by linarith)

/-- Right increments.
Evaluate a derivative along the positive reciprocal integers. -/
theorem slope_limit {s v : ℝ} (h : HasDerivAt f v s) :
    Tendsto (fun n : ℕ => (n : ℝ) * (f (s+(n : ℝ)⁻¹) - f s)) atTop (𝓝 v) := by
  have he : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) :=
    (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).mono_right
      (nhdsGT_le_nhdsNE 0)
  simpa only [comp_def,inv_inv,smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp h).comp he

/-- Reconstruction at every height.
Local averages of any representative recover the continuous value. -/
theorem average_limit (h : SobolevLine f) (s : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ v in Ioc 0 (n : ℝ)⁻¹, f (s+v)) atTop (𝓝 (h.value s)) := by
  have hc := h.continuous_value
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable s s)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter (hc.continuousAt (x := s))
  refine (slope_limit hd).congr (fun n => ?_)
  rw [intervalIntegral.integral_same,sub_zero,← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_add_left,add_zero]
  exact congrArg ((n : ℝ) * ·) (intervalIntegral.integral_congr_ae
    (h.agrees.symm.mono fun _ he _ => he))

/-- Joint measurability of continuous values.
The averaging intervals are independent of the parameter and height. -/
theorem measurable_value (hm : Measurable (uncurry F)) (h : ∀ z, SobolevLine (F z)) :
    Measurable (uncurry (fun z => (h z).value)) := by
  have hw : Measurable (fun p : (Z × ℝ) × ℝ => F p.1.1 (p.1.2+p.2)) :=
    hm.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).add measurable_snd))
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun p : Z × ℝ =>
    (n : ℝ) * ∫ v in Ioc 0 (n : ℝ)⁻¹, F p.1 (p.2+v))
    (fun n => measurable_const.mul hw.stronglyMeasurable.integral_prod_right'.measurable) ?_
  exact tendsto_pi_nhds.mpr fun p => (h p.1).average_limit p.2

/-- Measurable slope representative.
Use the upper limit of the countable sequence of right slopes.
Its values at exceptional heights have no role in integration. -/
def slopeVersion (f : ℝ → ℝ) (s : ℝ) :=
  limsup (fun n : ℕ => (n : ℝ)*(f (s+(n : ℝ)⁻¹) - f s)) atTop

/-- Jointly measurable slopes.
Take the upper limit only after forming measurable differences. -/
theorem measurable_slope (hm : Measurable (uncurry F)) :
    Measurable (uncurry (fun z => slopeVersion (F z))) := by
  apply Measurable.limsup (f := fun n : ℕ => fun p : Z × ℝ =>
    (n : ℝ)*(F p.1 (p.2+(n : ℝ)⁻¹) - F p.1 p.2))
  exact fun n => measurable_const.mul
    ((hm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hm)

/-- Agreement with the derivative.
For each parameter separately the right slopes converge at almost every height. -/
theorem slope_agrees (h : SobolevLine f) :
    slopeVersion h.value =ᵐ[volume] deriv h.value :=
  h.differentiable_ae.mono fun _ hs => (slope_limit hs.hasDerivAt).limsup_eq

end SobolevLine
end
end Flows.Framework
