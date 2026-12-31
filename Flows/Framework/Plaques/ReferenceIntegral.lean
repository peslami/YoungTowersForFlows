module

public import Flows.Framework.Plaques.ReferenceShift

/-! # Comparing the reference observation to the invariant mean -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    {u : Profile X Y} {g : M → ℝ} {r : (M → ℝ) → ℝ → ℝ}
    {K R α L β C P d c q t s J : ℝ}
variable (V : T.Realization) {B : Type*} [MeasurableSpace B]
    {U : ProfileFamily B X Y} {m : Measure B}

/-- Integrated comparison.
The represented density is constant one. Invariance identifies
its delayed observation with the mean at every nonnegative time. -/
theorem ReferenceBounds.integrate [IsFiniteMeasure m] (h : ReferenceBounds T r α R P d)
    (D : DensityRepresentation T V.phaseMeasure (fun _ => 1) U m K α 2 c J)
    (hk : 0 < K) (hr : 2 ≤ R) (hc : 0 < c) (hq : 0 < q) (hd : q ≤ d) (hj : q ≤ c/2)
    (hg : HolderControl g 1 L) (ht : 0 ≤ t) :
    |(∫ x, g x ∂V.phaseMeasure) - r g t| ≤
      ((1+2*R)*(1+P)+P)*K*L*(1+2/c)*Real.exp (-q*t)*J := by
  let _ := T.phase_borel
  have hm := (hg.continuous one_pos).measurable
  have hp := V.phase_invariant.2 t
  have he : (∫ b, U.delayed ψ T.u T.ν t g b ∂m) = ∫ x, g x ∂V.phaseMeasure := by
    rw [D.identity L g hg t ht]
    simp only [one_mul]
    exact (integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
      (by rw [hp.map_eq])
  have h₁ : (∫ b, (U.profile b).mass T.ν ∂m) = 1 := by
    rw [D.mass]
    simp [Measure.real,V.phase_invariant.1]
  have hi := (U.integrable_delayed (m := m) ψ T.unstable_origin T.mass t hm
    (fun x => (show |g x| ≤ L by simpa using hg.bound x)) D.regular).1
  have hu : Integrable (fun b => (U.profile b).mass T.ν) m := by
    apply (U.integrable_delayed ψ T.unstable_origin T.mass t measurable_const
      (FlowTest.one ψ).bound D.regular).1.congr
    exact Eventually.of_forall fun b => by simp [ProfileFamily.delayed,Profile.observe,Profile.mass]
  let A := ((1+2*R)*(1+P)+P)*K*L
  have hl := hg.nonneg
  have hP := h.constant
  have hR : 0 < R := by linarith
  have ha : 0 ≤ A := by unfold A; positivity
  let E := A*(1+2/c)*Real.exp (-q*t)
  have hE : 0 ≤ E := by unfold E; positivity
  have hw : (∫ b, (U.profile b).mass T.ν * r g t ∂m) = r g t := by
    rw [integral_mul_const,h₁,one_mul]
  rw [← he,← hw,← integral_sub hi (hu.mul_const _),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hi.sub (hu.mul_const _)).norm (D.finite.const_mul E) ?_).trans ?_
  · intro b
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    have hb := D.regular b
    have hv := hb.weaken T.distortion.diameter hb.exponent.1 le_rfl hr
    refine (h.delayed hv hg ht (U.nonneg b) hq hd).trans ?_
    simpa only [E,A,mul_assoc] using
      mul_le_mul_of_nonneg_left (absorb_delay hc hj (U.nonneg b) t) ha
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left D.delay hE

end Flows.Framework
