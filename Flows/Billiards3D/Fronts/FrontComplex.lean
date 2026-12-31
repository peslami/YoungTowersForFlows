import Flows.Billiards3D.Fronts.FrontScalar

/-! # Complex weights and observations -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {h : T.FiniteHorizon} {P : Params} {ℓ : StdPair}
    {K A c α N L : ℝ}

/-- Complex observables.
The decay exponent is unchanged. -/
theorem FrontRate.complex (hr : FrontRate h P ℝ K α A c) (ha : 0 < α) :
    FrontRate h P ℂ K α (4*A) c := by
  intro ℓ hs hl f N hf g L hg t ht
  obtain ⟨F,hF,he,h₁,hi⟩ := hs.extend_weight hf
  let _ : IsFiniteMeasure (vol h) := ⟨(vol_unit h).trans_lt ENNReal.one_lt_top⟩
  have hm : Measurable (fun x => g (observeAt h t x)) :=
    (hg.continuous ha).measurable.comp (((flow h).time t).comp (project_meas h))
  have hu : Integrable (fun x => ‖F x‖ * ‖g (observeAt h t x)‖) ℓ.meas :=
    hi.norm.mul_bdd hm.norm.aestronglyMeasurable (.of_forall fun x => by
      rw [norm_norm]; exact hg.bound _)
  have he' : (fun x => F x * g (observeAt h t x)) =ᵐ[ℓ.meas]
      fun x => f x * g (observeAt h t x) := he.mono fun x hx => congrArg (· * g (observeAt h t x)) hx
  rw [← integral_congr_ae he',← integral_congr_ae he]
  obtain ⟨r,i⟩ := bilinear_parts hF hm hu
  obtain ⟨fr,fi⟩ := integral_parts hi
  obtain ⟨gr,gi⟩ := integral_parts (μ := vol h) (hg.integrable ha)
  obtain ⟨hfr,hfi⟩ := h₁.components
  obtain ⟨hgr,hgi⟩ := hg.components
  refine (bilinear_bound (K := A*(1+ℓ.bdry)*exp (-c*t)*N*L) r i ?_ ?_ ?_ ?_).trans_eq (by ring)
  · rw [fr,gr]
    simpa only [Real.norm_eq_abs] using hr ℓ hs hl (fun x => (F x).re) N hfr _ L hgr t ht
  · rw [fi,gi]
    simpa only [Real.norm_eq_abs] using hr ℓ hs hl (fun x => (F x).im) N hfi _ L hgi t ht
  · rw [fr,gi]
    simpa only [Real.norm_eq_abs] using hr ℓ hs hl (fun x => (F x).re) N hfr _ L hgi t ht
  · rw [fi,gr]
    simpa only [Real.norm_eq_abs] using hr ℓ hs hl (fun x => (F x).im) N hfi _ L hgr t ht

end Flows.Billiards3D.Front
