module

public import ErgodicTheory.Suspension.ReturnVersion
public import Flows.Framework.NaturalExtension.TowerMeasure

/-! # The suspension as an extension of the given flow

Use exact representatives for the dynamics and the original roof for
the measure. The projection identity is simultaneous in all real times.
-/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework

/-- Changing the roof on a null set. Both the mean
return time and the restricted product measure remain unchanged. -/
theorem Tower.lift_congr {P : Type*} [MeasurableSpace P] {m : Measure P} {r u : P → ℝ}
    (h : r =ᵐ[m] u) : Tower.lift m r = Tower.lift m u := by
  have hr : Tower.region r =ᵐ[m.prod volume] Tower.region u := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h] with p hp
    change (p.2 ∈ Ico 0 (r p.1)) ↔ (p.2 ∈ Ico 0 (u p.1))
    rw [hp]
  have hw : (∫⁻ p, ENNReal.ofReal (r p) ∂m) = ∫⁻ p, ENNReal.ofReal (u p) ∂m :=
    lintegral_congr_ae (h.fun_comp ENNReal.ofReal)
  rw [Tower.lift, Tower.lift, Measure.restrict_congr_set hr, hw]

namespace NaturalExtension
open Past Tower
variable {ι X Y M : Type*} [MeasurableSpace ι] [MeasurableSpace X] [MetricSpace X]
    [MeasurableSpace Y] [MeasurableSpace M] {B : BranchData X Y ι} {q : ι → X → ℝ}
    {F : X → X} {A : ι → Set X} {ν : Measure X} {ζ : ℝ}
    {ψ : BorelFlow M} {b : X × Y → M} {π : (ℕ → ι) → Y}

/-- Suspension extension. The invertible model has
the given forward and backward returns almost everywhere. Its measure
projects to the phase measure and its flow intertwines with the given
flow at every time on a single set of full measure. -/
theorem suspension (E : NaturalExtension B q F A ν ζ)
    (ht : Measurable B.timeS) {c : ℝ} (hc : 0 < c) (hl : ∀ᵐ x ∂ν, c ≤ B.timeS x)
    (hb : Measurable b) (hp : Measurable π)
    (he : ∀ᵐ p ∂E.m, π (prepend (E.label p.1) p.2) = B.stable (E.label p.1) (π p.2))
    (hr : ∀ i x, x ∈ A i → ∀ y, ψ.act (B.timeS x) (b (x,y)) = b (F x,B.stable i y)) :
    let μ := lift E.m (fun p => B.timeS p.1)
    let pr := uncurry (orbit ψ b π)
    ∃ D : Suspension (X × (ℕ → ι)),
      D.R =ᵐ[E.m] forward F E.label ∧ D.R.symm =ᵐ[E.m] backward B ∧
      D.r =ᵐ[E.m] (fun p => B.timeS p.1) ∧ D.c = c ∧
      MeasurePreserving D.R E.m E.m ∧ lift E.m D.r = μ ∧
      (∀ t, MeasurePreserving (D.flow.act t) μ μ) ∧
      MeasurePreserving pr μ (E.phase ψ b π) ∧
      ∀ᵐ x ∂μ, ∀ t, pr (D.flow.act t x) = ψ.act t (pr x) := by
  intro μ pr
  have hm : MeasurePreserving Prod.fst E.m ν := ⟨measurable_fst,E.marginal⟩
  let _ : IsFiniteMeasure E.m := ⟨by rw [← Measure.snd_univ,E.mass]; exact ENNReal.one_lt_top⟩
  obtain ⟨D,hD,hf,hg,hroof,hc'⟩ := suspension_version E.preserves E.inverse_preserves
    E.left E.right (ht.comp measurable_fst) hc (hm.quasiMeasurePreserving.ae hl)
  have hu : lift E.m D.r = μ := lift_congr hroof
  refine ⟨D,hf,hg,hroof,hc',hD,hu,?_,⟨measurable_orbit ψ hb hp,rfl⟩,?_⟩
  · rw [← hu]
    exact D.preserves hD
  · rw [← hu]
    apply Suspension.intertwines (o := orbit ψ b π) hD (fun p t s => ψ.add t s _)
    filter_upwards [hf, hroof, hm.quasiMeasurePreserving.ae E.strip, he] with p h1 h2 h3 h4
    intro s
    rw [h1,h2]
    simp only [comp_apply,orbit,forward,h4,add_comm (B.timeS p.1) s,ψ.add,
      hr (E.label p.1) p.1 h3]

end NaturalExtension
end Flows.Framework
