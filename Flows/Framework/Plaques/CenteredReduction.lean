module

public import Flows.Framework.Plaques.CenteredComparison
public import Flows.Framework.Plaques.ReferenceProfile
public import Flows.Framework.Plaques.ReferenceDecay
public import Flows.Framework.Mixing.LandingReduction
public import Flows.Framework.Mixing.SinglePlaque

/-! # From centered decay to plaque decay and mixing -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
universe v
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    {α β R : ℝ}
namespace YoungStructure

/-- Centered decay input. This is the part of
Theorem 9.1 used for plaque decay. It suffices to have unit tests
and arbitrarily small positive index exponents at a fixed reference. -/
def CenteredDecay (T : YoungStructure ψ X Y ι) : Prop :=
  ∃ w : Profile X Y, w.Reference ∧ ∀ γ : ℝ, 0 < γ → γ < T.ζ/2 →
    ∀ ε : ℝ, 0 < ε → ∃ ξ Q C c : ℝ, 0 < ξ ∧ ξ ≤ ε ∧
      CenteredEstimate w ψ T.u T.ν γ ξ Q C c

/-- Reference bounds from centered decay.
Choose an index exponent at most one quarter of the regularity
exponent. Use one constant for the comparison and short shifts. -/
theorem CenteredDecay.reference (h : T.CenteredDecay) (ha : 0 < α)
    (ha' : α ≤ T.ζ/2) (hr : 2 ≤ R) :
    ∃ r P d, ReferenceBounds T r α R P d := by
  let _ := T.phase_borel
  obtain ⟨w,hw,hs⟩ := h
  obtain ⟨ξ,Q,C,c,hx,hx',he⟩ :=
    hs (α/2) (by positivity) (by linarith) (α/4) (by positivity)
  obtain ⟨A,hA,hu⟩ := he.comparison hw hx.le hx' ha (show 1 ≤ R by linarith)
    T.unstable_origin T.mass T.distortion.diameter
  obtain ⟨B,_,hv⟩ := he.short hw T.mass
  obtain ⟨P,hp⟩ := reference_profile (T := T) (α := α) (R := R) (w.output Q 0)
    (hA.trans_le (le_max_left A B)) he.rate (by
      intro u K hk g hg t _
      have := hk.constant
      exact (hu u K hk g hg t).trans (by gcongr; exact le_max_left _ _)) (by
      intro g hg t b ht hb hb'
      exact (hv g hg t b ht hb hb').trans (by gcongr; exact le_max_right _ _))
  exact ⟨_,P,c,hp⟩

namespace Realization
variable (V : T.Realization)

/-- Proposition 10.1 conditional on centered decay.
The exponential tail controls the delayed reference comparison. -/
theorem decay_of_centered (ht : T.ExponentialTail) (h : T.CenteredDecay)
    (ha : 0 < α) (ha' : α ≤ 1) (hr : 1 ≤ R) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure α R P d :=
  V.decay_of_reference ht (fun _ _ => h.reference) ha ha' hr

/-- Mixing from centered decay.
The plaque decay estimate at radius two gives both scalar cases. -/
theorem mixing_of_centered (ht : T.ExponentialTail) (h : T.CenteredDecay)
    (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      CorrelationRate ψ V.phaseMeasure ℝ α β P d ∧
      CorrelationRate ψ V.phaseMeasure ℂ α β (4*P) d :=
  V.mixing_of_plaque_rate ht (fun _ hx hx' => V.decay_of_centered ht h hx hx' (by norm_num))
    ha ha' hb hb'

/-- Landing from centered decay.
Use the regular plaque rate at every support radius. -/
theorem landing_of_centered (ht : T.ExponentialTail) (h : T.CenteredDecay)
    {σ : SignedMeasure M} :
    Lands.{v} T σ ↔ Equidistributes ψ V.phaseMeasure σ :=
  V.landing_of_plaque_rate ht (fun _ _ => V.decay_of_centered ht h)

/-- Individual plaques from centered decay.
Restrict the plaque estimate to tests with flow regularity
before removing the thickening in the time direction. -/
theorem single_plaque_of_centered (ht : T.ExponentialTail) (h : T.CenteredDecay)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
    ∀ (y : Y) (F : X → ℝ) (N : ℝ), 0 ≤ N → (∀ x, |F x| ≤ N) →
      (∀ x z, |F x - F z| ≤ N * dist x z ^ γ) →
      ∀ L g, FlowTest ψ L g → ∀ t : ℝ, 0 ≤ t →
        |(∫ x, F x * g (ψ.act t (T.u (x,y))) ∂T.ν) -
          (∫ x, F x ∂T.ν) * (∫ p, g p ∂V.phaseMeasure)| ≤ P * L * Real.exp (-d*t) * N := by
  apply single_plaque_of_decay hγ hγ'
  intro ξ hx hx'
  obtain ⟨P,d,hp,hd,he⟩ := V.decay_of_centered ht h hx hx' (show (1 : ℝ) ≤ 2 by norm_num)
  exact ⟨P,d,hp,hd,he.flow⟩

end Realization
end YoungStructure
end Flows.Framework
