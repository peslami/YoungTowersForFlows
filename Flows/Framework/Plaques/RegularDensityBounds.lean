module

public import Flows.Framework.Plaques.UnstableRegular

/-! # Applying the density representation to Hölder observables -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] {ψ : BorelFlow M} {K R α L : ℝ}
universe v
variable [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {σ : SignedMeasure M} {C A a c δ : ℝ}
variable {μ : Measure M} {P d q t : ℝ} {g : M → ℝ}
variable {B : Type v} [MeasurableSpace B] {m : Measure B} {U : ProfileFamily B X Y}
variable {f : M → ℝ} {β γ J : ℝ}
namespace YoungStructure.Realization
variable (V : T.Realization)

/-- Uniform representation for unstable
regular densities. The label measure and the exponential bound
are fixed before the density. The regularity bound on the
profiles is proportional to the bound for the initial density. -/
def UnstableRepresentations (V : T.Realization) (m : Measure B) (α C c J : ℝ) : Prop :=
  ∀ f K, 0 < K → V.UnstableRegular f K α →
    ∃ U : ProfileFamily B X Y,
      DensityRepresentation T V.phaseMeasure f U m (C*K) α 2 c J

/-- Uniform Hölder representations. The
exponent is positive and at most half the structural exponent. -/
theorem density_bounds (hb : 0 < β) (hb' : β ≤ 1)
    (h : V.UnstableRepresentations m (T.ζ*β/2) C c J) :
    0 < T.ζ*β/2 ∧ T.ζ*β/2 ≤ T.ζ/2 ∧
      DensityBounds T V.phaseMeasure B m β (T.ζ*β/2) (C*(4*T.C)) c J := by
  have hz := T.distortion.exponent
  refine ⟨by positivity,by gcongr; exact mul_le_of_le_one_right hz.le hb',?_⟩
  intro f K hk hf
  have hC := T.constant
  rw [mul_assoc C]
  exact h f _ (by positivity) (V.unstable_of_holder hf hb hb')

/-- Mixing via unstable regularity. The two
Section 10 inputs now suffice without a separate representation
hypothesis for Hölder functions. -/
theorem mixing_of_regular [IsFiniteMeasure m]
    (hp : ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure α 2 P d)
    (hr : ∀ ξ : ℝ, 0 < ξ → ξ ≤ T.ζ/2 →
      ∃ C c J : ℝ, 0 < C ∧ 0 < c ∧ 0 < J ∧ V.UnstableRepresentations m ξ C c J)
    (ha : 0 < α) (ha' : α ≤ 1) (hb : 0 < β) (hb' : β ≤ 1) :
    ∃ P d : ℝ, 0 < P ∧ 0 < d ∧
      CorrelationRate ψ V.phaseMeasure ℝ α β P d ∧
      CorrelationRate ψ V.phaseMeasure ℂ α β (4*P) d := by
  refine mixing_of_plaques (m := m) V hp ?_ ha ha' hb hb'
  intro γ hg hg'
  have hz := T.distortion.exponent
  have hs : T.ζ*γ/2 ≤ T.ζ/2 := by gcongr; exact mul_le_of_le_one_right hz.le hg'
  obtain ⟨C,c,J,hC,hc,hJ,h⟩ := hr _ (by positivity) hs
  obtain ⟨hx,_,hd⟩ := V.density_bounds hg hg' h
  have := T.constant
  exact ⟨_,_,_,_,hx,by linarith [T.exponent],by positivity,hc,hJ,hd⟩

end YoungStructure.Realization
end Flows.Framework
