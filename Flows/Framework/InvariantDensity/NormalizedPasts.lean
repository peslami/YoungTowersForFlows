module

public import Flows.Framework.InvariantDensity.InvariantDensity
public import Flows.Framework.Towers.YoungExtension

/-! # Symbolic pasts after normalization

The cylinder equations use the normalized weights. The original
weights need not sum to one, so the symbolic limit condition is
tested on the extension constructed after the change of density.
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
namespace ReferenceLaw
variable [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [TopologicalSpace.SeparableSpace X] [μ.IsOpenPosMeasure]
variable (g : ReferenceLaw B q F A μ) (d : Past.Distortion B q lam ζ C)
include g d

/-- For Remark 2.3. Normalized symbolic marginal. The invariant
strip law gives a natural extension. Its past marginal does not
depend on the realization used to test the coding condition. -/
theorem normalized_extension :
    ∃ h : X → ℝ, RegularDensity μ h ζ (distortionBound lam ζ C) ∧ transfer B q h = h ∧
      StripLaw B (adjustedWeight B q h) F A (adjustedMeasure μ h) ∧
      ∃ E : NaturalExtension B (adjustedWeight B q h) F A (adjustedMeasure μ h) ζ,
        ∀ G : NaturalExtension B (adjustedWeight B q h) F A (adjustedMeasure μ h) ζ,
          G.m.snd = E.m.snd := by
  obtain ⟨h,v,he,hm,hs,_,_,a,b,_,_⟩ := g.normalize d
  let _ := g.alphabet
  let _ : IsFiniteMeasure (adjustedMeasure μ h) := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  obtain ⟨E⟩ := a.exists_naturalExtension b hm
  exact ⟨h,v,he,a,E,fun G => congrArg Measure.snd (G.unique_measure E)⟩

/-- For Remark 2.3. Complete past coordinate. For a complete
stable space the limit condition holds for every sequence, hence
for each normalized past marginal. -/
theorem normalized_complete [MetricSpace Y] [CompleteSpace Y]
    (s : StableContraction B lam) :
    ∃ h : X → ℝ, RegularDensity μ h ζ (distortionBound lam ζ C) ∧ transfer B q h = h ∧
      StripLaw B (adjustedWeight B q h) F A (adjustedMeasure μ h) ∧
      Nonempty (NaturalExtension B (adjustedWeight B q h) F A (adjustedMeasure μ h) ζ) ∧
      ∀ E : NaturalExtension B (adjustedWeight B q h) F A (adjustedMeasure μ h) ζ,
        ∀ᵐ u ∂E.m.snd, ∀ y, ∃ z, Tendsto (fun n => B.prefix (pastWord u n) y) atTop (𝓝 z) := by
  obtain ⟨h,v,he,a,E,_⟩ := g.normalized_extension d
  exact ⟨h,v,he,a,⟨E⟩,fun _ => Eventually.of_forall s.complete⟩

end ReferenceLaw
end Flows.Framework
