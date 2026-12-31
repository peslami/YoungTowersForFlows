module

public import Flows.Framework.Mixing.MixingReduction

/-! # Constant density in the plaque representation -/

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

/-- Invariant mean. At density one the left
side of the representation is independent of observation time.
The same finite label measure thus works in the landing converse. -/
theorem DensityBounds.invariant (V : T.Realization)
    (h : DensityBounds T V.phaseMeasure B m β α C c J) (hc : 0 < c) :
    ∃ U : ProfileFamily B X Y, Represents T V.phaseMeasure U m (C*1) α 2 c := by
  let _ := T.phase_borel
  have h₁ : HolderControl (fun _ : M => (1 : ℝ)) β 1 := by
    refine ⟨zero_le_one,fun _ => by simp,fun x z => ?_⟩
    rw [sub_self,norm_zero,one_mul]
    exact Real.rpow_nonneg dist_nonneg _
  obtain ⟨U,hU⟩ := h _ _ one_pos h₁
  refine ⟨U,hU.regular,hc,hU.finite,?_⟩
  intro L g hg t ht
  rw [hU.identity L g hg.holder t ht]
  simp only [one_mul]
  have hp := V.phase_invariant.2 t
  exact (integral_map hp.measurable.aemeasurable hg.measurable.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])

/-- Landing with the same density input as
mixing. It suffices to represent densities for a single
positive Hölder exponent to recover the invariant mean. -/
theorem landing_of_density_bounds (V : T.Realization)
    (h : DensityBounds T V.phaseMeasure B m β α C c J) (hc : 0 < c)
    (hp : ∀ α R : ℝ, 0 < α → α ≤ 1 → 1 ≤ R →
      ∃ P d : ℝ, 0 < P ∧ 0 < d ∧ LipschitzPlaqueRate T V.phaseMeasure α R P d) :
    Lands.{v} T σ ↔ Equidistributes ψ V.phaseMeasure σ := by
  obtain ⟨U,hU⟩ := h.invariant V hc
  apply landing_iff V _ hU
  intro ξ R hx hx' hr
  obtain ⟨P,d,hP,hd,hd'⟩ := hp ξ R hx hx' hr
  exact ⟨P,d,hP,hd,hd'.flow⟩

end Flows.Framework
