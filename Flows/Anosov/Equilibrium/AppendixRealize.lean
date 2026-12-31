module

public import Flows.Anosov.Equilibrium.AppendixPatchProduct

/-! # An invariant measure with prescribed arclength factors -/

@[expose] public section
open Filter Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Equilibrium
open Scales Flow Relative Visits Transverse LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {P α K : ℝ} {U V : Passage.Box A}

namespace ProductFamilies
variable [MeasurableSpace M] [BorelSpace M] (H : ProductFamilies A φ P)

omit [MeasurableSpace M] [BorelSpace M] in
/-- Restriction of label coordinates.
The pullback on a smaller interval equals the restricted pullback. -/
theorem smaller_labels {I J : Set ℝ} (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hs : I ⊆ J) {p : ℝ → ℝ} (hp : ContinuousOn p J) (hk : InjOn p J) (ν : Measure ℝ) :
    (projected p J ν).restrict I = projected p I ν := by
  ext S hS
  rw [Measure.restrict_apply hS,projected_on hj hp hk ν (hS.inter hi)
    (inter_subset_right.trans hs),projected,Measure.map_apply measurable_subtype_coe hS,
    ((hp.mono hs).measurableEmbedding hi (hk.mono hs)).comap_apply,image_domRestrict]

variable {H} {Λ : Measure M}

/-- One normalization in every sufficiently small box.
Choose the reference patch before the smaller intervals. Its two complete
lines can be restricted without changing arclength or either covering measure. -/
theorem Agrees.lifts (h : H.Agrees Λ) {c : ℝ} (hc : 0 < c) :
    LiftFormula (ENNReal.ofReal c • Λ) H.F H.G := by
  refine ⟨c,hc,?_⟩
  intro b _ _
  by_cases he : ∃ V : Passage.Box A, V.b = b
  · obtain ⟨V,hV⟩ := he
    refine ⟨2*V.r,by linarith [V.pos],?_⟩
    intro U hU hr
    have hb := hU.trans hV.symm
    have hi : labels U ⊆ interior (labels V) :=
      (closedBall_subset_ball hr).trans ball_subset_interior_closedBall
    have hj := hi.trans interior_subset
    let D := (H.axes V).D
    let E := (H.axes V).E
    obtain ⟨ho,_,_⟩ := same_origins hb
    refine ⟨D.D,E.D,D.p,E.p,D.line,E.line,D.cont.mono hj,E.cont.mono hj,
      fun x hx => by rw [ho]; exact D.eq x (hj hx),
      fun y hy => by rw [ho]; exact E.eq y (hj hy),?_⟩
    have hm := h.product hc hb hi
    unfold first second LiftedArc.mass at hm
    rwa [smaller_labels (I := labels U) (J := labels V) measurableSet_closedBall measurableSet_closedBall
        hj D.cont D.inj,
      smaller_labels (I := labels U) (J := labels V) measurableSet_closedBall measurableSet_closedBall
        hj E.cont E.inj] at hm
  exact ⟨1,one_pos,fun U hU _ => (he ⟨U,hU⟩).elim⟩

/-- Realization by an invariant measure.
Normalize the glued measure by its positive finite total mass. -/
theorem realize (H : ProductFamilies A φ P) :
    ∃ μ : Measure M, A.Invariant μ ∧ LiftFormula μ H.F H.G := by
  obtain ⟨Λ,hΛ,hh⟩ := H.glue
  have h : H.Agrees Λ := hh
  have hp := h.positive.ne'
  have hn := measure_ne_top Λ univ
  let c := (Λ univ).toReal⁻¹
  have hc : 0 < c := inv_pos.mpr (ENNReal.toReal_pos hp hn)
  refine ⟨_,⟨?_,fun t => ?_⟩,h.lifts hc⟩
  · rw [smul_apply,smul_eq_mul,show ENNReal.ofReal c = (Λ univ)⁻¹ by
      rw [show c = (Λ univ).toReal⁻¹ from rfl,← ENNReal.toReal_inv,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp)],ENNReal.inv_mul_cancel hp hn]
  exact (h.preserves t).smul_measure _

end ProductFamilies
end Flows.Anosov.Equilibrium
