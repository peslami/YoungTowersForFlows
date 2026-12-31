module

public import Flows.Anosov.Equilibrium.AppendixPatchShift

/-! # Positive mass in every smaller chart -/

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
/-- Both center measures charge every nondegenerate interval.
Apply the uniform projection estimates to the two arclength lifts. -/
theorem center_bounds (U : Passage.Box A) :
    IntervalBounds (H.first U) (labels U) ∧ IntervalBounds (H.second U) (labels U) := by
  obtain ⟨_,_,hα,hφ⟩ := H.regular
  let D := (H.axes U).D
  let E := (H.axes U).E
  obtain ⟨_,_,hl⟩ := D.line.first_chart D.cont D.eq
  obtain ⟨_,_,hm⟩ := second_chart E.line E.cont E.eq
  have hd : D.D ∈ H.F.C := H.forward.symm ▸ D.line
  have he : E.D ∈ H.G.C := H.reverse.symm ▸ E.line
  exact ⟨(H.F.mass.projection hφ hα H.F.hr H.F.translated H.F.hτ hd
    (D.line.arc H.F.ha) hl).2.1,
    (H.G.mass.projection hφ hα H.G.hr H.G.translated H.G.hτ he
      (E.line.arc H.G.ha) hm).2.1⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- Positive transverse mass.
The density is strictly positive throughout the square. -/
theorem transverse_positive (U : Passage.Box A) :
    let I := ball (0:ℝ) U.r
    0 < H.transverse U (I ×ˢ I) := by
  intro I
  have hi : I ⊆ labels U :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))
  have ho : OrdConnected I := convex_iff_ordConnected.mp (convex_ball _ _)
  have hn : (interior I).Nonempty := ⟨0,mem_interior_iff_mem_nhds.mpr (ball_mem_nhds _ U.pos)⟩
  have hp (ν : Measure ℝ) (h : IntervalBounds ν (labels U)) : ν I ≠ 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,k⟩ := h
    exact (ENNReal.toReal_pos_iff.mp (k I I ho ho Subset.rfl hi hn).1).1.ne'
  apply pos_iff_ne_zero.mpr
  rw [transverse,Ne,withDensity_apply_eq_zero (H.weight_meas U)]
  have he : I ×ˢ I ⊆ {z | boxWeight U φ P z ≠ 0} := by
    intro z hz
    change boxWeight U φ P z ≠ 0
    rw [boxWeight,indicator_of_mem (prod_mono hi hi hz)]
    exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  rw [inter_eq_self_of_subset_right he,Measure.prod_prod]
  exact mul_ne_zero (hp _ (H.center_bounds U).1) (hp _ (H.center_bounds U).2)

variable {H} {Λ : Measure M}

/-- Agreement in coordinates.
No boundary labels are needed to evaluate sets above the open square. -/
theorem Agrees.source (h : H.Agrees Λ) {S : Set Coordinates} (hs : MeasurableSet S)
    (ht : S ⊆ U.b.target) (hl : MapsTo Prod.fst S (interior (labels U) ×ˢ interior (labels U))) :
    Λ (U.b.symm '' S) = H.coordinates U S := by
  have hi : U.b.symm '' S ⊆ patch U := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨U.b.map_target (ht hz),?_⟩
    change (U.b (U.b.symm z)).1 ∈ interior (labels U) ×ˢ interior (labels U)
    rw [U.b.right_inv (ht hz)]
    exact hl hz
  rw [h U _ hi (image_meas U.b.symm ht hs),← image_comp,
    image_congr (show EqOn (U.b ∘ U.b.symm) id S from fun z hz => U.b.right_inv (ht hz)),image_id]

/-- Positive total mass.
Evaluate the product on a central open cube. -/
theorem Agrees.positive (h : H.Agrees Λ) : 0 < Λ univ := by
  let := A.connected
  obtain ⟨q⟩ := (inferInstance : Nonempty M)
  obtain ⟨U,_⟩ := Passage.Box.around A q
  let I := ball (0:ℝ) U.r
  let S := (I ×ˢ I) ×ˢ I
  have ht : S ⊆ U.b.target := by
    intro z hz
    apply U.outer
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
    exact (max_lt_iff.mpr ⟨max_lt_iff.mpr ⟨hz.1.1,hz.1.2⟩,hz.2⟩).le.trans
      (show U.r ≤ 2*U.r by linarith [U.pos])
  have hi : I ⊆ interior (labels U) :=
    (ball_subset_ball (by linarith [U.pos] : U.r ≤ 2*U.r)).trans ball_subset_interior_closedBall
  apply lt_of_lt_of_le _ (measure_mono (subset_univ (U.b.symm '' S)))
  rw [h.source ((measurableSet_ball.prod measurableSet_ball).prod measurableSet_ball)
    ht (fun _ hz => prod_mono hi hi hz.1),coordinates,Measure.prod_prod]
  exact ENNReal.mul_pos (H.transverse_positive U).ne' (measure_ball_pos volume _ U.pos).ne'

end ProductFamilies
end Flows.Anosov.Equilibrium
