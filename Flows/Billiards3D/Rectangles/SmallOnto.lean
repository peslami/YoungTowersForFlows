import Flows.Billiards3D.Rectangles.SmallWindow

/-! # SmallOnto -/

open Billiard3D Billiard3D.Table Real Set Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {x y : E3 × E3} {r K : ℝ}

/-- Translate the supplied lift into the ball. -/
theorem onto_shift (hT : T.FiniteHorizon) (S : Projection T M)
    (hx : x ∈ T.Sigma (offset T)) (hy : y ∈ T.Sigma (offset T))
    (hd : S.project y ∈ ball (S.project x) r) :
    ∃ a, tshift a y ∈ ball x r ∩ T.Sigma (offset T) ∧
      S.project (tshift a y) = S.project y := by
  rw [mem_ball,dist_comm,S.metric _ (physical hT hx) _ (physical hT hy)] at hd
  obtain ⟨v,hv⟩ : ∃ v, dist x (tshift v y) < r := by
    by_contra! h
    exact hd.not_ge (le_ciInf h)
  have hv' : tshift v y ∈ T.Sigma (offset T) :=
    (offset_separation hT).sigma_tshift (offset_lt hT) hy
  refine ⟨v,⟨mem_ball.mpr ((dist_comm _ _).trans_lt hv),hv'⟩,?_⟩
  apply dist_le_zero.mp
  rw [S.metric _ (physical hT hv') _ (physical hT hy)]
  exact ciInf_le_of_le ⟨0,forall_mem_range.mpr fun _ => dist_nonneg⟩ v (dist_self _).le

/-- Every section point in the projected open ball
has a representative in the given lifted open ball. -/
theorem onto (hT : T.FiniteHorizon) (S : Projection T M)
    (hx : x ∈ T.Sigma (offset T)) {p : M}
    (hp : p ∈ ball (S.project x) r ∩ surface S) :
    ∃ y ∈ ball x r ∩ T.Sigma (offset T), S.project y = p := by
  obtain ⟨hd,y,hy,rfl⟩ := hp
  obtain ⟨v,hv,hp⟩ := onto_shift hT S hx hy hd
  exact ⟨_,hv,hp⟩

end Flows.Billiards3D.Section.Window
