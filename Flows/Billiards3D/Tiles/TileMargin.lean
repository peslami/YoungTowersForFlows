import Flows.Billiards3D.Tiles.TileContactImage

/-! # TileMargin -/

open Billiard3D Billiard3D.Table Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {s : Set (Phase T)} {x : E3 × E3}



/-- A smaller open ball about the chart center
gives one positive incidence bound on every lifted patch. -/
theorem positive_incidence :
    ∃ R δ : ℝ, 0 < R ∧ R ≤ W.radius ∧ 0 < δ ∧
      ∀ s ⊆ ball ((periodic hT).project W.center) R,
        ∀ x ∈ W.contactSet hT s, δ ≤ ⟪x.2,W.F.r⁻¹ • (x.1-W.F.o)⟫ := by
  let g := fun x : E3 × E3 => ⟪x.2,W.F.r⁻¹ • (x.1-W.F.o)⟫
  let f := g ∘ flow0 (-(Section.offset T))
  have hc : W.center ∈ W.window := ⟨mem_ball_self W.pos,W.mem⟩
  have hp : 0 < f W.center := by
    unfold f g
    rw [Function.comp_apply,real_inner_smul_right]
    exact mul_pos (inv_pos.mpr W.F.pos) (W.cover _ hc).1.2.2
  have hf : Continuous f := by
    have h : Continuous g := by unfold g; fun_prop
    exact h.comp (continuous_flow0 _)
  obtain ⟨r,hr,he⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hf)
    W.center (show f W.center / 2 < f W.center from half_lt_self hp)
  refine ⟨min r W.radius,f W.center / 2,lt_min hr W.pos,min_le_right _ _,half_pos hp,?_⟩
  intro s hs x hx
  have hu : (periodic hT).project (flow0 (Section.offset T) x) ∈
      ball ((periodic hT).project W.center) (min r W.radius) := hs hx.2
  rw [mem_ball,W.projected _ hx.1 hc] at hu
  have hv : f W.center / 2 < f (flow0 (Section.offset T) x) :=
    he (mem_ball.mpr (hu.trans_le (min_le_left _ _)))
  rw [show f (flow0 (Section.offset T) x) = g x by unfold f; rw [Function.comp_apply,cancel]] at hv
  exact hv.le

end Flows.Billiards3D.Section.Window.Data
