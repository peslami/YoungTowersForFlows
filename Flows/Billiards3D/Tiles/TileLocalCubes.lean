import Flows.Billiards3D.Tiles.TileNear
import Flows.Billiards3D.Tiles.TileWithin
import Flows.Billiards3D.Rectangles.SmallCover

/-! # TileLocalCubes -/

open Billiard3D Real MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {C lam β : ℝ} {n₀ : ℕ}

/-- The chart neighborhood for the volume
comparison contains all sufficiently small chart cubes meeting
the long coded blocks, uniformly in the spacing. -/
theorem local_cubes (hw : W.center = z.atSection 0) (hF : W.F = frames z)
    (hp : PairRates T C lam) {K : ℝ} (hl : 3*(1+Section.offset T) ≤ K) :
    let U := W.chart (periodic hT) hl
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ R ≤ W.radius ∧
      ∃ l u : ℝ≥0∞, 0 < l ∧ l < ∞ ∧ 0 < u ∧ u < ∞ ∧
        (∀ s ⊆ ball ((periodic hT).project W.center) R, MeasurableSet s →
          let V := volume (U.coord '' (s ∩ surface (periodic hT)))
          flat (periodic hT) s ∈ Icc (l*V) (u*V)) ∧
        ∀ᶠ N : ℕ in atTop, ∀ d : Coded (periodic hT) z β n₀ N C lam,
          ∀ e : ℝ, 0 < e → e < r → ∀ q, (∃ x ∈ d.block.Q, U.coord x ∈ cube q e) →
            cube q e ⊆ U.target ∧
            (U.domain ∩ surface (periodic hT)) ∩ U.coord ⁻¹' cube q e ⊆
              ball ((periodic hT).project W.center) R := by
  intro U
  obtain ⟨R,hR,hr,l,u,h₁,h₂,h₃,h₄,hv⟩ := W.chart_volume hT hF
  have hk : 0 < K := by linarith only [hl,Section.offset_pos hT]
  have hc : W.center ∈ W.window := ⟨mem_ball_self W.pos,W.mem⟩
  obtain ⟨r,hp',h⟩ := Tiles.within_chart U hk
    ((W.bijective (periodic hT)).mapsTo hc) hR
  refine ⟨r,R,hp',hR,hr,l,u,h₁,h₂,h₃,h₄,hv,?_⟩
  filter_upwards [W.eventually_near (β := β) (n₀ := n₀) hT hw hp hp',
    W.eventually_inside (β := β) (n₀ := n₀) hw (periodic hT) hp hl] with N hn hi
  rintro d e he hs q ⟨x,hx,hq⟩
  exact h x ⟨hi d hx,regular_subset _ (d.block.inside hx)⟩ (mem_ball.mp (hn d hx)) e he hs q hq

end Flows.Billiards3D.Section.Window.Data
