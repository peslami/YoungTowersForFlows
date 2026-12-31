import Flows.Billiards3D.Tiles.TileChartVolume
import Flows.Billiards3D.Rectangles.SmallCover

/-! # TileNear -/

open Billiard3D Real MeasureTheory Set Metric Filter
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {C lam β : ℝ} {n₀ : ℕ}

/-- All long coded blocks about the same reference
point lie in a prescribed smaller ball. -/
theorem eventually_near (hw : W.center = z.atSection 0)
    (hp : PairRates T C lam) {R : ℝ} (hr : 0 < R) :
    ∀ᶠ N : ℕ in atTop, ∀ d : Coded (periodic hT) z β n₀ N C lam,
      d.block.Q ⊆ ball ((periodic hT).project W.center) R := by
  have he : Tendsto (fun n : ℕ => exp (-lam*n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hp.positive))
  have ht := he.const_mul ((1+Section.offset T)*(2*C))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with N hN d
  rintro p ⟨w,h,rfl⟩
  rw [hw,mem_ball]
  exact lt_of_le_of_lt (central hT (periodic hT) hp h.1) hN

end Flows.Billiards3D.Section.Window.Data
