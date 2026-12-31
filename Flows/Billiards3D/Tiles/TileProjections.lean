import Flows.Billiards3D.Tiles.TileSquare
import Flows.Billiards3D.Exchange.Coded

/-! # TileProjections -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

open Orbit
variable [BorelSpace M] {z : Orbit T} {β C lam : ℝ} {n₀ N : ℕ}
    (a : Coded S z β n₀ N C lam)

/-- All four coordinate intervals are closed. -/
theorem closed_cube (p : Coordinates) (e : ℝ) : IsClosed (cube p e) := by
  rw [cube,ofPred_forall]
  refine isClosed_iInter fun i => ?_
  exact (isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_fst)).inter
    (isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_snd))

/-- On the coded block the section coordinates
depend continuously on the two symbolic coordinates. -/
theorem coded_continuous (hk : 0 < K) (hU : a.block.Q ⊆ U.domain) :
    Continuous (fun w : futures z β n₀ N × pasts z β n₀ N => U.coord (a.block.point w)) := by
  have hl : LipschitzOnWith K.toNNReal U.coord (U.domain ∩ surface S) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    rw [Real.coe_toNNReal _ hk.le]
    exact (U.bound _ hx _ hy).1
  have hc : Continuous (fun w : futures z β n₀ N × pasts z β n₀ N => a.block.point w) :=
    continuous_subtype_val.comp (Orbit.chart a.horizon S a.rates a.exponent a.product).continuous
  exact hl.continuousOn.comp_continuous hc
    fun w => ⟨hU (a.block.chart w).property,regular_subset S (a.block.point_regular w)⟩

/-- Compactness of the product of the symbolic
coordinates makes both projections of the closed patch Borel. -/
theorem projections (hk : 0 < K) (hU : a.block.Q ⊆ U.domain)
    (p : Coordinates) (e : ℝ) :
    MeasurableSet (Prod.fst '' a.block.patch U p e) ∧
    MeasurableSet (Prod.snd '' a.block.patch U p e) := by
  let : MeasurableSpace (futures z β n₀ N) := borel _
  let : MeasurableSpace (pasts z β n₀ N) := borel _
  have : BorelSpace (futures z β n₀ N) := ⟨rfl⟩
  have : BorelSpace (pasts z β n₀ N) := ⟨rfl⟩
  have := isCompact_iff_compactSpace.mp (compact_cylinder a.horizon S a.rates z a.exponent n₀ N)
  have := (Orbit.chart a.horizon S a.rates a.exponent a.product).symm.compactSpace
  have hc := ((closed_cube p e).preimage (coded_continuous a hk hU)).isCompact
  exact ⟨(hc.image continuous_fst).measurableSet,(hc.image continuous_snd).measurableSet⟩

end Flows.Billiards3D.Section.Tiles
