import Flows.Billiards3D.Rectangles.DensUpgrade
import Flows.Billiards3D.Visits.VisitModulus

/-! # DensKeys -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam : ℝ} {n₀ N n : ℕ}
    (d : Coded S z β n₀ N C lam)

/-- All finite lists of lifted ball labels, with
the length included. -/
abbrev Keys (T : Table) := Σ n : ℕ, Fin n → Polygon.Label T

/-- Initial. -/
def initial (n : ℕ) (x : d.block.I) : Fin (n+1) → Polygon.Label T :=
  fun i => (x : futures z β n₀ N).val i

/-- Cell. -/
theorem cell (n : ℕ) (k : Keys T) :
    MeasurableSet {x : d.block.I | (⟨n+1,d.initial n x⟩ : Keys T) = k} := by
  let : MeasurableSpace (futures z β n₀ N) := borel _
  have : BorelSpace (futures z β n₀ N) := ⟨rfl⟩
  have hc : Continuous (fun x : futures z β n₀ N => d.initial n x) :=
    continuous_pi fun i => (continuous_apply (i:ℕ)).comp continuous_subtype_val
  let A := {w : Fin (n+1) → Polygon.Label T | (⟨n+1,w⟩ : Keys T) = k}
  have ha : IsClosed A := isClosed_discrete _
  exact hc.measurable ha.measurableSet

/-- The collision prefix of depth n uses the
labels at zero through n, inclusive. -/
def prefixData : Density.Prefix d.block.I (Keys T) where
  key n x := ⟨n+1,d.initial n x⟩
  cell := d.cell
  shorter := by
    intro n m x u h he
    have hh : d.initial m x = d.initial m u := sigma_mk_injective he
    apply congrArg (Sigma.mk (n+1))
    exact funext fun i => congrFun hh ⟨i,by omega⟩

end Flows.Billiards3D.Section.Coded
