import Flows.Billiards3D.Chains.Regular
import Flows.Billiards3D.RegularOrbits.InvariantCore
import Flows.Billiards3D.Connectivity.TransportClear
/-! # Synchronized changes of origin on either regular side -/
open Set MeasureTheory Filter Billiard3D Real
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace Patch
open ChartFlux Pencil Metric Curvature Grid
local notation "Z" => Plane × Plane
local notation "X" => E3 × E3
variable {T : Table} {m : Fin T.k} {F G : Frame} {z y : Z} {V W : Set (Z)}
  {e d h K α ε L U : ℝ} {n k : ℕ} {Y : Set (X)}
local notation "sectionMass" => T.muFlat (offset T)
open Passage
variable {x : Positions} {a : ℕ → Orbit T} {w : Word T} {p : X}

def turn (T : Table) (b : Bool) (p : X) := if b then T.star p else p

theorem turn_mem (b : Bool) (hp : p ∈ T.MPos) : turn T b p ∈ T.MPos := by
  cases b
  · exact hp
  exact Table.star_mem_MPos hp

theorem turn_twice (b : Bool) (hp : p ∈ T.MPos) : turn T b (turn T b p) = p := by
  cases b
  · rfl
  exact Table.star_star (Table.MPos_subset_M hp)

theorem turn_cont (hT : T.FiniteHorizon) (b : Bool) (hp : p ∈ T.MPos) :
    Tendsto (turn T b) (𝓝[T.MPos] p) (𝓝[T.MPos] (turn T b p)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · cases b
    · exact continuousWithinAt_id
    exact ((offset_separation hT).continuousOn_star p
      (Table.MPos_subset_M hp)).mono Table.MPos_subset_M
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact turn_mem _ hu

theorem rev_at (hT : T.FiniteHorizon) (hx : Converges a x w) (hp : state x 0 ∈ T.MPos) :
    state (fun i => x (-i)) 0 = T.star (state x 0) := by
  apply tendsto_nhds_unique (hx.reversed.state_limit 0)
  have h := (turn_cont hT true hp)
  have ht : Tendsto (fun i => (a i).col 0) atTop (𝓝[T.MPos] (state x 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx.state_limit 0,Eventually.of_forall (fun i => (a i).outgoing _)⟩
  apply ((h.comp ht).mono_right nhdsWithin_le_nhds).congr
  intro i
  simp [turn,Orbit.rev]

theorem turn_flight (hT : T.FiniteHorizon) (b : Bool) (j : ℕ) (v : Orbit T) :
    flow0 (offset T) (turn T b (T.F^[j] (turn T b (v.col 0)))) =
      sectionIterate T (if b then -(j:ℤ) else j) (v.atSection 0) := by
  rw [sectionIterate_eq hT,v.shifted hT]
  have he : turn T b (v.col 0) = (orient v b).col 0 := by
    cases b <;> simp [turn,orient,Orbit.rev]
  rw [he,Orbit.iterate,zero_add]
  cases b
  · rfl
  change flow0 _ (T.star (v.rev.col _)) = _
  have eq : v.rev.col j = T.star (v.col (-j)) := by simp [Orbit.rev]
  rw [eq,Table.star_star (Table.MPos_subset_M (v.outgoing _))]
  rfl

theorem branch (hT : T.FiniteHorizon) (hp : p ∈ T.MPos) (b : Bool) (j : ℕ)
    (hc : ContinuousWithinAt (T.F^[j]) T.MPos (turn T b p)) :
    Tendsto (fun u => turn T b (T.F^[j] (turn T b u))) (𝓝[T.MPos] p)
      (𝓝[T.MPos] (turn T b (T.F^[j] (turn T b p)))) := by
  have ht : Tendsto (T.F^[j]) (𝓝[T.MPos] (turn T b p))
      (𝓝[T.MPos] (T.F^[j] (turn T b p))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact Table.iterate_mem_MPos hT hq j
  exact (turn_cont hT b (Table.iterate_mem_MPos hT (turn_mem b hp) j)).comp
    (ht.comp (turn_cont hT b hp))

end Patch
end Flows.Billiards3D.Section.Polygon
end
