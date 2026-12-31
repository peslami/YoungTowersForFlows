import Flows.Billiards3D.Connectivity.OrbitConnection
import Flows.Billiards3D.Connectivity.GermConnection
/-! # Componentwise conull class from the local result -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Passage
open Curvature Pencil
local notation "X" => E3 × E3
variable {T : Table} {x : Positions} {z : Word T} {a : ℕ → Orbit T} {i : ℤ}
  {j : ℕ} {b : Label T} {m : Fin T.k} {u v w : X} {s t : ℝ}

theorem join_component (hT : T.FiniteHorizon) (m : Fin T.k) {Y : Set (X)} (hex : Witness T m)
    (hl : ∀ u ∈ good T m, ∃ U ∈ 𝓝 (out T m u),
      Patch.Full (T.muFlat (offset T)) (Chain T Y) (flow0 (offset T) '' U))
    (hp : ∀ p ∈ T.MPos ∩ T.onO (m,0), ∀ U ∈ 𝓝 p,
      0 < (T.muFlat (offset T)).real (flow0 (offset T) '' U)) :
    Patch.Full (T.muFlat (offset T)) (Chain T Y) (flow0 (offset T) '' T.onO (m,0)) := by
  have := Table.isProbabilityMeasure_muFlat (offset_separation hT) (offset_lt hT) hT
  have hc := (connected_good hT m hex).1.image (out T m)
    ((out_cont T m).mono (fun _ h => h.1))
  obtain ⟨b,hb⟩ := near_spread (μ:=T.muFlat (offset T)) (f:=flow0 (offset T)) (R:=Chain T Y)
    Chain.symm Chain.trans hc (by
      rintro _ ⟨u,hu,rfl⟩
      exact hp _ (out_mem T m hu.1)) (by
      rintro _ ⟨u,hu,rfl⟩
      exact hl _ hu)
  exact ⟨b,(near_countable hb).mp ((lifted_ae hT m).mono fun _ h g h' => g (h h'))⟩
end Flows.Billiards3D.Section.Polygon.Passage
end
