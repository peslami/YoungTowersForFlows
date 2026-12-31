import Flows.Billiards3D.LocalErgodicity.Region
import Flows.Billiards3D.LocalErgodicity.ConullReduction
/-! # A neighborhood across one grazing and a conull class on each component -/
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

def Side (T : Table) (p : X) :=
  ∃ (a : ℕ → Orbit T) (x : Positions) (z : Word T), Converges a x z ∧ state x 0 = p ∧
    (clearSide T x ∨ clearSide T (fun j => x (-j)))

theorem local_periodic (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hY : IsPeriodic Y) (hy : ∀ᵐ x ∂sectionMass, x ∈ Y)
    (hp : p ∈ T.MPos) (hs : Side T p) :
    ∃ U ∈ 𝓝 p, Full (sectionMass) (Chain T Y) (flow0 (offset T) '' U) := by
  obtain ⟨e,he,hmove⟩ := move_clear hT
  obtain ⟨n,hn⟩ := high_region hT he
  have go (b : Bool) {a : ℕ → Orbit T} {x : Positions} {w : Word T}
      (hx : Converges a x w) (h₀ : state x 0 = turn T b p) (hf : clearSide T x) :
      ∃ U ∈ 𝓝 p, Full (sectionMass) (Chain T Y) (flow0 (offset T) '' U) := by
    have hmem : state x 0 ∈ T.MPos := by rw [h₀];exact turn_mem b hp
    obtain ⟨j,_,hi,hp',ha,hb,heq,hc⟩ := hmove hx hmem hf n
    obtain ⟨S,hS,hF,hU⟩ := turn_high hT hn hp' hi ha hb b (sectionCore_ae hT hm hY hy)
    rw [h₀] at hc heq
    rw [← heq] at hU
    exact local_pull hT hp b j hc hY hS hF hU
  obtain ⟨a,x,w,hx,rfl,hf|hb⟩ := hs
  · exact go false hx rfl hf
  exact go true hx.reversed (rev_at hT hx hp) hb

theorem local_full (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hy : ∀ᵐ x ∂sectionMass, x ∈ Y)
    (hp : p ∈ T.MPos) (hs : Side T p) :
    ∃ U ∈ 𝓝 p, Full (sectionMass) (Chain T Y) (flow0 (offset T) '' U) := by
  obtain ⟨Y₀,hz,hp',ha,hr⟩ := reduce_Y hT hm hy
  obtain ⟨U,hU,h⟩ := local_periodic hT hz hp' ha hp hs
  exact ⟨U,hU,hr _ h⟩

theorem component (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hy : ∀ᵐ x ∂sectionMass, x ∈ Y) (m : Fin T.k) :
    Full (sectionMass) (Chain T Y) (flow0 (offset T) '' T.onO (m,0)) := by
  apply join_component hT m (witness hT m) _ (support hT)
  intro u hu
  exact local_full hT hm hy (out_mem T m hu.1).1 hu.2

end Patch
end Flows.Billiards3D.Section.Polygon
end
