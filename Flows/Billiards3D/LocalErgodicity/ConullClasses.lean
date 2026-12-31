import Flows.Billiards3D.LocalErgodicity.PhysicalClasses
import Flows.Billiards3D.LocalErgodicity.EventualNames
/-! # Local and componentwise polygon chains for any prescribed conull set -/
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

def ClassOn (T : Table) (Y Q : Set (X)) : Prop :=
  ∃ S ⊆ Q, MeasurableSet S ∧ S ⊆ Y ∩ regularSection T ∧
    (∀ᵐ x ∂T.muFlat (offset T), x ∈ Q → x ∈ S) ∧
    ∀ x ∈ S, ∀ y ∈ S, Chain T Y x y

theorem class_on (hT : T.FiniteHorizon) {Q : Set (X)} (hm : MeasurableSet Q)
    (h : Full (sectionMass) (Chain T Y) Q) : ClassOn T Y Q := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨S,hs,hS,hf,hg⟩ := chain_subset hm ha
  refine ⟨S ∩ regularSection T,inter_subset_left.trans hs,hS.inter (regularSection_meas hT),
    fun _ h => ⟨(hg _ h.1).ends.2,h.2⟩,?_,fun x hx y hy => (hg x hx.1).symm.trans (hg y hy.1)⟩
  filter_upwards [hf,regularSection_ae hT] with x hx hr hq
  exact ⟨hx hq,hr⟩

theorem local_class (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hy : ∀ᵐ x ∂sectionMass, x ∈ Y)
    (hp : p ∈ T.MPos) (hc : p ∈ T.onO (m,0)) (hs : Side T p) :
    ∃ U : Set (X), IsOpen U ∧ p ∈ U ∧ 0 < (sectionMass).real (flow0 (offset T) '' U) ∧
      ClassOn T Y (flow0 (offset T) '' U) := by
  obtain ⟨V,hV,a,ha⟩ := local_full hT hm hy hp hs
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp hV
  refine ⟨U,ho,hu,support hT _ ⟨hp,hc⟩ U (ho.mem_nhds hu),
    class_on hT ((shift_emb _).measurableSet_image' ho.measurableSet) ⟨a,?_⟩⟩
  filter_upwards [ha] with x hx h
  exact hx (image_mono hU h)

/-- Both signs of the single grazing are allowed. All regularity tests refer
to the side away from it. The neighborhood is open in the ambient space. -/
theorem local_and_component_classes (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hy : ∀ᵐ x ∂sectionMass, x ∈ Y) :
    (∀ (m : Fin T.k) (p : X), p ∈ T.MPos → p ∈ T.onO (m,0) →
      (∃ b : Bool, ∀ j : ℕ, T.NoTang (T.F^[j] (turn T b p))) →
      ∃ U : Set (X), IsOpen U ∧ p ∈ U ∧ 0 < (sectionMass).real (flow0 (offset T) '' U) ∧
        ClassOn T Y (flow0 (offset T) '' U)) ∧
    ∀ m : Fin T.k, ClassOn T Y (flow0 (offset T) '' T.onO (m,0)) :=
  ⟨fun _ _ hp hc hs => local_class hT hm hy hp hc ((side_iff hT hp).mpr hs),
    fun m => class_on hT ((shift_emb _).measurableSet_image' (Table.measurableSet_onO _))
      (component hT hm hy m)⟩

theorem one_grazing (hT : T.FiniteHorizon)
    (hm : MeasurableSet Y) (hy : ∀ᵐ v ∂sectionMass, v ∈ Y)
    (hp : p ∈ T.MPos) (hc : p ∈ T.onO (m,0))
    (hx : Converges a x w) (h₀ : state x 0 = p)
    {b : Bool} {j : ℕ} {c : Label T}
    (hs : UniquePhysical T (if b then fun i => x (-i) else x) j c) :
    ∃ U : Set (X), IsOpen U ∧ p ∈ U ∧ 0 < (sectionMass).real (flow0 (offset T) '' U) ∧
      ClassOn T Y (flow0 (offset T) '' U) := by
  apply local_class hT hm hy hp hc
  refine ⟨a,x,w,hx,h₀,?_⟩
  cases b
  · exact Or.inr hs.backward
  left
  simpa [clearSide] using hs.backward

end Patch
end Flows.Billiards3D.Section.Polygon
end
