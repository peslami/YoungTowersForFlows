import Flows.Billiards3D.Chains.Link
/-! # Signed changes of origin and arbitrary prescribed conull cores -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

local notation "m" => T.muFlat (offset T)

def regularSection (T : Table) : Set (X) := {x | ∃ w : Orbit T, w.atSection 0 = x}

def sectionIterate (T : Table) : ℤ → (X) → (X)
  | .ofNat n => readFlight T false n
  | .negSucc n => undoFlight T false (n+1)

theorem sectionIterate_meas (T : Table) (j : ℤ) : Measurable (sectionIterate T j) := by
  cases j
  · exact read_meas _ _ _
  · exact undo_meas _ _ _

theorem sectionIterate_eq (hT : T.FiniteHorizon) (w : Orbit T) (j : ℤ) :
    sectionIterate T j (w.atSection 0) = w.atSection j := by
  cases j with
  | ofNat j =>
    rw [sectionIterate,read_on_orbit hT,Orbit.shifted _ hT,Orbit.shifted _ hT]
    simp [Orbit.shift,orient]
  | negSucc j =>
    rw [sectionIterate,undo_eq hT,w.shifted hT]
    simp [Int.negSucc_eq]

theorem shifted_origin (hT : T.FiniteHorizon) (w : Orbit T) (j : ℤ) :
    (w.shift j).atSection 0 = w.atSection j := by
  rw [Orbit.shifted _ hT,Orbit.shifted _ hT]
  simp [Orbit.shift]

theorem shifted_lift (hT : T.FiniteHorizon) (w : Orbit T) (j : ℤ) (a : Fin 3 → ℤ) :
    (w.translate a).atSection j = tshift a (w.atSection j) := by
  rw [Orbit.shifted _ hT,Orbit.shifted _ hT,← Table.flow0_tshift]; rfl

theorem sectionIterate_at (hT : T.FiniteHorizon) (w : Orbit T) (j k : ℤ) :
    sectionIterate T k (w.atSection j) = w.atSection (j+k) := by
  rw [← shifted_origin hT w j,sectionIterate_eq hT,Orbit.shifted _ hT,Orbit.shifted _ hT]
  rfl

theorem sectionIterate_lift (hT : T.FiniteHorizon) (w : Orbit T) (j k : ℤ) (a : Fin 3 → ℤ) :
    sectionIterate T k (tshift a (w.atSection j)) = tshift a (w.atSection (j+k)) := by
  rw [← shifted_lift hT,sectionIterate_at hT,shifted_lift hT]

theorem regularSection_meas (hT : T.FiniteHorizon) : MeasurableSet (regularSection T) := by
  have e : regularSection T = flow0 (-offset T) ⁻¹' clearBoth T := by
    ext p
    rw [mem_preimage,clear_iff hT]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w,by rw [w.shifted hT,flow0_flow0,add_neg_cancel,flow0_zero']⟩
    rintro ⟨w,hw⟩
    exact ⟨w,by rw [w.shifted hT,hw,flow0_flow0,neg_add_cancel,flow0_zero']⟩
  rw [e]
  exact (clear_meas hT).preimage (continuous_flow0 _).measurable

theorem regularSection_ae (hT : T.FiniteHorizon) : ∀ᵐ x ∂m, x ∈ regularSection T := by
  rw [Table.muFlat_eq (offset_separation hT) (offset_lt hT)]
  refine ae_map_iff (continuous_flow0 _).measurable.aemeasurable (regularSection_meas hT) |>.mpr ?_
  filter_upwards [ae_orbit hT] with p hp
  obtain ⟨w,rfl⟩ := hp
  exact ⟨w,w.shifted hT 0⟩

theorem regularSection_periodic (hT : T.FiniteHorizon) : IsPeriodic (regularSection T) := by
  intro a p
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w.translate (-a),by rw [shifted_lift hT,hw];simp [tshift,add_assoc,← lattice_add,lattice_zero]⟩
  rintro ⟨w,rfl⟩
  exact ⟨w.translate a,shifted_lift hT _ _ _⟩

theorem sectionIterate_periodic (hT : T.FiniteHorizon) (hp : IsPeriodic Y) (j : ℤ) :
    IsPeriodic (regularSection T ∩ sectionIterate T j ⁻¹' Y) := by
  intro a p
  rw [mem_inter_iff,mem_inter_iff,regularSection_periodic hT]
  refine and_congr_right ?_
  rintro ⟨w,rfl⟩
  rw [mem_preimage,mem_preimage,sectionIterate_lift hT,sectionIterate_eq hT,zero_add,hp]

theorem sectionIterate_mass (hT : T.FiniteHorizon) (hm : MeasurableSet Y) (hp : IsPeriodic Y) (j : ℤ) :
    (m) (sectionIterate T j ⁻¹' Y) = (m) Y := by
  cases j with
  | ofNat n => exact read_mass hT false n hm hp
  | negSucc n =>
    let Z := regularSection T ∩ sectionIterate T (Int.negSucc n) ⁻¹' Y
    have hz : MeasurableSet Z := (regularSection_meas hT).inter (hm.preimage (sectionIterate_meas _ _))
    have he : (m) (sectionIterate T (Int.negSucc n) ⁻¹' Y) = (m) Z := by
      apply measure_congr
      filter_upwards [regularSection_ae hT] with p h
      exact (and_iff_right h).symm
    rw [he,← read_mass hT false (n+1) hz (sectionIterate_periodic hT hp _)]
    apply measure_congr
    filter_upwards [regularSection_ae hT] with p h
    obtain ⟨w,rfl⟩ := h
    change sectionIterate T (↑(n+1 : ℕ)) (w.atSection 0) ∈ Z ↔ _
    rw [sectionIterate_eq hT]
    exact (and_iff_right (show w.atSection (↑(n+1 : ℕ)) ∈ regularSection T from
      ⟨_,shifted_origin hT w _⟩)).trans (by rw [mem_preimage,sectionIterate_at hT,
        show (↑(n+1 : ℕ) : ℤ)+Int.negSucc n = 0 by omega])
end Flows.Billiards3D.Section.Polygon
end
