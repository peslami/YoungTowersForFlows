import Flows.Billiards3D.RegularOrbits.SectionShift
/-! # Bilateral invariant cores and transport of chains -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

local notation "m" => T.muFlat (offset T)

def sectionCore (T : Table) (Y : Set (X)) :=
  regularSection T ∩ ⋂ j : ℤ, sectionIterate T j ⁻¹' Y

theorem sectionCore_meas (hT : T.FiniteHorizon) (hm : MeasurableSet Y) :
    MeasurableSet (sectionCore T Y) :=
  (regularSection_meas hT).inter (MeasurableSet.iInter fun j => hm.preimage (sectionIterate_meas _ j))

theorem sectionCore_iff (hT : T.FiniteHorizon) (w : Orbit T) :
    w.atSection 0 ∈ sectionCore T Y ↔ ∀ j : ℤ, w.atSection j ∈ Y := by
  rw [sectionCore,mem_inter_iff,and_iff_right (show w.atSection 0 ∈ regularSection T from ⟨w,rfl⟩)]
  simp only [mem_iInter,mem_preimage,sectionIterate_eq hT]

theorem sectionCore_sub (hT : T.FiniteHorizon) : sectionCore T Y ⊆ Y := by
  intro x hx
  obtain ⟨w,rfl⟩ := hx.1
  exact (sectionCore_iff hT w).mp hx 0

theorem sectionCore_periodic (hT : T.FiniteHorizon) (hp : IsPeriodic Y) :
    IsPeriodic (sectionCore T Y) := by
  intro a p
  rw [sectionCore,mem_inter_iff,mem_inter_iff,regularSection_periodic hT]
  refine and_congr_right ?_
  rintro ⟨w,rfl⟩
  simp only [mem_iInter,mem_preimage,sectionIterate_lift hT,sectionIterate_eq hT,zero_add,hp a]

theorem sectionCore_ae (hT : T.FiniteHorizon) (hm : MeasurableSet Y) (hp : IsPeriodic Y)
    (hy : ∀ᵐ x ∂m, x ∈ Y) : ∀ᵐ x ∂m, x ∈ sectionCore T Y := by
  have aux : ∀ᵐ x ∂m, x ∈ ⋂ j : ℤ, sectionIterate T j ⁻¹' Y := by
    simp only [mem_iInter,ae_all_iff]
    intro j
    rw [ae_iff]
    change (m) (sectionIterate T j ⁻¹' Yᶜ) = 0
    rw [sectionIterate_mass hT hm.compl (fun a x => not_congr (hp a x))]
    exact ae_iff.mp hy
  exact (regularSection_ae hT).and aux

theorem sectionCore_shift (hT : T.FiniteHorizon) (h : x ∈ sectionCore T Y) (j : ℤ) :
    sectionIterate T j x ∈ sectionCore T Y := by
  obtain ⟨w,rfl⟩ := h.1
  rw [sectionIterate_eq hT,← shifted_origin hT w j,sectionCore_iff hT]
  intro k
  rw [← sectionIterate_eq hT,shifted_origin hT,sectionIterate_at hT]
  exact (sectionCore_iff hT w).mp h _

theorem Edge.shift (h : Edge T x y) (hT : T.FiniteHorizon) (k : ℤ) :
    Edge T (sectionIterate T k x) (sectionIterate T k y) := by
  obtain ⟨w,u,back,j,a,d,hs,rfl,rfl⟩ := h
  exact ⟨w,u,back,j+k,a,d,hs,sectionIterate_lift hT _ _ _ _,sectionIterate_lift hT _ _ _ _⟩

theorem Chain.shift (h : Chain T (sectionCore T Y) x y) (hT : T.FiniteHorizon) (j : ℤ) :
    Chain T (sectionCore T Y) (sectionIterate T j x) (sectionIterate T j y) := by
  induction h with
  | single a b h => exact .single (sectionCore_shift hT a j) (sectionCore_shift hT b j) (h.shift hT j)
  | trans _ _ h g => exact h.trans g

theorem Chain.shift_orbits (h : Chain T (sectionCore T Y) (w.atSection 0) (u.atSection 0))
    (hT : T.FiniteHorizon) (j : ℤ) :
    Chain T (sectionCore T Y) (w.atSection j) (u.atSection j) := by
  simpa only [sectionIterate_eq hT] using h.shift hT j
end Flows.Billiards3D.Section.Polygon
end
