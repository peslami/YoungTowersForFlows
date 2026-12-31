import Flows.Billiards3D.LocalErgodicity.CompactApproximation

/-! # Returning an almost everywhere assertion from one set of representatives -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

local notation "m" => T.muFlat (offset T)

theorem Chain.lattice (hp : IsPeriodic Y)
    (hx : x ∈ regularSection T) (hy : x ∈ Y) (d : Fin 3 → ℤ) :
    Chain T Y (tshift d x) x := by
  obtain ⟨w,rfl⟩ := hx
  refine .single ((hp d _).mpr hy) hy ⟨w,w,false,0,d,0,⟨1,1,one_pos,one_pos,?_⟩,rfl,?_⟩
  · intro i _
    simpa using (scale_pos 1 i).le
  simp [tshift,lattice_zero]

/-- A periodic implication full in the central cell pulls back under any signed shift. -/
theorem lift_ae (hT : T.FiniteHorizon) (i : ℤ) {P : (X) → Prop}
    (h : ∀ᵐ x ∂m, P x) (hp : ∀ x ∈ regularSection T, ∀ d : Fin 3 → ℤ, P (tshift d x) → P x) :
    ∀ᵐ x ∂m, P (sectionIterate T i x) := by
  obtain ⟨N,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have ha : ∀ᵐ x ∂m, sectionIterate T i x ∈ Hopf.copies Nᶜ := by
    rw [ae_iff]
    change (m) (sectionIterate T i ⁻¹' (Hopf.copies Nᶜ)ᶜ) = 0
    rw [sectionIterate_mass hT (Hopf.copies_meas hm.compl).compl
      (fun d x => not_congr (Hopf.copies_periodic _ d x))]
    refine measure_mono_null ?_ hn
    intro x hx
    by_contra hnx
    exact hx (mem_iUnion.mpr ⟨0,by simpa [tshift,lattice_zero] using hnx⟩)
  filter_upwards [ha,regularSection_ae hT] with x hx hr
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  apply hp _ _ d
  · exact not_not.mp (mt (@hs _) hd)
  obtain ⟨w,rfl⟩ := hr
  rw [sectionIterate_eq hT]
  exact ⟨_, shifted_origin hT w _⟩

theorem relift (hT : T.FiniteHorizon) (hp : IsPeriodic Y) (i : ℤ) {a : X} {S : Set (X)}
    (hs : IsPeriodic S) (h : ∀ᵐ x ∂m, x ∈ S → Chain T (sectionCore T Y) a x) :
    ∀ᵐ x ∂m, sectionIterate T i x ∈ S → Chain T (sectionCore T Y) (sectionIterate T (-i) a) x := by
  have g := lift_ae hT i h (by
    intro x hx d hd hx'
    have hg := hd ((hs d x).mpr hx')
    have hu := sectionCore_periodic hT hp
    exact hg.trans (Chain.lattice hu hx ((hu d x).mp hg.ends.2) d))
  filter_upwards [g,regularSection_ae hT] with x hg hr hs'
  have hh := (hg hs').shift hT (-i)
  obtain ⟨w,rfl⟩ := hr
  rwa [sectionIterate_eq hT,sectionIterate_at hT, add_neg_cancel] at hh
end Flows.Billiards3D.Section.Polygon
end
