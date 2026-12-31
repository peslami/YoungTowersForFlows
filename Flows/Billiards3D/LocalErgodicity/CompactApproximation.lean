import Flows.Billiards3D.RegularOrbits.InvariantCore

/-! # Compact approximation in the periodic collision lift -/
open Set Billiard3D Real MeasureTheory Filter
open scoped Topology ENNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
open Curvature
variable {T : Table} {w u v : Orbit T} {e t α k b B r C : ℝ}
local notation "X" => E3 × E3
variable {x y z : X} {Y Z Q : Set (X)}

open Metric
namespace Hopf

def copies (K : Set (X)) : Set (X) := ⋃ a : Fin 3 → ℤ, tshift a ⁻¹' K

theorem copies_meas (hm : MeasurableSet Y) : MeasurableSet (copies Y) :=
  MeasurableSet.iUnion fun a => hm.preimage (show Continuous (tshift a) by unfold tshift;fun_prop).measurable

theorem copies_periodic (Y : Set (X)) : IsPeriodic (copies Y) := by
  intro a x
  simp only [copies,mem_iUnion,mem_preimage]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨a+d,by simpa only [tshift,add_assoc,lattice_add] using h⟩
  rintro ⟨d,h⟩
  exact ⟨d-a,by simpa only [tshift,add_assoc,← lattice_add,add_sub_cancel] using h⟩

theorem inner {μ : Measure (X)} [IsFiniteMeasure μ] (hm : MeasurableSet Y) (hp : IsPeriodic Y)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ K : Set (X), IsCompact K ∧ copies K ⊆ Y ∧ μ (Y \ copies K) < ε := by
  obtain ⟨K,hK,hc,ha⟩ := hm.exists_isCompact_sdiff_lt (measure_ne_top μ _) he
  have hs : K ⊆ copies K := fun x hx => mem_iUnion.mpr
    ⟨0,by simpa [tshift,lattice_zero] using hx⟩
  refine ⟨K,hc,?_,(measure_mono (sdiff_subset_sdiff Subset.rfl hs)).trans_lt ha⟩
  intro x hx
  obtain ⟨v,hv⟩ := mem_iUnion.mp hx
  exact (hp v x).mp (hK hv)

/-- Only finitely many translates can meet the unit neighborhood of a fixed compact set. -/
theorem separated {K L : Set (X)} (hk : IsCompact K) (hl : IsCompact L)
    (hd : Disjoint (copies K) (copies L)) :
    ∃ δ > (0:ℝ), ∀ x ∈ copies K, ∀ y ∈ copies L, δ ≤ dist x y := by
  obtain ⟨a,ha⟩ := hk.isBounded.exists_norm_le
  obtain ⟨b,hb⟩ := hl.isBounded.exists_norm_le
  let V := {v | ‖lattice v - (0:E3)‖ ≤ b + (1+a)}
  have hf : V.Finite := finite_lattice_near _ _
  let W := ⋃ v ∈ V, tshift v ⁻¹' L
  have hw : IsClosed W := hf.isClosed_biUnion fun v _ =>
    hl.isClosed.preimage (by unfold tshift;fun_prop)
  have hs : K ⊆ Wᶜ := by
    intro x hx he
    obtain ⟨v,_,hv⟩ := mem_iUnion₂.mp he
    exact disjoint_left.mp hd (mem_iUnion.mpr ⟨0,by simpa [tshift,lattice_zero] using hx⟩)
      (mem_iUnion.mpr ⟨v,hv⟩)
  obtain ⟨δ,hδ,hu⟩ := hk.exists_thickening_subset_open hw.isOpen_compl hs
  have h (x : X) (hx : x ∈ K) (y : X) (hy : y ∈ copies L) :
      min δ 1 ≤ dist x y := by
    by_contra! hxy
    have he := lt_min_iff.mp hxy
    have hw' := hu (mem_thickening_iff.mpr ⟨x,hx,by rw [dist_comm]; exact he.1⟩ : y ∈ thickening δ K)
    obtain ⟨v,hv⟩ := mem_iUnion.mp hy
    have hy' : ‖y‖ ≤ 1+a := by
      have hh := norm_sub_norm_le y x
      rw [← dist_eq_norm,dist_comm] at hh
      linarith [ha x hx,he.2]
    apply hw'
    refine mem_iUnion₂.mpr ⟨v,?_,hv⟩
    change ‖lattice v - (0:E3)‖ ≤ b + (1+a)
    rw [sub_zero,show lattice v = (tshift v y).1 - y.1 by simp [tshift]]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans (hb _ hv))
      ((norm_fst_le _).trans hy'))
  refine ⟨min δ 1,lt_min hδ one_pos,?_⟩
  intro x hx y hy
  obtain ⟨u,hx⟩ := mem_iUnion.mp hx
  have e : dist (tshift u x) (tshift u y) = dist x y := by
    simp only [Prod.dist_eq,tshift,dist_add_right]
  rw [← e]
  exact h _ hx _ ((copies_periodic L u y).mpr hy)

end Hopf
end Flows.Billiards3D.Section.Polygon
end
