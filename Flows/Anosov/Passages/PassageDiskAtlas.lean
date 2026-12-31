module

public import Flows.Anosov.Passages.PassageDiskCenter

/-! # A finite family retaining the smooth disks -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Common exponent for the disk charts.
Take a finite subcover of the regular boxes at the chosen exponent. -/
theorem disk_atlas (A : Flow M) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ RegularLine A A.unstable A.stable η ∧
      RegularLine A A.stable A.unstable η ∧ ∃ s : Finset (Box A), s.Nonempty ∧
      (∀ p : M, ∃ U ∈ s, p ∈ U.core) ∧
      ∀ U ∈ s, ∀ p ∈ U.outerBox, DiskAt A η U.b p := by
  classical
  let := A.compact
  let := A.connected
  obtain ⟨η,he,he',hu,hs⟩ := Normal.regular_lines A
  have h (p : M) : ∃ W : Box A, p ∈ W.core ∧ ∀ q ∈ W.outerBox, DiskAt A η W.b q := by
    obtain ⟨d,hd,hp,hz,hr⟩ := disk_center p hu hs he he'.le
    exact box_near (Q := DiskAt A η) hd hp hz hr.near
  choose W hw hr using h
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (W p).core)
    (fun p => (W p).open_core) (fun p _ => mem_iUnion.mpr ⟨p,hw p⟩)
  have hc (p : M) : ∃ U ∈ t.image W, p ∈ U.core := by
    obtain ⟨q,hq,hm⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    exact ⟨W q,Finset.mem_image_of_mem W hq,hm⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨U,hU,_⟩ := hc p
  refine ⟨η,he,he',hu,hs,t.image W,⟨U,hU⟩,hc,?_⟩
  intro V hv
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
  exact hr q

end Flows.Anosov.Passage
