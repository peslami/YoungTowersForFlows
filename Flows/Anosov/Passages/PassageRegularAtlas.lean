module

public import Flows.Anosov.Passages.PassageRegularBox

/-! # A regular atlas for passages -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Flows.Anosov.Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]

/-- Uniform chart exponent.
Choose regular boxes from both normal directions before extracting a finite cover. -/
theorem regular_atlas (A : Flow M) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ s : Finset (Box A), s.Nonempty ∧
      (∀ p : M, ∃ U ∈ s, p ∈ U.core) ∧
      ∀ U ∈ s, ∀ p ∈ U.outerBox, ChartRegular η U.b p := by
  classical
  let := A.compact
  let := A.connected
  obtain ⟨η,he,he',hu,hs⟩ := Normal.regular_lines A
  have h (p : M) : ∃ W : Box A, p ∈ W.core ∧ ∀ q ∈ W.outerBox, ChartRegular η W.b q := by
    obtain ⟨b,F,hb,hp,hf,hz,ha,ht⟩ := Normal.coordinates p hu hs he he'.le
    obtain ⟨d,hd,hq,h₀,hg⟩ := Labels.box_exact (f := F ∘ b) hz ha ht
    refine regular_box hd hq h₀ ⟨b,hb,hp,hf.congr ?_⟩
    have hh := (b.symm.continuousAt (b.map_source hp)).tendsto
    rw [b.left_inv hp] at hh
    filter_upwards [hh.eventually hg,b.open_target.mem_nhds (b.map_source hp)] with w hw hz'
    exact hw.trans (congrArg F (b.right_inv hz'))
  choose W hw hr using h
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (W p).core)
    (fun p => (W p).open_core) (fun p _ => mem_iUnion.mpr ⟨p,hw p⟩)
  have hc (p : M) : ∃ U ∈ t.image W, p ∈ U.core := by
    obtain ⟨q,hq,hm⟩ := mem_iUnion₂.mp (ht (mem_univ p))
    exact ⟨W q,Finset.mem_image_of_mem W hq,hm⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨U,hU,_⟩ := hc p
  refine ⟨η,he,he',t.image W,⟨U,hU⟩,hc,?_⟩
  intro V hv
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hv
  exact hr q

end Flows.Anosov.Passage
