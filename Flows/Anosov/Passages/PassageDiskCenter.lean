module

public import Flows.Anosov.Passages.PassageDiskAt

/-! # Adapted chart centered on a smooth disk -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Normal Charts
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {p : M} {η : ℝ}

/-- Retention of the disk under restriction.
Use the regular normal directions and a small adapted box at the prescribed center. -/
theorem disk_center (p : M) (hu : RegularLine A A.unstable A.stable η)
    (hs : RegularLine A A.stable A.unstable η) (he : 0 < η) (he' : η ≤ 1) :
    ∃ d : Chart M, A.Adapted d ∧ p ∈ d.source ∧ d p = 0 ∧ DiskAt A η d p := by
  obtain ⟨b,_,h,ha⟩ := aligned_disk_label p A.stable_line A.unstable_line hs he he'
  obtain ⟨_,_,h'⟩ := disk_label p A.unstable_line A.stable_line hu he he'
  obtain ⟨G,J,hg,hJ,hz,hL,hR,hG⟩ :=
    h.extend_time (fun t q v => (A.invariant t q v).1.mpr) he he'
  obtain ⟨_,hh⟩ := h'.extend (fun t q v => (A.invariant t q v).2.mpr) he he'
  obtain ⟨hf,h₀,hal,htr⟩ := Normal.together hg (hh.change h.smooth h.source he he') he he'
  obtain ⟨d,hd,hp,hd₀,heq⟩ := Labels.box_exact (f := Normal.pair G _ ∘ b) h₀ hal htr
  have hi : HolderSecond η J (b p) := by
    refine disk_inverse (A := A) (h := (b p).2) h.smooth ?_ ?_ hJ.1 ?_ hR he he'
    · rw [hz]
      exact b.map_source h.source
    · simp only [hz,A.zero,Prod.mk.eta,b.left_inv h.source]
      exact h.source
    · rw [hz]
      exact hL
  refine ⟨d,hd,hp,hd₀,b,(b p).2,J,h.smooth,ha,hf.congr ?_,hi,?_⟩
  · have ht := (b.symm.continuousAt (b.map_source h.source)).tendsto
    rw [b.left_inv h.source] at ht
    filter_upwards [ht.eventually heq,b.open_target.mem_nhds (b.map_source h.source)]
      with z hz hw
    exact hz.trans (congrArg (Normal.pair G _) (b.right_inv hw))
  filter_upwards [heq,zero_time h.source hJ hz hR] with q hq hh
  have ht : (d q).2 = (J (b q)).2 := (congrArg Prod.snd hq).trans (hG (b q))
  exact ⟨ht,fun e => hh (ht.symm.trans e)⟩

end Flows.Anosov.Passage
