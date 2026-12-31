module

public import Flows.Anosov.Sections.SectionIntervalData

/-! # Full support on a closed interval -/

@[expose] public section
open Set MeasureTheory Metric
noncomputable section
namespace Flows.Anosov.Transverse
variable {I : Set ℝ} {ν : Measure ℝ} {ξ : Measure I}

/-- The first marginal has positive mass in every
relative ball, including balls centered at either endpoint. -/
theorem interval_support (h : IntervalBounds ν I) (ho : OrdConnected I)
    (hn : (interior I).Nonempty) (hf : MeasurePreserving Subtype.val ξ ν)
    (x : I) {r : ℝ} (hr : 0 < r) : 0 < ξ (ball x r) := by
  have hcl : x.val ∈ closure (interior I) := by
    rw [(convex_iff_ordConnected.mpr ho).closure_interior_eq_closure_of_nonempty_interior hn]
    exact subset_closure x.property
  have hi : (interior (ball x.val r ∩ I)).Nonempty := by
    rw [interior_inter,isOpen_ball.interior_eq]
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hcl r hr
    exact ⟨y,mem_ball.mpr (by rwa [dist_comm]),hy⟩
  obtain ⟨_,_,_,_,_,_,_,_,h'⟩ := h
  have hp := (h' _ I ((convex_ball x.val r).ordConnected.inter ho) ho
    inter_subset_right Subset.rfl hi).1
  have hm : 0 < ν (ball x.val r) :=
    (ENNReal.toReal_pos_iff.mp hp).1.trans_le (measure_mono inter_subset_left)
  rw [← hf.measure_preimage measurableSet_ball.nullMeasurableSet] at hm
  exact hm

end Flows.Anosov.Transverse
