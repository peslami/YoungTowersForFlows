module

public import Flows.Anosov.Equilibrium.AppendixCenteredUnits
public import Flows.Anosov.Records.RecordsReferenceSegment

/-! # Uniform room for lifting centered arcs -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Passage Relative Records
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Passage.Box A)}

/-- Common label margin.
Choose a box for each point with a fixed amount of horizontal space on both sides. -/
theorem label_margin (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core) :
    ∃ ε > 0, ∀ p : M, ∃ U ∈ s, p ∈ U.core ∧ dist (U.b p).1.1 0 + ε < U.r := by
  let := A.compact
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ p ∈ (univ : Set M),
      ∃ U ∈ s, p ∈ U.core ∧ dist (U.b p).1.1 0 + ε < U.r := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro p _
    obtain ⟨U,hu,hp⟩ := hc p
    have hx : dist (U.b p).1.1 0 + 0 < U.r := by
      have hh : U.b p ∈ ball 0 U.r := hp.2
      rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at hh
      rw [add_zero]
      exact (max_lt_iff.mp (max_lt_iff.mp hh).1).1
    have ht : ContinuousAt (fun z : ℝ × M => dist (U.b z.2).1.1 0 + z.1) (0,p) :=
      (((U.b.continuousAt hp.1).comp continuousAt_snd).fst.fst.dist
        continuousAt_const).add continuousAt_fst
    have hi := ht (gt_mem_nhds hx)
    filter_upwards [continuousAt_snd (p := ((0:ℝ),p)) (U.open_core.mem_nhds hp),hi] with z hz hzx27
    exact ⟨U,hu,hz,hzx27⟩
  obtain ⟨ε,hh,he⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  exact ⟨ε,he,fun p => hh p (mem_univ _)⟩

/-- Regular arcs through the disk projections.
Use the same positive label radius for every base point of the manifold. -/
theorem uniform_lifts (hn : s.Nonempty) (hc : ∀ p : M, ∃ U ∈ s, p ∈ U.core) :
    ∃ d > 0, ∀ p : M, ∃ U ∈ s, p ∈ U.core ∧
      let x := (U.b p).1.1
      let y := (U.b p).1.2
      Lifted U x y (x-d) (x+d) {y} 1 := by
  obtain ⟨ε,he,h⟩ := label_margin hc
  obtain ⟨δ,hd,g⟩ := short_rectangles s hn one_pos
  obtain ⟨d,h₀,h₁⟩ := exists_between (lt_min he hd)
  refine ⟨d,h₀,?_⟩
  intro p
  obtain ⟨U,hu,hp,hx⟩ := h p
  refine ⟨U,hu,hp,?_⟩
  let x := (U.b p).1.1
  let y := (U.b p).1.2
  have hi (z) (hz : z ∈ Icc (x-d) (x+d)) : dist z x ≤ d := by
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hz.1,hz.2]
  have hy : y ∈ ball (0:ℝ) U.r := by
    have hh : U.b p ∈ ball 0 U.r := hp.2
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at hh
    exact (max_lt_iff.mp (max_lt_iff.mp hh).1).2
  refine g U hu x y _ _ _ ⟨sub_le_self _ h₀.le,le_add_of_nonneg_right h₀.le⟩
    rfl ?_ (singleton_subset_iff.mpr hy) (fun z hz => (hi _ hz).trans_lt (lt_min_iff.mp h₁).2)
    (singleton_subset_iff.mpr (mem_ball_self hd))
  intro z hz
  rw [mem_ball]
  change dist x 0 + ε < U.r at hx
  linarith [dist_triangle z x 0,hi z hz,(lt_min_iff.mp h₁).1]

end Flows.Anosov.Flow
