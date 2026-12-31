module

public import Flows.Anosov.RelativeMotion.RelativeSlopeComparison

/-! # Coefficient bounds over the full disk -/

@[expose] public section
open Set Real Metric Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Relative
open Flow Passage
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {s : Finset (Box A)} {U : Box A} {z e : ℝ × ℝ} {p : M}

/-- Closed disk labels.
Use the product of both closed outer intervals. -/
def full (U : Box A) := labels U ×ˢ labels U

/-- Compactness of the labels.
Apply compactness in each coordinate. -/
theorem full_compact (U : Box A) : IsCompact (full U) :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

/-- Outer box inclusion.
Read a full disk point at zero time. -/
theorem full_outer (hz : z ∈ full U) : (z,(0:ℝ)) ∈ closedBall (0:Coordinates) (2*U.r) := by
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  exact max_le (max_le hz.1 hz.2) (by simp [U.pos.le])

/-- Disk coordinates.
Apply the chart to the corresponding disk point. -/
theorem full_disk (hz : z ∈ full U) : disk U.b z ∈ U.outerBox := by
  have h := full_outer hz
  have ht := U.outer h
  exact ⟨U.b.map_target ht,show U.b (U.b.symm (z,0)) ∈ _ by rw [U.b.right_inv ht]; exact h⟩

/-- Labels from the core.
Use the radius of the core in both coordinates. -/
theorem full_of_core (hp : p ∈ U.core) : (U.b p).1 ∈ full U := by
  have h := (U.in_disk (U.inner_outer (U.core_inner hp))).1
  rw [mem_closedBall,Prod.dist_eq] at h
  exact max_le_iff.mp h

/-- Uniform coefficient bound.
Use continuity on the finite collection of compact disks. -/
theorem direction_bound (hn : s.Nonempty) (he : Direction e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U ∈ s, ∀ z ∈ full U, |A.pull U.b z e| ≤ B := by
  have h (U : Box A) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ full U, |A.pull U.b z e| ≤ B := by
    have hg := U.adapted.continuous_coefficients (I := labels U) (J := labels U)
      (fun _ hz => U.outer (full_outer hz))
    have hc : ContinuousOn (fun z => A.pull U.b z e) (full U) := by
      rcases he with rfl|rfl
      · exact hg.first
      exact hg.second
    have hh : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
    obtain ⟨x,_,hx⟩ := (full_compact U).exists_isMaxOn ⟨(0,0),hh,hh⟩ hc.abs
    exact ⟨_,abs_nonneg (A.pull U.b x e),fun _ hz => hx hz⟩
  choose B hB hb using h
  obtain ⟨V,_,hv⟩ := Finset.exists_max_image s B hn
  exact ⟨B V,hB V,fun U hU z hz => (hb U _ hz).trans (hv U hU)⟩

end Flows.Anosov.Relative
