module

public import Flows.Anosov.Equilibrium.AppendixLabelInverse

/-! # Bi-Lipschitz labels on the center arcs -/

@[expose] public section
open Set Filter Real Metric MeasureTheory
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D : LeafDistance A ℝ a} {U : Passage.Box A} {p H : ℝ → ℝ}

/-- Both distance bounds on the closed label interval.
The mean value theorem uses derivative bounds only at interior points. -/
theorem UnitLine.labels_chart (h : D.UnitLine) (hp : ContinuousOn p (labels U))
    (hH : ContinuousOn H (labels U)) (hb : ∀ x ∈ labels U, |H x| ≤ 2)
    (hg : ∀ y ∈ labels U, D.point (p y) = A.act (H y) (disk U.b (y,0))) :
    ∃ l L, LabelArc p (labels U) l L := by
  obtain ⟨l,L,hl,hL,g⟩ := h.inverse_bounds hp hH hb hg
  have hi : OrdConnected (labels U) := convex_iff_ordConnected.mp (convex_closedBall _ _)
  refine ⟨l,L,hl,hL,hi,isCompact_closedBall _ _,?_⟩
  have hh (x) (hx : x ∈ labels U) (y) (hy : y ∈ labels U) (hxy : x < y) :
      l * dist x y ≤ dist (p x) (p y) ∧ dist (p x) (p y) ≤ L * dist x y := by
    have hs : Ioo x y ⊆ interior (labels U) :=
      interior_maximal (Ioo_subset_Icc_self.trans (hi.out hx hy)) isOpen_Ioo
    obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope p hxy (hp.mono (hi.out hx hy))
      (fun w hw => (g _ (hs hw)).1.differentiableWithinAt)
    have hu := (g _ (hs hz)).2
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hxy)] at hu
    rw [dist_comm,dist_comm (p x),Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hxy)]
    exact ⟨(le_div_iff₀ (sub_pos.mpr hxy)).mp hu.1,(div_le_iff₀ (sub_pos.mpr hxy)).mp hu.2⟩
  intro x hx y hy
  rcases lt_trichotomy x y with hxy|rfl|hxy
  · exact hh _ hx _ hy hxy
  · simp
  rw [dist_comm,dist_comm (p x)]
  exact hh _ hy _ hx hxy

/-- Continuity of the correcting time.
Read the height of the shifted disk at height zero. -/
theorem height_continuous (U : Passage.Box A) :
    ContinuousOn (Function.uncurry (outer_origin U).u) (labels U ×ˢ labels U) := by
  have hs := (continuous_shifts (outer_origin U)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).1
  have hc := hs.comp (f := fun z : ℝ × ℝ => (z,(0:ℝ)))
    (continuous_id.prodMk continuous_const).continuousOn
    (show MapsTo _ (labels U ×ˢ labels U) _ from fun _ hz => ⟨hz,mem_univ _⟩)
  apply hc.snd.congr
  intro z _
  simp [shiftHeight]

/-- Unstable center labels.
A continuous lifting of the center arc already gives the two metric bounds. -/
theorem UnitLine.first_chart (h : D.UnitLine) (hp : ContinuousOn p (labels U))
    (hg : ∀ x ∈ labels U, D.point (p x) = (outer_origin U).oU x 0) :
    ∃ l L, LabelArc p (labels U) l L := by
  have hz : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  exact h.labels_chart hp ((height_continuous U).comp (f := fun x => (x,0))
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hz⟩))
    (fun _ hx => (outer_times hx hz).1) hg

/-- Stable center labels.
Reflect the height and exchange the spatial labels before reading the inverse. -/
theorem second_chart {E : LeafDistance A.backward ℝ a} (h : E.UnitLine)
    (hp : ContinuousOn p (labels U))
    (hg : ∀ y ∈ labels U, E.point (p y) = (outer_origin U).oU 0 y) :
    ∃ l L, LabelArc p (labels U) l L := by
  have hz : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  apply h.labels_chart (U := exchange U) (H := fun y => -(outer_origin U).u 0 y) hp
  · exact ((height_continuous U).comp (f := fun y => (0,y))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hz,hy⟩)).neg
  · intro y hy
    rw [abs_neg]
    exact (outer_times hz hy).1
  intro y hy
  rw [hg _ hy]
  change _ = A.act (- -(outer_origin U).u 0 y) (disk (reverseBox U.b) (y,0))
  rw [reverse_disk,neg_neg]
  rfl

end Flows.Anosov.Flow.LeafDistance
