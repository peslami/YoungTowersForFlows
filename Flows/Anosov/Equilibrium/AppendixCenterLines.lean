module

public import Flows.Anosov.Equilibrium.AppendixCenterSegment

/-! # Complete unit speed lines containing the two center arcs -/

@[expose] public section
open Set Metric
noncomputable section
namespace Flows.Anosov.Flow
open Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {U : Passage.Box A}

/-- Full unstable line at any stable label.
Pass to arclength on the longer segment and extend across both endpoints
of the prescribed label interval. -/
theorem horizontal_line {y : ℝ} (hy : y ∈ labels U) :
    ∃ (γ : ℝ → M) (p : ℝ → ℝ), A.RegularCurve γ ∧ (∀ z, A.arcSpeed γ z = 1) ∧
      ContinuousOn p (labels U) ∧ InjOn p (labels U) ∧
      ∀ x ∈ labels U, γ (p x) = (outer_origin U).oU x y := by
  obtain ⟨r,hr,h⟩ := horizontal_segment hy
  obtain ⟨d,hd,g⟩ := uniform_units A
  obtain ⟨σ,he,hu⟩ := h.normalized
  let p := A.arcCoord (fun x => (outer_origin U).oU x y) (-r)
  have hi : Icc (-(2*U.r)) (2*U.r) ⊆ Icc (-r) r :=
    Icc_subset_Icc (neg_le_neg hr.le) hr.le
  have hh : -(2*U.r) ≤ 2*U.r := by linarith [U.pos]
  have ha := hi (left_mem_Icc.mpr hh)
  have hb := hi (right_mem_Icc.mpr hh)
  have hx := h.coord_strict.monotoneOn ha hb hh
  have hl : 0 < p (-(2*U.r)) := by
    have ht := h.coord_strict (left_mem_Icc.mpr h.lt.le) ha (neg_lt_neg hr)
    simpa [p,arcCoord] using ht
  have hw := h.coord_strict hb (right_mem_Icc.mpr h.lt.le) hr
  obtain ⟨γ,hγ,hg,hs⟩ := g.complete hd hx (γ := σ)
    (fun _ ht => hu _ ⟨hl.trans_le ht.1,ht.2.trans_lt hw⟩)
  have hj : labels U = Icc (-(2*U.r)) (2*U.r) := by
    ext z
    rw [labels,mem_closedBall,Real.dist_eq,sub_zero,abs_le,mem_Icc]
  refine ⟨γ,p,hg,hs,h.coord_continuous.mono (hj ▸ hi),
    h.coord_strict.injOn.mono (hj ▸ hi),?_⟩
  intro x hz
  rw [hj] at hz
  exact (hγ (show p x ∈ Icc (p (-(2*U.r))) (p (2*U.r)) from
    ⟨h.coord_strict.monotoneOn ha (hi hz) hz.1,h.coord_strict.monotoneOn (hi hz) hb hz.2⟩)).trans
    (he _ (hi hz))

/-- Full unstable line through the box.
Pass to arclength on the longer segment and extend across both endpoints
of the prescribed label interval. -/
theorem center_line (U : Passage.Box A) :
    ∃ (γ : ℝ → M) (p : ℝ → ℝ), A.RegularCurve γ ∧ (∀ z, A.arcSpeed γ z = 1) ∧
      ContinuousOn p (labels U) ∧ ∀ x ∈ labels U, γ (p x) = (outer_origin U).oU x 0 := by
  obtain ⟨γ,p,hg,hu,hp,_,he⟩ := horizontal_line (U := U) (y := 0)
    (mem_closedBall_self (by linarith [U.pos]))
  exact ⟨γ,p,hg,hu,hp,he⟩

/-- Reversed center.
With the first label fixed at zero the reversed unstable origin is the stable center arc. -/
theorem reverse_center {y : ℝ} (hy : y ∈ labels U) :
    (outer_origin (exchange U)).oU y 0 = (outer_origin U).oU 0 y := by
  have hz : (0:ℝ) ∈ labels U := mem_closedBall_self (by linarith [U.pos])
  change A.act (-((A.backward.coefficients (reverseBox U.b)).unstableOrigin 0 0 0 y 0))
    (disk (reverseBox U.b) (y,0)) =
    A.act ((A.coefficients U.b).unstableOrigin 0 0 0 0 y) (disk U.b (0,y))
  rw [reverse_disk]
  simp [Circulation.Form.unstableOrigin,swapped_horizontal (reverse_disk U.b) hz hz hy]

/-- Full stable line through the box.
Apply the same parametrization theorem to the reversed flow. -/
theorem stable_center_line (U : Passage.Box A) :
    ∃ (γ : ℝ → M) (p : ℝ → ℝ), A.backward.RegularCurve γ ∧
      (∀ z, A.backward.arcSpeed γ z = 1) ∧ ContinuousOn p (labels U) ∧
      ∀ y ∈ labels U, γ (p y) = (outer_origin U).oU 0 y := by
  obtain ⟨γ,p,hg,hu,hp,he⟩ := center_line (exchange U)
  exact ⟨γ,p,hg,hu,hp,fun y hy => (he _ hy).trans (reverse_center hy)⟩

end Flows.Anosov.Flow
