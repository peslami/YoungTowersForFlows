module

public import Flows.Anosov.Visits.VisitsInTerminal

/-! # Local product data on a disk -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

/-- Outer labels.
Project the closed outer box to its first two coordinates. -/
theorem outer_labels (U : Passage.Box A) :
    MapsTo Prod.fst (closedBall (0:Coordinates) (2*U.r)) (labels U ×ˢ labels U) := by
  intro z hz
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq] at hz
  exact max_le_iff.mp (max_le_iff.mp hz).1

/-- Disk points.
Check that all outer labels at zero height are in the chart. -/
theorem labels_target (U : Passage.Box A) (z : ℝ × ℝ) (hz : z ∈ labels U ×ˢ labels U) :
    (z,(0:ℝ)) ∈ U.b.target := by
  apply U.outer
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  exact max_le (max_le hz.1 hz.2) (by change dist (0:ℝ) 0 ≤ _; rw [dist_self]; linarith [U.pos])

/-- Origin at a given pair of labels.
Choose strong coordinates centered at the given point on the disk. -/
def disk_origin (U : Passage.Box A) {x y : ℝ} (hx : x ∈ labels U) (hy : y ∈ labels U) :
    Heights A U.b where
  adapted := U.adapted
  I := labels U
  J := labels U
  first := (convex_closedBall _ _).ordConnected
  second := (convex_closedBall _ _).ordConnected
  target := labels_target U
  a := x
  d := y
  h := 0
  ha := hx
  hd := hy
  start := labels_target U _ ⟨hx,hy⟩

/-- Central origin.
Use the center of the disk for both labels. -/
def outer_origin (U : Passage.Box A) : Heights A U.b :=
  disk_origin U (x := 0) (y := 0) (mem_closedBall_self (by linarith [U.pos]))
    (mem_closedBall_self (by linarith [U.pos]))

variable [MeasurableSpace M] {μ : Measure M}

/-- Measured box.
Collect time disintegration, transverse density and both interval estimates. -/
structure MeasuredBox (μ : Measure M) (U : Passage.Box A) where
  m : Measure (ℝ × ℝ)
  ν : Measure ℝ
  σ : Measure ℝ
  finite : IsFiniteMeasure m
  first : IsFiniteMeasure ν
  second : IsFiniteMeasure σ
  inside : InBox μ U.b m
  H : ℝ × ℝ → ℝ
  c : ℝ
  C : ℝ
  horizontal : IntervalBounds ν (labels U)
  vertical : IntervalBounds σ (labels U)
  density : Density m ν σ (labels U) (labels U) H c C

/-- Product chart in the core.
Restrict the transverse rectangle to open intervals. -/
def MeasuredBox.product (B : MeasuredBox μ U) {p : M} (hp : p ∈ U.core) :
    ProductChart A μ p where
  b := U.b
  adapted := U.adapted
  source := hp.1
  m := B.m
  ν := B.ν
  σ := B.σ
  finite := B.finite
  first := B.first
  second := B.second
  time := B.inside
  I := ball 0 U.r
  J := ball 0 U.r
  firstOpen := isOpen_ball
  secondOpen := isOpen_ball
  labels := by
    have h : U.b p ∈ ball 0 U.r := hp.2
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at h
    exact max_lt_iff.mp (max_lt_iff.mp h).1
  H := B.H
  c := B.c
  C := B.C
  density := by
    have hl : ball (0:ℝ) U.r ⊆ labels U :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [U.pos]))
    exact smaller_density B.density hl hl

/-- Product charts over the whole manifold.
Use the covering by cores. -/
theorem covered_product (B : ∀ U ∈ P.s, MeasuredBox μ U) (p : M) :
    Nonempty (ProductChart A μ p) := by
  obtain ⟨U,hU,hp⟩ := P.cover p
  exact ⟨(B U hU).product hp⟩

end Flows.Anosov.Visits
