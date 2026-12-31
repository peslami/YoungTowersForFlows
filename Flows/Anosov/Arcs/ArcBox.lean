module

public import Flows.Anosov.Arcs.ArcCentered

/-! # Strong boxes for individual arc estimates -/

@[expose] public section
open Flows.Framework Set MeasureTheory Real
noncomputable section
namespace Flows.Anosov.Arcs
open Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] {P : BorelFlow M}

/-- Geometry and coordinate measures of a strong box.
The displacement compares two labels at fixed unstable coordinate.
The transverse density is bounded below on the rectangle. -/
structure Box (P : BorelFlow M) extends Family M where
  stableCompact : IsCompact J
  stableConnected : OrdConnected J
  stableWidth : (interior J).Nonempty
  innerCompact : IsCompact inner
  h : ℝ
  height : 0 < h
  inj : InjOn (fun z : Coordinates => P.act z.2 (arc z.1.1 z.1.2))
    ((I ×ˢ J) ×ˢ Ioo (-h) h)
  σ : Measure ℝ
  stableMass : σ univ = 1
  stableFull : σ J = 1
  stableBounds : IntervalBounds σ J
  H : ℝ × ℝ → ℝ
  regular : ∃ K c β : ℝ, 0 < c ∧ β ∈ Ioc (0 : ℝ) 1 ∧ HolderControl H β K ∧
    ∀ z ∈ I ×ˢ J, c ≤ H z
  inverse : ∃ K η : ℝ, 0 < K ∧ η ∈ Ioc (0 : ℝ) 1 ∧
    ∀ x ∈ I, ∀ z ∈ I, ∀ y ∈ J, ∀ v ∈ J, ∀ s ∈ Ioo (-h) h, ∀ t ∈ Ioo (-h) h,
      dist ((x,y),s) ((z,v),t) ≤ K * dist (P.act s (arc x y)) (P.act t (arc z v)) ^ η
  D : ℝ × ℝ → ℝ
  shifts : ∃ K η c : ℝ, 0 < K ∧ η ∈ Ioc (0 : ℝ) 1 ∧ 0 < c ∧ HolderControl D η K ∧
    ∀ x ∈ I, ∀ y ∈ J, ∀ v ∈ J, ∀ t : ℝ, 0 ≤ t →
      dist (P.act (t + D (x,y) - D (x,v)) (arc x y)) (P.act t (arc x v)) ≤
        K * Real.exp (-c*t)

/-- The parameters and image map of the given box. -/
def parameters (b : Box P) : Set Coordinates := (b.I ×ˢ b.J) ×ˢ Ioo (-b.h) b.h

def place (b : Box P) (p : Coordinates) := P.act p.2 (b.arc p.1.1 p.1.2)

end Flows.Anosov.Arcs
