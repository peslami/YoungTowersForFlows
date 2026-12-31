module

public import Flows.Anosov.Plante.PlantePlaneSign

/-! # Rigidity of coordinate distances -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Plane

/-- Equality up to reflection.
Resolve an absolute value equality. -/
theorem reflected {x y : ℝ} (h : |x| = |y|) : x = y ∨ x = -y :=
  abs_eq_abs.mp h

/-- Rigidity on the line.
Use distances from two points to determine a consistent sign. -/
theorem rigid_line {X : Type} {S : Set X} {f g : X → ℝ} {x : X} (hx : x ∈ S)
    (h : ∀ y ∈ S, ∀ z ∈ S, dist (g y) (g z) = dist (f y) (f z)) :
    ∃ b : Bool, ∀ y ∈ S, g y - g x = mirror b (f y - f x) := by
  have he (y) (hy : y ∈ S) (z) (hz : z ∈ S) :
      g y - g z = f y - f z ∨ g y - g z = -(f y - f z) :=
    reflected (by simpa only [Real.dist_eq] using h y hy z hz)
  by_cases hs : ∀ y ∈ S, g y - g x = f y - f x
  · exact ⟨false,hs⟩
  push Not at hs
  obtain ⟨y,hy,hh⟩ := hs
  have hm := (he y hy x hx).resolve_left hh
  refine ⟨true,fun z hz => ?_⟩
  change g z - g x = -(f z - f x)
  rcases he z hz x hx with h₁|h₁
  · rcases he z hz y hy with h₂|h₂
    · exact (hh (by linarith)).elim
    linarith
  exact h₁

/-- Coordinate rigidity.
Apply rigidity independently to the two coordinate functions. -/
theorem rigid {X : Type} {S : Set X} {f g : X → E} {x : X} (hx : x ∈ S)
    (h : ∀ y ∈ S, ∀ z ∈ S, dist (g y).1 (g z).1 = dist (f y).1 (f z).1)
    (k : ∀ y ∈ S, ∀ z ∈ S, dist (g y).2 (g z).2 = dist (f y).2 (f z).2) :
    ∃ s : Sign, ∀ y ∈ S, g y - g x = flip s (f y - f x) := by
  obtain ⟨a,ha⟩ := rigid_line (f := fun y => (f y).1) (g := fun y => (g y).1) hx h
  obtain ⟨b,hb⟩ := rigid_line (f := fun y => (f y).2) (g := fun y => (g y).2) hx k
  exact ⟨(a,b),fun y hy => Prod.ext (ha y hy) (hb y hy)⟩

/-- Centered atlas.
Choose inverse charts with uniform radius and signed translations on overlaps. -/
structure Centered (X : Type) [MetricSpace X] where
  chart : X → OpenPartialHomeomorph E X
  r : ℝ
  pos : 0 < r
  domain : ∀ x, ball 0 r ⊆ (chart x).source
  origin : ∀ x, chart x 0 = x
  overlap : ∀ x y u v, u ∈ (chart x).source → v ∈ (chart y).source →
    chart x u = chart y v →
    ∃ s : Sign, ∀ᶠ t in 𝓝 (0:E), chart x (u+t) = chart y (v+flip s t)

end Flows.Anosov.Plane
