module

public import Flows.Anosov.Passages.PassageVolume
public import Flows.Anosov.Plante.CircuitCoordinates

/-! # Frames in adapted flow boxes -/

@[expose] public section
open Manifold Set
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b : Chart M} {p : M}

/-- Generator in coordinates.
The generator has only its vertical component in an adapted chart. -/
theorem generator (hb : A.Adapted b) (hp : p ∈ b.source) :
    chartVector b p (A.X p) = (0,1) := by
  have h := hb.right (b.map_source hp) (0,1)
  rw [hb.vertical (u := (b p).1) (t := (b p).2) (b.map_source hp),b.left_inv hp] at h
  exact h

/-- Surjectivity of the chart derivative.
Use the derivative of the inverse chart. -/
theorem onto (hb : A.Adapted b) (hp : p ∈ b.source) :
    Function.Surjective (chartVector b p) := by
  intro v
  have h : ∃ w, chartVector b (b.symm (b p)) w = v :=
    ⟨_,hb.right (b.map_source hp) v⟩
  rwa [b.left_inv hp] at h

/-- Horizontal representative.
Choose the vector with prescribed horizontal components and zero vertical component. -/
def axis (hb : A.Adapted b) (hp : p ∈ b.source) (w : ℝ × ℝ) :
    TangentSpace I₃ p := (onto hb hp (w,0)).choose

/-- Coordinate formula for a representative.
Use the choice of the horizontal lift. -/
theorem axis_eq (hb : A.Adapted b) (hp : p ∈ b.source) (w : ℝ × ℝ) :
    chartVector b p (axis hb hp w) = (w,0) := (onto hb hp (w,0)).choose_spec

/-- Decomposition along the generator.
Remove the vertical component of a vector with prescribed projection. -/
theorem decompose (hb : A.Adapted b) (hp : p ∈ b.source) (v : TangentSpace I₃ p)
    (w : ℝ × ℝ) (a : ℝ) (h : (chartVector b p v).1 = a • w) :
    ∃ s : ℝ, v = a • axis hb hp w + s • A.X p := by
  refine ⟨(chartVector b p v).2,?_⟩
  apply hb.injective hp
  have he (x y : TangentSpace I₃ p) (s : ℝ) :
      chartVector b p (a • x + s • y) = a • chartVector b p x + s • chartVector b p y := by
    unfold chartVector
    rw [map_add,map_smul,map_smul]
    rfl
  rw [he,axis_eq,generator hb hp]
  exact Prod.ext (by simpa using h) (by simp)

/-- Volume form.
Use an alternating trilinear form on each tangent space. -/
abbrev Volume (M : Type) [MetricSpace M] [ChartedSpace Space M] :=
  ∀ p : M, TangentSpace I₃ p [⋀^Fin 3]→ₗ[ℝ] ℝ

/-- Absolute Jacobian.
Test the volume transformation on every triple of tangent vectors. -/
def Jacobian (A : Flow M) (V : Volume M) (T : ℝ) (p : M) (J : ℝ) : Prop :=
  ∀ v : Fin 3 → TangentSpace I₃ p,
    |V (A.act T p) (fun i => mfderiv I₃ I₃ (A.act T) p (v i))| = J * |V p v|

/-- Transverse density.
Evaluate the area of the two coordinate representatives. -/
def density (V : Volume M) (hb : A.Adapted b) (hp : p ∈ b.source) :=
  area (V p) (A.X p) (axis hb hp (1,0)) (axis hb hp (0,1))

end Flows.Anosov.Passage
