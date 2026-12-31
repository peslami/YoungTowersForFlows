module

public import Flows.Anosov.Passages.PassageCoordinate

/-! # Volume density in the adapted chart -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Passage
open Flow Flow.Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M]
    {A : Flow M} {b c : Chart M} {p : M} {V : Volume M} {T J : ℝ}
    {z : Coordinates}

/-- Reference volume.
Require nonvanishing on frames and continuity along continuous tangent vectors. -/
structure Reference (A : Flow M) (V : Volume M) : Prop where
  nonzero : ∀ p : M, ∀ v : Fin 3 → TangentSpace I₃ p, LinearIndependent ℝ v → V p v ≠ 0
  continuous : letI := A.smooth; ∀ (g : Coordinates → M) (v : Fin 3 → ∀ x, TangentSpace I₃ (g x))
    (x : Coordinates), ContinuousAt g x →
    (∀ i, ContinuousAt (fun z => (⟨g z,v i z⟩ : TangentBundle I₃ M)) x) →
    ContinuousAt (fun z => V (g z) (fun i => v i z)) x

/-- Coordinate frame.
Lift the three coordinate directions by the inverse chart derivative. -/
def frame (b : Chart M) (z : Coordinates) (i : Fin 3) :=
  mfderiv Iᶜ I₃ b.symm z (![(0,1),((1,0),0),((0,1),0)] i)

/-- Chart density.
Evaluate the absolute volume on the coordinate frame. -/
def chartDensity (V : Volume M) (b : Chart M) (z : Coordinates) :=
  |V (b.symm z) (frame b z)|

/-- Independence of the lifted frame.
Apply the chart derivative to test a linear relation. -/
theorem frame_independent (hb : A.Adapted b) (hz : z ∈ b.target) :
    LinearIndependent ℝ (frame b z) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  let L := mfderiv I₃ Iᶜ b (b.symm z)
  have he (i : Fin 3) : L (frame b z i) = ![(0,1),((1,0),0),((0,1),0)] i := hb.right hz _
  have hh := congrArg L hg
  rw [map_sum,map_zero] at hh
  simp only [map_smul,he,Fin.sum_univ_three] at hh
  change g 0 • ((0,1):Coordinates) + g 1 • (((1,0),0):Coordinates) + g 2 • (((0,1),0):Coordinates) = (0:Coordinates) at hh
  fin_cases i
  · simpa using congrArg Prod.snd hh
  · simpa using congrArg (fun u : Coordinates => u.1.1) hh
  · simpa using congrArg (fun u : Coordinates => u.1.2) hh

/-- Equality of the densities.
Identify the lifted vectors with the generator and the horizontal representatives. -/
theorem density_eq (V : Volume M) (hb : A.Adapted b) (hp : p ∈ b.source) :
    density V hb hp = chartDensity V b (b p) := by
  suffices ∀ z ∈ b.target, ∀ h : b.symm z ∈ b.source,
      density V hb h = chartDensity V b z by
    have h := this (b p) (b.map_source hp)
    rw [b.left_inv hp] at h
    exact h hp
  intro z hz h
  have he : ![A.X (b.symm z),axis hb h (1,0),axis hb h (0,1)] = frame b z := by
    funext i
    apply hb.injective h
    have hh (j) : chartVector b (b.symm z) (frame b z j) =
        ![(0,1),((1,0),0),((0,1),0)] j := hb.right hz _
    rw [hh]
    fin_cases i
    · exact generator hb h
    · exact axis_eq hb h _
    · exact axis_eq hb h _
  unfold density area chartDensity
  rw [he]

end Flows.Anosov.Passage
