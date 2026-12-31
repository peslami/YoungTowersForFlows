module

public import Flows.Anosov.Plante.PlanteAtlasLevel

/-! # Coordinates on an integer slice -/

@[expose] public section
open Manifold Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral} {b : Chart M} {i : ι} {p : M}

/-- Existence of a point.
Every orbit passes through the integer level. -/
theorem inhabited (G : F.Integral) : (G.level 0).Nonempty := by
  let := A.connected
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨x,hx,_⟩ := G.reaches p
  exact ⟨x,hx⟩

section
open Transverse
variable (d : G.Transverse)
    {u : ℝ × ℝ} {x : G.level 0}

/-- Horizontal domain.
Intersect the target of the ambient chart with the specified plane. -/
def Transverse.domain : Set (ℝ × ℝ) := {u | (u,(d.n:ℝ)) ∈ d.e.target}

/-- Openness of the domain.
Take the preimage along the horizontal inclusion. -/
theorem Transverse.open_domain : IsOpen d.domain :=
  d.e.open_target.preimage (continuous_id.prodMk continuous_const)

/-- Membership in the section.
Apply the inverse chart on the specified plane. -/
theorem Transverse.point_level (hu : u ∈ d.domain) : d.e.symm (u,(d.n:ℝ)) ∈ G.level 0 := by
  rw [d.level _ (d.e.map_target hu),d.e.right_inv hu]

open scoped Classical in
/-- Parametrization of a slice.
Extend off the domain by a fixed point of the section. -/
def Transverse.point (u : ℝ × ℝ) : G.level 0 :=
  if h : u ∈ d.domain then ⟨d.e.symm (u,(d.n:ℝ)),d.point_level h⟩
  else ⟨G.inhabited.choose,G.inhabited.choose_spec⟩

/-- Parametrization formula.
Use the inverse ambient chart on the domain. -/
theorem Transverse.point_eq (hu : u ∈ d.domain) : (d.point u).val = d.e.symm (u,(d.n:ℝ)) := by
  rw [point,dite_eq_left hu]

/-- Regularity of the parametrization.
Differentiate the inverse chart along the slice. -/
theorem Transverse.point_regular (hu : u ∈ d.domain) :
    ContMDiffAt I₂ I₃ 1 (fun v => (d.point v).val) u := by
  have h : ContDiffAt ℝ 1 (fun v : ℝ × ℝ => (v,(d.n:ℝ))) u :=
    contDiffAt_id.prodMk contDiffAt_const
  apply ((d.inverse (u,d.n) hu).comp u h.contMDiffAt).congr_of_eventuallyEq
  filter_upwards [d.open_domain.mem_nhds hu] with v hv
  exact d.point_eq hv

/-- Continuity in the section.
Use the topology induced by the ambient manifold. -/
theorem Transverse.point_continuous (hu : u ∈ d.domain) : ContinuousAt d.point u :=
  tendsto_subtype_rng.mpr (d.point_regular hu).continuousAt.tendsto

/-- Coordinates on the section.
The last coordinate is the fixed integer. -/
theorem Transverse.on_level (hx : x.val ∈ d.e.source) : d.e x.val = ((d.box x.val).1,(d.n:ℝ)) :=
  Prod.ext (d.same _ hx) ((d.level _ hx).mp x.property)

/-- Chart of the section.
Use the horizontal coordinates and the parametrization of the slice. -/
def Transverse.chart : OpenPartialHomeomorph (G.level 0) (ℝ × ℝ) where
  toFun x := (d.box x.val).1
  invFun := d.point
  source := Subtype.val ⁻¹' d.e.source
  target := d.domain
  open_source := d.e.open_source.preimage continuous_subtype_val
  open_target := d.open_domain
  map_source' x hx := by
    change ((d.box x.val).1,(d.n:ℝ)) ∈ d.e.target
    rw [← d.on_level hx]
    exact d.e.map_source hx
  map_target' u hu := by
    change (d.point u).val ∈ d.e.source
    rw [d.point_eq hu]
    exact d.e.map_target hu
  left_inv' x hx := by
    apply Subtype.ext
    have hu : (d.box x.val).1 ∈ d.domain := by
      change ((d.box x.val).1,(d.n:ℝ)) ∈ d.e.target
      rw [← d.on_level hx]
      exact d.e.map_source hx
    rw [d.point_eq hu,← d.on_level hx,d.e.left_inv hx]
  right_inv' u hu := by
    have he : d.e (d.point u).val = (u,(d.n:ℝ)) := by
      rw [d.point_eq hu,d.e.right_inv hu]
    have hp : (d.point u).val ∈ d.e.source := by
      rw [d.point_eq hu]
      exact d.e.map_target hu
    exact (d.same _ hp).symm.trans (congrArg Prod.fst he)
  continuousOn_toFun := fun _ hx =>
    ((d.box.continuousAt (d.inside hx)).comp continuousAt_subtype_val).fst.continuousWithinAt
  continuousOn_invFun := fun _ hu => (d.point_continuous hu).continuousWithinAt

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral
