module

public import Flows.Anosov.Plante.PlantePlaneFixed

/-! # Period action in integral coordinates -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
section
open Lift
variable {D : G.Development} (L : D.Lift)

/-- Integer endomorphism.
Write the lifted action in the chosen basis. -/
def Lift.matrix : Torus.L →+ Torus.L :=
  D.integer.symm.toAddMonoidHom.comp (L.action.comp D.integer.toAddMonoidHom)

/-- Lift in standard coordinates.
Conjugate by the real change of coordinates. -/
def Lift.conjugate : E → E := D.plane.symm ∘ L.H ∘ D.plane

/-- Projection identity.
Identify the return with the projection of the conjugated map. -/
theorem Lift.intertwines (u : E) :
    D.standard (L.conjugate u) = G.moveInt L.n (D.standard u) := by
  simp only [standard,conjugate,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,L.over]

/-- Lattice equivariance.
Use compatibility of the real and integer coordinate changes. -/
theorem Lift.equivariant (u : E) (z : Torus.L) :
    L.conjugate (u+Torus.lattice z) = L.conjugate u + Torus.lattice (L.matrix z) := by
  apply D.plane.injective
  have he : D.integer (L.matrix z) = L.action (D.integer z) :=
    D.integer.apply_symm_apply _
  simp only [conjugate,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,map_add,
    integer_plane,L.translate,he]

/-- Absence of fixed vectors.
Transfer triviality of fixed periods to the integer lattice. -/
theorem Lift.matrix_fixed {z : Torus.L} (h : L.matrix z = z) : z = 0 := by
  apply D.integer.injective
  rw [map_zero]
  apply L.fixed
  have he : D.integer (L.matrix z) = L.action (D.integer z) := D.integer.apply_symm_apply _
  rw [h] at he
  exact he.symm

/-- Matrix entries.
Evaluate the endomorphism on integer combinations of generators. -/
theorem Lift.entries (m k : ℤ) :
    let u := L.matrix (1,0)
    let v := L.matrix (0,1)
    L.matrix (m,k) = (u.1*m+v.1*k,u.2*m+v.2*k) := by
  have he : ((m,k) : Torus.L) = m • ((1,0) : Torus.L) + k • ((0,1) : Torus.L) := by
    ext <;> simp
  rw [he,map_add,map_zsmul,map_zsmul]
  ext <;> simp [mul_comm]

/-- Nonvanishing determinant after subtraction of the identity.
A singular difference would give a nonzero fixed integer vector. -/
theorem Lift.determinant :
    let u := L.matrix (1,0)
    let v := L.matrix (0,1)
    (u.1-1)*(v.2-1)-v.1*u.2 ≠ 0 := by
  let a := (L.matrix (1,0)).1
  let b := (L.matrix (0,1)).1
  let c := (L.matrix (1,0)).2
  let d := (L.matrix (0,1)).2
  change (a-1)*(d-1)-b*c ≠ 0
  intro h
  have fixed (m k : ℤ) (h₁ : a*m+b*k = m) (h₂ : c*m+d*k = k) :
      m = 0 ∧ k = 0 := by
    have he := L.matrix_fixed ((L.entries m k).trans (Prod.ext h₁ h₂))
    exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩
  have h₁ := fixed b (1-a) (by ring) (by linear_combination -h)
  have h₂ := fixed (1-d) c (by linear_combination -h) (by ring)
  have h₃ := fixed 1 0 (by linarith [h₁.2]) (by linarith [h₂.2])
  exact one_ne_zero h₃.1

end
end Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
