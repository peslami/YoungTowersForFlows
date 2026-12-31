module

public import Flows.Anosov.Plante.PlantePlaneRank
public import Flows.Anosov.Plante.PlanteTorus
public import Mathlib.LinearAlgebra.Basis.Fin

/-! # Integral coordinates for the period group -/

@[expose] public section
open Set Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
open Plane
variable {M ι : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : ClockAtlas A ι} {G : F.Integral}
variable (D : G.Development)
open Module

/-- Lattice basis.
Choose two generators using the rank of the real span. -/
def basis : Basis (Fin 2) ℤ D.periods.toIntSubmodule :=
  (Free.chooseBasis ℤ D.periods.toIntSubmodule).reindex (Fintype.equivOfCardEq
    (by rw [← finrank_eq_card_chooseBasisIndex,ZLattice.rank ℝ]
        simp [Plane.E,finrank_prod]))

/-- Integer change of coordinates.
Identify integer pairs with the periods. -/
def integer : Torus.L ≃+ D.periods :=
  ((Basis.finTwoProd ℤ).equiv D.basis (Equiv.refl _)).toAddEquiv

/-- Real change of coordinates.
Use the real basis determined by the lattice basis. -/
def plane : E ≃L[ℝ] E :=
  ((Basis.finTwoProd ℝ).equiv (D.basis.ofZLatticeBasis ℝ _) (Equiv.refl _)).toContinuousLinearEquiv

/-- First basis vector.
Compare the real and integer maps on the first generator. -/
theorem first : D.plane (1,0) = (D.integer (1,0) : E) := by
  rw [← Basis.finTwoProd_zero ℤ,← Basis.finTwoProd_zero ℝ]
  change (Basis.finTwoProd ℝ).equiv _ (Equiv.refl _) _ =
    (((Basis.finTwoProd ℤ).equiv D.basis (Equiv.refl _)) _ : E)
  rw [Basis.equiv_apply,Basis.equiv_apply,Basis.ofZLatticeBasis_apply]

/-- Second basis vector.
Compare the maps on the second generator. -/
theorem second : D.plane (0,1) = (D.integer (0,1) : E) := by
  rw [← Basis.finTwoProd_one ℤ,← Basis.finTwoProd_one ℝ]
  change (Basis.finTwoProd ℝ).equiv _ (Equiv.refl _) _ =
    (((Basis.finTwoProd ℤ).equiv D.basis (Equiv.refl _)) _ : E)
  rw [Basis.equiv_apply,Basis.equiv_apply,Basis.ofZLatticeBasis_apply]

/-- Agreement on lattice points.
Apply additivity to integer combinations. -/
theorem integer_plane (z : Torus.L) :
    D.plane (Torus.lattice z) = (D.integer z : E) := by
  have hz : z = z.1 • ((1,0) : Torus.L) + z.2 • ((0,1) : Torus.L) := by
    ext <;> simp
  rw [hz,map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul,map_add,
    map_zsmul,map_zsmul]
  have h₁ : Torus.lattice (1,0) = (1,0) := by simp [Torus.lattice]
  have h₂ : Torus.lattice (0,1) = (0,1) := by simp [Torus.lattice]
  rw [h₁,h₂,D.first,D.second]
  rfl

/-- Standard parametrization.
Develop after the real change of coordinates. -/
def standard : E → G.level 0 := D.π ∘ D.plane

/-- Periodicity in standard coordinates.
Use agreement of the integer and real coordinate changes. -/
theorem standard_param : Torus.Param D.standard := by
  refine ⟨D.cont.comp D.plane.continuous,fun x z => ?_⟩
  rw [standard,Function.comp_apply,Function.comp_apply,map_add,D.integer_plane]
  exact (D.integer z).property _

/-- Openness of the parametrization.
Compose development with the linear homeomorphism. -/
theorem standard_open : IsOpenMap D.standard :=
  D.opened.comp D.plane.toHomeomorph.isOpenMap

end Flows.Anosov.Flow.Plante.ClockAtlas.Integral.Development
