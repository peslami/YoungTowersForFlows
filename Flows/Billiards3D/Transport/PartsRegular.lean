import Flows.Billiards3D.Transport.PartsProducts
import Flows.Billiards3D.Transport.AngularRegular

/-! # Angular products in the final coordinates of a regular itinerary -/

open Billiard3D MeasureTheory Set Filter Topology
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Chart
open Angular
variable {T : Table} {P : Params} {D : Set E2} {L ν C : ℝ}

/-- One regular impact in final coordinates.
The inputs are states and curvatures before reflection and
states on the outgoing front. All three comparisons are made
in the final chart. The parameter d measures inverse contraction. -/
def Impact (T : Table) (P : Params) (D : Set E2) (L d : ℝ) (N : E2 → End3) :=
  ∃ (i : Fin T.k) (o : E3) (X : E2 → E3 × E3) (K : E2 → End3) (Y : E2 → E3 × E3),
    (∀ u ∈ D, ∃ j : Hit o (T.radius i) (X u),
      ‖(X u).2‖ = 1 ∧ ⟪(X u).2,j.normal⟫ < 0 ∧ j.τ ∈ Icc P.sf P.τmax ∧
      ‖K u‖ ≤ P.Z ∧ (∀ v, 0 ≤ ⟪v,K u v⟫) ∧ (∀ v w, ⟪K u v,w⟫ = ⟪v,K u w⟫) ∧
      K u (X u).2 = 0 ∧ (∀ v, ⟪v,(X u).2⟫ = 0 → P.a * ‖v‖^2 ≤ ⟪v,K u v⟫) ∧
      Y u = exit P j ∧ N u = normal (T.radius i)⁻¹ j.normal (X u).2 j.τ P.sf (K u)) ∧
    ∀ u ∈ D, ∀ v ∈ D, ‖Y u-Y v‖ ≤ L*(d*‖u-v‖) ∧
      ‖X u-X v‖ ≤ L*(d*‖u-v‖) ∧ ‖K u-K v‖ ≤ L*(d*‖u-v‖)

/-- Norm of a normal factor on a regular branch. -/
theorem Impact.norm {d : ℝ} {N : E2 → End3} (h : Impact T P D L d N)
    {u : E2} (hu : u ∈ D) : ‖N u‖ ≤ factor P := by
  obtain ⟨i,o,X,K,Y,hj,_⟩ := h
  obtain ⟨j,hp,hi,ht,_,_,hs,hz,hk,_,he⟩ := hj u hu
  rw [he]
  exact (one_step (K := K u) j (T.radius_pos _) hp hi ht hs hz hk).1

/-- Uniform variation after inverse transport. -/
theorem impact_variation (T : Table) (P : Params) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D d N, 0 ≤ d → Impact T P D L d N →
      ∀ u ∈ D, ∀ v ∈ D, ‖N u-N v‖ ≤ C*d*‖u-v‖ := by
  obtain ⟨C,hc,h⟩ := table_lip T P L hL
  refine ⟨C,hc,?_⟩
  rintro D d N hd ⟨i,o,X,K,Y,hj,hm⟩ u hu v hv
  obtain ⟨j,hp,hi,ht,hk,hK,_,_,_,hy,he⟩ := hj u hu
  obtain ⟨j',hp',hi',ht',hk',hK',_,_,_,hy',he'⟩ := hj v hv
  obtain ⟨h₁,h₂,h₃⟩ := hm u hu v hv
  rw [hy,hy'] at h₁
  rw [he,he',mul_assoc]
  exact h i o _ _ j j' _ _ _ (by positivity) hp hp' hi hi'
    (ray_mem j (T.radius_pos _) hp ht hk hK)
    (ray_mem j' (T.radius_pos _) hp' ht' hk' hK') h₁ h₂ h₃

end Flows.Billiards3D.Front.Rotation.Chart
