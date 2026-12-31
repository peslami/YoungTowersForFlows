import Flows.Billiards3D.Rectangles.SmallCover
import Flows.Billiards3D.Exchange.ExchangeTable

/-! # SmallJoinBound -/

open Billiard3D Real Set Filter
open scoped Topology
noncomputable section
namespace Flows.Billiards3D.Section
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {β a K D e C lam : ℝ}

/-- Joining at a block point represented
by its future and past coordinates. -/
def Block.joinBound (A : Block S) (D : ℝ) :=
  ∀ p q : A.I × A.J, dist (A.point (q.1,p.2)) (A.point p) ≤ D * dist (A.point p) (A.point q)

/-- The geometric joining bound applies to the
actual product coordinates by uniqueness of the joined orbit. -/
theorem join_table [BorelSpace M] (hT : T.FiniteHorizon) (S : Projection T M) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β ≤ b → ∀ (n₀ : ℕ),
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℕ in atTop, ∀ (z : Orbit T) {C lam : ℝ}
        (d : Coded S z β n₀ N C lam) (H : d.block.I × d.block.J → ℝ) {K : ℝ},
        d.block.Q1 H K → d.block.joinBound D := by
  obtain ⟨b,hb,h⟩ := product_table (M := M) hT
  refine ⟨b,hb,fun β hβ hl n₀ => ?_⟩
  obtain ⟨n,D,hD,hu⟩ := h β hβ hl n₀ S
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop (2*n₀)] with N hn hN
  intro z C lam d H K h₁ p q
  obtain ⟨v,_,hp,hq,hv,_⟩ := hu N hn hN z _ _ (d.inQ p) (d.inQ q)
  obtain ⟨_,_,he⟩ := Polygon.unique_section hT S hp hq
    (h₁.2.1 p.2 p.1 q.1) (h₁.1 q.1 q.2 p.2)
  rw [← he 0,d.block.orbit_point,d.block.orbit_point,d.block.orbit_point] at hv
  exact hv

/-- Lattice translations preserve the velocity
component of a collision state. -/
theorem velocity_lower (hT : T.FiniteHorizon) (S : Projection T M) (w u : Orbit T) :
    ‖dv w u 0‖ ≤ dist (w.point S 0) (u.point S 0) := by
  rw [dist_comm,Orbit.point,Orbit.point,S.metric _ (u.in_model hT _) _ (w.in_model hT _)]
  apply le_ciInf
  intro a
  rw [shifted_distance hT]
  exact le_max_right _ _

end Flows.Billiards3D.Section
