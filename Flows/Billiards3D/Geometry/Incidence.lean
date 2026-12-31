import Flows.Billiards3D.Geometry.Chord

/-! # Uniform incidence along a bilateral orbit -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Orbit

/-- For Lemma 19.1. Uniform incidence.
Apply the CCL mild tangency theorem at each outgoing collision. -/
theorem incidence {T : Table} (hT : T.FiniteHorizon) : Incidence T := by
  obtain ⟨c,hc,_,m,h⟩ := Table.mild_tangency hT
  refine ⟨m+1,by omega,c,hc,fun w i => ?_⟩
  obtain ⟨j,hj,hj',k,u,hs,he⟩ :=
    h (w.col i) (Table.M_subset_Omega (Table.MPos_subset_M (w.outgoing i))) 0
  rw [w.iterate] at hs he
  have hb : w.ball (i+j) = (k,u) := Table.obstacle_unique (w.sphere _) hs
  refine ⟨i+j,by omega,by omega,?_⟩
  unfold cosine normal radial radius
  rw [hb]
  exact he

end Flows.Billiards3D.Section.Orbit

namespace Flows.Billiards3D.Section

/-- distance and endpoint estimates under finite horizon.
The three estimates have a common rate and prefactor. -/
theorem pair_rates {T : Table} (hT : T.FiniteHorizon) :
    ∃ C lam, PairRates T C lam :=
  pair_rates_of_incidence hT (Orbit.incidence hT)

end Flows.Billiards3D.Section
