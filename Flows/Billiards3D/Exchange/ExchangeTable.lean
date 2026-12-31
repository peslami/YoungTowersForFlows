import Flows.Billiards3D.Exchange.HalfDecay
import Flows.Billiards3D.Geometry.Incidence

/-! # Exchange of itineraries under finite horizon -/

open Set Billiard3D Real

namespace Flows.Billiards3D.Section

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]

/-- For Lemma 20.1. Exchange and decay on each half under finite horizon.
The common rate is chosen before either clearance parameter or the model. -/
theorem exchange_table (hT : T.FiniteHorizon) :
    ∃ C lam, PairRates T C lam ∧ ∀ β : ℝ, 0 < β → β ≤ lam/2 →
      ∀ e : ℝ, 0 < e → ∀ S : Projection T M,
        Polygon.Exchange S β e ∧ Polygon.HalfDecay S β e lam :=
  Polygon.uniform hT (Orbit.incidence hT)

/-- For Lemma 20.3. Closure under exchange including existence on the prescribed set.
The central length threshold is fixed before the itinerary. -/
theorem product_table (hT : T.FiniteHorizon) :
    ∃ b : ℝ, 0 < b ∧ ∀ β : ℝ, 0 < β → β ≤ b → ∀ (n₀ : ℕ) (S : Projection T M),
      ∃ (n : ℕ) (D : ℝ), 0 < D ∧ ∀ N : ℕ, n ≤ N → 2*n₀ ≤ N →
        ∀ z w u : Orbit T, w.InQ z β n₀ N → u.InQ z β n₀ N →
        ∃ v : Orbit T, v.InQ z β n₀ N ∧ Agree w v (Iic 0) ∧ Agree u v (Ici 0) ∧
          dist (v.point S 0) (w.point S 0) ≤ D * dist (w.point S 0) (u.point S 0) ∧
          dist (v.point S 0) (u.point S 0) ≤ D * dist (w.point S 0) (u.point S 0) := by
  obtain ⟨_,lam,hp,h⟩ := exchange_table (M := M) hT
  refine ⟨lam/2,half_pos hp.positive,fun β hβ hb n₀ S => ?_⟩
  exact (h β hβ hb _ (exp_pos (-β*(n₀+1))) S).1.inQ hβ.le

end Flows.Billiards3D.Section
