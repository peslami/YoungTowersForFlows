import Flows.Billiards3D.Visits.VisitMetricTest
import Flows.Billiards3D.Endpoints.EndpointIntegral

/-! # VisitAllTests -/

open Billiard3D Set Filter
noncomputable section
namespace Flows.Billiards3D.Section
open Motion Curvature
variable {T : Table}

/-- Obtain both input integrals directly from finite
horizon, including the incidence estimate for the control constants. -/
theorem angle_bounds (hT : T.FiniteHorizon) : ∃ L : ℝ, 0 < L ∧ AngleBounds T L := by
  obtain ⟨d⟩ := Control.exists_of_incidence hT (Orbit.incidence hT)
  obtain ⟨L,hl,he⟩ := section_integrals hT d
  exact ⟨L,hl,fun m => ⟨sectionProduct T m,sectionReverse T m,
    sectionProduct_measurable T m,sectionReverse_measurable T m,
    fun w => sectionProduct_eq hT w m,fun w => sectionReverse_eq hT w m,he m⟩⟩

/-- Under finite horizon alone choose both rates
before the central cylinder and the minimum return time. The same
coded block satisfies Q3 and the three assertions of Q5. -/
theorem finite_tests (hT : T.FiniteHorizon) :
    ∃ C lam : ℝ, PairRates T C lam ∧ ∀ β : ℝ, 0 < β → β < lam/2 →
      ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ ≤ lam ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          d.block.Spaced k ∧ ∃ B : ℝ, 1 ≤ B ∧ d.block.Q5 γ c B := by
  obtain ⟨L,hl,ha⟩ := angle_bounds hT
  obtain ⟨C,lam,hp,h⟩ := positive_blocks hT
  refine ⟨C,lam,hp,fun β hβ hb => ?_⟩
  obtain ⟨c,γ,hc,hg,hr,ht⟩ := ha.q5 hT hl hp hβ hb
  obtain ⟨n₀,hn,z,hz,he⟩ := h β hβ hb
  refine ⟨c,γ,hc,hg,hr,n₀,hn,z,hz,fun k => ?_⟩
  filter_upwards [he k] with N hN
  obtain ⟨d,hd⟩ := hN
  exact ⟨d,hd,ht d⟩

end Flows.Billiards3D.Section
