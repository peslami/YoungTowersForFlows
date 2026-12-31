import Flows.Billiards3D.Visits.VisitAllTests
import Flows.Billiards3D.Visits.VisitContraction

/-! # VisitContracting -/

open Billiard3D Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table}

/-- Choose the two contraction constants before
the return spacing. The coded block with Q3 and Q5 also satisfies
Q2 for every iterate starting at zero. -/
theorem contracting_blocks (hT : T.FiniteHorizon) :
    ∃ C lam : ℝ, PairRates T C lam ∧ ∀ β : ℝ, 0 < β → β < lam/2 →
      ∃ c γ K : ℝ, 0 < c ∧ 0 < γ ∧ γ ≤ lam ∧ 1 ≤ K ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          d.block.Q2 (lam/2) K ∧ d.block.Spaced k ∧ ∃ B : ℝ, 1 ≤ B ∧ d.block.Q5 γ c B := by
  obtain ⟨C,lam,hp,h⟩ := finite_tests hT
  refine ⟨C,lam,hp,fun β hβ hb => ?_⟩
  obtain ⟨c,γ,hc,hg,hr,n₀,hn,z,hz,he⟩ := h β hβ hb
  obtain ⟨K,hk,hk'⟩ := hp.coded_contraction hT (periodic hT) n₀
    (show β ≤ lam by linarith only [hb,hβ])
  refine ⟨c,γ,K,hc,hg,hr,hk,n₀,hn,z,hz,fun k => ?_⟩
  filter_upwards [he k] with N hN
  obtain ⟨d,hd⟩ := hN
  exact ⟨d,hk' d,hd⟩

end Flows.Billiards3D.Section
