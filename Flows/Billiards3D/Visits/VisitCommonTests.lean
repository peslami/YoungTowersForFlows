import Flows.Billiards3D.Visits.VisitAdjust
import Flows.Billiards3D.Visits.VisitContracting
import Flows.Billiards3D.Visits.VisitLate

/-! # VisitCommonTests -/

open Billiard3D Real Set Filter
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table}

/-- The same coded blocks satisfy Q2, Q3, Q5 and Q8
under finite horizon. The common exponent and the Q2 constant are
fixed before the minimum spacing. -/
theorem late_blocks (hT : T.FiniteHorizon) :
    ∃ C lam : ℝ, PairRates T C lam ∧ ∀ β : ℝ, 0 < β → β < lam/2 →
      ∃ c₅ γ K c : ℝ, 0 < c₅ ∧ 0 < γ ∧ 1 ≤ K ∧ 0 < c ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          ∃ B : ℝ, 1 ≤ B ∧ d.block.Q2 γ K ∧ d.block.Spaced k ∧
            d.block.Q5 γ c₅ B ∧ d.block.Q8 (Motion.flow hT) c B := by
  obtain ⟨C,lam,hp,h⟩ := contracting_blocks hT
  obtain ⟨c,D,hc,hd,hl⟩ := hp.late hT
  refine ⟨C,lam,hp,fun β hβ hb => ?_⟩
  obtain ⟨a,b,K,ha,hb',_,hk,n₀,hn,z,hz,he⟩ := h β hβ hb
  refine ⟨a,min b (lam/2),K,c,ha,lt_min hb' (half_pos hp.positive),hk,hc,n₀,hn,z,hz,fun k => ?_⟩
  filter_upwards [he k] with N hN
  obtain ⟨d,h₂,h₃,B,hB,h₅⟩ := hN
  exact ⟨d,max B D,hB.trans (le_max_left _ _),h₂.reduce hk (min_le_right _ _),h₃,
    h₅.adjust hB (le_max_left _ _) (min_le_left _ _),
    (hl d).enlarge hd hc (le_max_right _ _)⟩

/-- When the collision mixing input is supplied, the
very same block admits one prefactor in Q4, Q5 and Q8. -/
theorem Coded.with_visits {hT : T.FiniteHorizon} {z : Orbit T} {β C lam B γ c c₅ : ℝ}
    {n₀ N : ℕ} (d : Coded (periodic hT) z β n₀ N C lam)
    (hm : T.Mixing) (hβ : 0 < β) (hb : β < lam/2) (hc : 0 < c) (hB : 1 ≤ B)
    (h₅ : d.block.Q5 γ c₅ B) (h₈ : d.block.Q8 (Motion.flow hT) c B) :
    ∃ a r D : ℝ, 0 < a ∧ 0 < r ∧ 1 ≤ D ∧ d.block.Q4 a r D ∧
      d.block.Q5 γ c₅ D ∧ d.block.Q8 (Motion.flow hT) c D := by
  obtain ⟨a,r,D,ha,hr,_,h₄⟩ := d.q4 hm hβ hb
  exact ⟨a,r,max B D,ha,hr,hB.trans (le_max_left _ _),h₄.enlarge (le_max_right _ _),
    h₅.adjust hB (le_max_left _ _) le_rfl,h₈.enlarge hB hc (le_max_left _ _)⟩

end Flows.Billiards3D.Section
