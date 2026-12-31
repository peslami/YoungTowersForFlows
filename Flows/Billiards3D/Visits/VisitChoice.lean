import Flows.Billiards3D.Visits.VisitLetters
import Flows.Billiards3D.Visits.VisitTail
import Flows.Billiards3D.Visits.VisitFrequency
import Flows.Billiards3D.Exchange.ExchangeTable

/-! # VisitChoice -/

open Billiard3D Set MeasureTheory Filter Real
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {C lam β : ℝ}

/-- A single nonperiodic center works for all central
lengths. The clearance bound leaves positive measure for the tests. -/
theorem choose_center (hT : T.FiniteHorizon) (hp : PairRates T C lam)
    (hβ : 0 < β) (hb : β < lam/2) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ u : Orbit T, u.Good β n₀ ∧
      (∀ n : ℕ, 1 ≤ n → u.point (periodic hT) n ≠ u.point (periodic hT) 0) ∧
      ∀ N : ℕ, 0 < flat (periodic hT) (Orbit.cylinder (periodic hT) u β n₀ N) := by
  obtain ⟨k,hk,E,he,ht,hg⟩ := ((eventually_ge_atTop 1).and (tail_tests hT hp hβ hb)).exists
  let μ := flat (periodic hT)
  have hnr : ∀ᵐ x ∂μ, ∀ m : ℕ, ¬ ∃ u : Orbit T, u.point (periodic hT) 0 = x ∧
      u.point (periodic hT) (↑(m+1:ℕ)) = x :=
    ae_all_iff.mpr fun m => ae_iff.mpr (by
      simpa only [not_not] using Orbit.null_returns hT (m+1) (by omega))
  have hpos : ∀ᵐ x ∂μ, ∀ N : ℕ, ¬ ∃ u : Orbit T, u.point (periodic hT) 0 = x ∧
      u.Good β (k+1) ∧ μ (Orbit.cylinder (periodic hT) u β (k+1) N) = 0 :=
    ae_all_iff.mpr fun N => ae_iff.mpr (by
      simpa only [not_not] using Orbit.null_words hT β (k+1) N)
  refine ⟨k+1,by omega,?_⟩
  by_contra hn
  have hs : ENNReal.ofReal (exp (-(β/2)*k)) < μ univ := by
    rw [show μ univ = 1 from flat_one hT _,← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (half_pos hβ)) (by exact_mod_cast (show 0 < k from hk))))
  refine hs.not_ge (le_trans (measure_mono_ae ?_) ht)
  filter_upwards [regular_full hT,hnr,hpos] with x hx hr hz _
  obtain ⟨u,rfl⟩ := hx
  by_contra hu
  have hg' := hg u hu
  refine hn ⟨u,hg',?_,fun N => pos_iff_ne_zero.mpr (fun he => hz N ⟨u,rfl,hg',he⟩)⟩
  intro n ht he
  obtain _|m := n
  · omega
  exact hr m ⟨u,rfl,he⟩

/-- Spacing and visits. Choose the exponent and the center
before specifying the minimum spacing of returns. -/
theorem spaced_visits (hT : T.FiniteHorizon) (hm : T.Mixing) :
    ∃ C lam β : ℝ, PairRates T C lam ∧ 0 < β ∧ β < lam/2 ∧
      ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∃ z : Orbit T, z.Good β n₀ ∧
        ∀ k : ℕ, ∀ᶠ N : ℕ in atTop, ∃ d : Coded (periodic hT) z β n₀ N C lam,
          d.block.Spaced k ∧ ∃ a c D : ℝ, 0 < a ∧ 0 < c ∧ 1 ≤ D ∧ d.block.Q4 a c D := by
  obtain ⟨C,lam,hp,he⟩ := exchange_table (M := Phase T) hT
  have hβ : 0 < lam/4 := by linarith [hp.positive]
  have hb : lam/4 < lam/2 := by linarith
  obtain ⟨n₀,hn,z,hg,hr,hz⟩ := choose_center hT hp hβ hb
  refine ⟨C,lam,lam/4,hp,hβ,hb,n₀,hn,z,hg,fun k => ?_⟩
  have hx := (he _ hβ hb.le _ (exp_pos (-(lam/4)*(n₀+1))) (periodic hT)).1
  filter_upwards [Orbit.spaced_block hT hp hx hβ.le k (fun n hn _ => hr n hn) hz] with N hN
  obtain ⟨d,hd⟩ := hN
  exact ⟨d,hd,d.q4 hm hβ hb⟩

end Flows.Billiards3D.Section
