import Flows.Billiards3D.Visits.VisitUnion

/-! # VisitMetricTest -/

open Billiard3D MeasureTheory Real Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {C L lam β c γ : ℝ} {n₀ N : ℕ} {z : Orbit T}

/-- A larger prefactor covers the initial word lengths.
At those lengths discard the whole section in both tests. -/
theorem Coded.all_lengths (d : Coded (periodic hT) z β n₀ N C lam)
    (hg : 0 < γ) (hl : γ ≤ lam)
    (h : ∀ᶠ n : ℕ in atTop, d.block.test c n (4*exp (-γ*n))) :
    ∃ B : ℝ, 1 ≤ B ∧ d.block.Q5 γ c B := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h
  let A := 2*(1+offset T)*C
  let B := max A (max 4 (exp (γ*k)))
  have ha : A ≤ B := le_max_left _ _
  have hb : 4 ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hp : exp (γ*k) ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B,by linarith only [hb],fun n => ⟨?_,?_⟩⟩
  · intro x y he
    refine (d.rates.short_word hT _ n x y he).trans ?_
    exact mul_le_mul ha (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hl) (by positivity)))
      (exp_pos _).le (by linarith only [hb])
  rcases le_total k n with hn|hn
  · obtain ⟨E,hm,he,hu,hv⟩ := hk n hn
    exact ⟨E,hm,he.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hb (exp_pos _).le)),hu,hv⟩
  refine ⟨univ,MeasurableSet.univ,?_,fun x _ hx => (hx (mem_univ _)).elim,
    fun x _ hx => (hx (mem_univ _)).elim⟩
  rw [flat_one hT,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (exp_pos _).le)
  rw [← exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) hg.le]

/-- The two integral bounds of Lemma 19.6 imply the
whole of Q5 for every coded block, with a common exponent. -/
theorem AngleBounds.q5 (h : AngleBounds T L) (hT : T.FiniteHorizon)
    (hl : 0 < L) (hp : PairRates T C lam) (hβ : 0 < β) (hb : β < lam/2) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ γ ≤ lam ∧
      ∀ {z : Orbit T} {n₀ N : ℕ} (d : Coded (periodic hT) z β n₀ N C lam),
      ∃ B : ℝ, 1 ≤ B ∧ d.block.Q5 γ c B := by
  obtain ⟨a,b,ha,hb',he,hh⟩ := h.tests hT hl hp hβ hb
  exact ⟨a,b,ha,hb',he,fun d => d.all_lengths hb' he (hh d)⟩

end Flows.Billiards3D.Section
