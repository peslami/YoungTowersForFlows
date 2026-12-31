import Flows.Billiards3D.Towers.YoungClocks
import Flows.Billiards3D.Towers.JoinStableIntegral
import Flows.Framework.Profiles.AveragedContraction

/-! # Plaque estimates in elapsed time on the supported rectangle -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}
open Tower

namespace Block

/-- Stable observations in elapsed time.
Both initial offsets appear inside the integral. -/
theorem stable_observation {c L : ℝ} (h₂ : A.Q2 γ K) (h₈ : A.Q8 (flow hT) c L)
    (hc : 0 < c) (hL : 0 < L) (x : A.first.support) (u y v : A.J)
    (t : ℝ) (g : Phase T → ℝ) (hg : UnitLip g) :
    orbitDifference (flow hT) g (A.base u (x,y)) (A.base u (x,v)) t t ≤
      (4+L)*exp (c*(2*L))*exp (-c*t) := by
  have h := stable_section h₂ h₈ hc hL x.val u y v t g hg.control
  rw [orbitDifference,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp only [base,stable,← (flow hT).add,add_comm _ t]
  exact h

/-- Every shifted origin lies in the outgoing domain. -/
theorem shifted_domain (u : A.I) (U : ℝ) (p : A.first.support × A.J) (s : ℝ) :
    (flow hT).act s (A.source u U p) ∈ domain T := by
  rw [source,unstable,← (flow hT).add,flow_eq hT _ (A.point_domain _)]
  exact evolve_maps hT _ (A.point_domain _)

end Block

/-- A common time translation estimate.
The constant works on the outgoing domain of the entire flow. -/
theorem translation_bound (hT : T.FiniteHorizon) :
    ∃ C > (0:ℝ), ∀ g, UnitLip g → ∀ a : ℝ, |a| ≤ 1 → ∀ p ∈ domain T,
      orbitDifference (flow hT) g p p a 0 ≤ C*|a| := by
  obtain ⟨C,hC,h⟩ := Flight.translation hT
  refine ⟨C,hC,fun g hg a ha p hp => ?_⟩
  rw [orbitDifference,integral_Ico_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp only [add_zero,flow_eq hT _ hp]
  exact h g hg.control a ha p hp

/-- Passing from elapsed time to the return count. -/
theorem rate_count {X : Type} (D : PartialReturn X) {c t : ℝ} (hc : 0 < c)
    (ht : 0 ≤ t) (x : X) : exp (-c*t) ≤ exp (-c*D.c) ^ D.count x t := by
  rw [← exp_nat_mul,exp_le_exp]
  have he := (le_div_iff₀ D.positive).mp (D.bound x ht)
  exact (mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hc.le)).trans_eq (by ring)

namespace Coded
variable {z : Orbit T} {β C lam L b c U : ℝ} {n₀ N : ℕ}
    (p : Coded (periodic hT) z β n₀ N C lam)

/-- All three unit time estimates.
A single constant works for every grouped return with a positive lower
time bound. The decay factor uses that lower bound. -/
theorem estimates (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ} (D : Control T)
    (h₂ : p.block.Q2 δ L) (hδ : 0 < δ) (hL : 1 ≤ L)
    (h₆ : p.block.Q6 H γ K) (h₈ : p.block.Q8 (flow hT) c b) (hc : 0 < c) (hb : 0 < b)
    (hU : ∀ y u x, offset T + p.block.b y u x ≤ U) (u : p.block.I) (v : p.block.J) :
    letI := p.futureMetric hγ
    ∃ W > (0:ℝ), ∀ E : PartialReturn p.block.first.support,
      TimeEstimates (flow hT) (p.block.base v) (p.block.source u U) E (exp (-c*E.c)) 1 W := by
  let := p.futureMetric hγ
  obtain ⟨W,hW,hw⟩ := translation_bound hT
  let L₁ := (4+b)*exp (c*(2*b))
  let L₂ := (2*(1+D.L+offset T) + 8*(1-exp (-δ))⁻¹)*L*K
  let R := max W (max L₁ L₂)
  have h₁ : L₁ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂' : L₂ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨R,hW.trans_le (le_max_left _ _),fun E => ⟨?_,?_,?_⟩⟩
  · intro g hg x y y' t ht
    refine (Block.stable_observation h₂ h₈ hc hb x v y y' t g hg).trans ?_
    exact mul_le_mul h₁ (rate_count E hc ht x) (exp_pos _).le (hW.le.trans (le_max_left _ _))
  · intro g hg x x' y t ht
    rw [Real.rpow_one,orbitDifference,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp only [← sub_eq_add_neg,Block.source]
    exact (p.unstable_integral_shift hγ D h₂ hδ hL h₆ hU u x.val x'.val y t ht g hg.control).trans
      (mul_le_mul_of_nonneg_right h₂' dist_nonneg)
  intro g hg x y s a ha
  rw [Real.rpow_one]
  exact (hw g hg a ha _ (Block.shifted_domain u U (x,y) s)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

end Coded
end Flows.Billiards3D.Section
