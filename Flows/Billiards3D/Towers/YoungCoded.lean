import Flows.Billiards3D.Towers.YoungGrouped
import Flows.Billiards3D.Rectangles.SmallResult

/-! # The grouped Young structure of a coded billiard rectangle -/

open Billiard3D MeasureTheory Set Real Flows.Framework
noncomputable section
namespace Flows.Billiards3D.Section
open Motion
variable {T : Table} {hT : T.FiniteHorizon} {A : Block (periodic hT)}
    [MetricSpace A.I] {γ K δ : ℝ} {k : ℕ} {ι : Type}
open Filter
namespace Coded
variable {z : Orbit T} {β C lam L a b c U : ℝ} {n₀ N : ℕ}
    (p : Coded (periodic hT) z β n₀ N C lam)

set_option maxHeartbeats 900000 in
/-- Grouping a coded rectangle.
The same construction works for every sufficiently long iterate.
The exponential integral concerns the elapsed time, and every realization
uses the normalized signed rectangle formula. -/
theorem grouped (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ} (D : Control T)
    (h₁ : p.block.Q1 H K) (hK : 1 ≤ K) (h₂ : p.block.Q2 γ L) (hL : 1 ≤ L)
    (h₃ : p.block.Spaced k) (h₄ : p.block.Q4 a b K) (ha : 0 < a) (hb : 0 < b)
    (h₆ : p.block.Q6 H γ K) (h₈ : p.block.Q8 (flow hT) c K) (hc : 0 < c)
    (hU : ∀ y u x, offset T + p.block.b y u x ≤ U) :
    letI := p.futureMetric hγ
    letI := p.pastMetric hγ
    ∀ (u : p.block.first.support) (v : p.block.J),
    ∀ (ι : Type) [MeasurableSpace ι] [MeasurableSingletonClass ι]
      (P : Branches p.block (periodicSteps hT) ι γ k),
      ∀ᶠ m : ℕ in atTop, P.Realized u.val v U H m := by
  let := p.futureMetric hγ
  let := p.pastMetric hγ
  have := p.future_borel hγ
  have := p.future_compact hγ
  intro u v ι _ _ P
  have hk := zero_lt_one.trans_le hK
  obtain ⟨hx,hy⟩ := p.coordinates hγ
  obtain ⟨hs,hu⟩ := Block.shifts_uniform hT p.rates p.block h₁ h₂ hL
  obtain ⟨hi,he⟩ := Block.supported_tail D h₂ h₃ h₄ ha hb hK h₈ v u.val
  obtain ⟨W,_,hw⟩ := p.estimates hγ D h₂ hγ hL h₆ h₈ hc hk hU u.val v
  have hp := P.eventually_positive h₂ h₃ u.val v U D u (fun x y => hs x v y)
    (fun y x => hu y u.val x)
  refine P.assemble hγ h₁ hk h₂ h₃ u v U hx hy (mul_nonneg hk.le hk.le)
    (p.density_lip hγ h₁ hk h₆ hk.le) ?_ (O := K+L*K) ?_ hi he hc hw hp
  · let B := L*((1+offset T)*(2*C))
    refine ⟨B+(B+|U|),fun x y => ?_⟩
    exact (abs_sub _ _).trans (add_le_add (hs x.val v y)
      ((abs_sub _ _).trans (add_le_add (hu y u.val x.val) le_rfl)))
  intro x x' y
  have hh (q) := (inv_pos.mpr hk).trans_le (h₁.2.2.2.2.2.1 q).1
  exact (p.origins_lip hγ h₂ hL h₆ hh u.val v U x.val x'.val y).2.2

end Coded
end Flows.Billiards3D.Section
