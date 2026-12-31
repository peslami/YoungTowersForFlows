import Flows.Billiards3D.Rectangles.LateTests
import Flows.Billiards3D.Towers.JoinOrigins
import Flows.Billiards3D.Towers.JoinContraction

/-! # Regularity on the full future space and on a restriction -/

open Set Real Billiard3D MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Motion

variable {T : Table} {hT : T.FiniteHorizon} {z : Orbit T} {β C lam γ K L δ U b B M : ℝ}
    {n₀ N : ℕ} (p : Coded (periodic hT) z β n₀ N C lam)

/-- Separate Lipschitz bounds. -/
theorem control_of_parts {X : Type} [MetricSpace X] {f : X → ℝ} {R : ℝ}
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : a+b ≤ R)
    (hf : ∀ x, |f x| ≤ a) (hd : ∀ x x', |f x - f x'| ≤ b * dist x x' ^ (1:ℝ)) :
    Framework.HolderControl f 1 R := by
  refine ⟨(add_nonneg ha hb).trans hr,fun x => ?_,fun x y => ?_⟩
  · rw [Real.norm_eq_abs]
    exact (hf x).trans ((le_add_of_nonneg_right hb).trans hr)
  rw [Real.norm_eq_abs]
  exact (hd x y).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left ha).trans hr)
    (Real.rpow_nonneg dist_nonneg _))

/-- Common norm bound.
This estimate applies to any isometric inclusion of a space of futures. -/
theorem regularity (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (h₁ : p.block.Q1 H M) (hM : 1 ≤ M) (h₂ : p.block.Q2 δ L) (hL : 1 ≤ L)
    (h₆ : p.block.Q6 H γ K) (hK : 0 < K) (h₈ : p.block.Q8 (flow hT) b B) (hB : 0 < B)
    (u : p.block.I) (v : p.block.J) (U : ℝ)
    {X : Type} [MetricSpace X] (i : X → p.block.I)
    (hi : letI := p.futureMetric hγ
          ∀ x x', dist (i x) (i x') = dist x x') :
    ∃ F > 0, ∀ y, Framework.HolderControl (fun x => H (i x,y)) 1 F ∧
      Framework.HolderControl (fun x => p.block.a (i x) v y - (p.block.b y u (i x) - U)) 1 F := by
  let := p.futureMetric hγ
  have hm := zero_lt_one.trans_le hM
  have hl := zero_lt_one.trans_le hL
  have hp (z) := (inv_pos.mpr hm).trans_le (h₁.2.2.2.2.2.1 z).1
  refine ⟨max (M+K*M) (B+(L*K+|U|)+(K+L*K)), by positivity,fun y => ⟨?_,?_⟩⟩
  · refine control_of_parts M (K*M) hm.le (by positivity) (le_max_left _ _) (fun x => ?_) (fun x x' => ?_)
    · rw [abs_of_pos (hp _)]
      exact (h₁.2.2.2.2.2.1 _).2
    rw [Real.rpow_one,← hi]
    exact p.density_lip hγ h₁ hm h₆ hK.le _ _ _
  refine control_of_parts (B+(L*K+|U|)) (K+L*K) (by positivity) (by positivity)
    (le_max_right _ _) (fun x => ?_) (fun x x' => ?_)
  · exact (abs_sub _ _).trans (add_le_add (h₈ (i x) v y).1
      ((abs_sub _ _).trans (add_le_add (p.b_uniform h₂ hL h₆ y u (i x)) le_rfl)))
  rw [Real.rpow_one,← hi]
  exact (p.origins_lip hγ h₂ hL h₆ hp u v U (i x) (i x') y).2.2

end Flows.Billiards3D.Section.Coded

namespace Flows.Billiards3D.Section.Coded
open Motion Orbit

variable {T : Table} {hT : T.FiniteHorizon} {z : Orbit T} {β C lam γ M : ℝ}
    {n₀ N k : ℕ} (p : Coded (periodic hT) z β n₀ N C lam)

/-- Every previous hit also satisfies the Q3 spacing. -/
theorem previous_spacing (h₃ : p.block.Spaced k) {a q : p.block.I × p.block.J}
    {n : ℕ} (hn : 1 ≤ n)
    (he : p.block.point q = (p.block.orbitAt a).point (periodic hT) (-(n:ℤ))) :
    k ≤ n := by
  apply h₃.2 q n hn
  have hh := (p.block.orbit_point q).trans (he.trans (point_shift _ _ _).symm)
  obtain ⟨v,hv⟩ := lift_unique hT (S := periodic hT) hh
  rw [← (p.block.orbitAt q).translate_point hT (periodic hT) v n]
  have hw : ((p.block.orbitAt q).translate v).point (periodic hT) n =
      (p.block.orbitAt a).point (periodic hT) (-(n:ℤ)+(n:ℤ)) := by
    unfold Orbit.point Orbit.atSection
    rw [hv]
    rfl
  rw [hw,neg_add_cancel,p.block.orbit_point]
  exact (p.block.chart a).property

/-- Contraction on the space used by the criterion.
The constant alternative permits extending a predecessor on exceptional pasts. -/
theorem previous_contraction (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (h₁ : p.block.Q1 H M) (h₃ : p.block.Spaced k) (hk : 1 ≤ k)
    {X : Type} [MetricSpace X] (i : X → p.block.I)
    (hi : letI := p.futureMetric hγ
          ∀ x x', dist (i x) (i x') = dist x x')
    (y : p.block.J) (B : X → X)
    (hB : (∀ x x', B x = B x') ∨ ∃ (v : p.block.J) (n : ℕ), 1 ≤ n ∧
      ∀ x, p.block.point (i (B x),v) =
        (p.block.orbitAt (i x,y)).point (periodic hT) (-(n:ℤ))) :
    0 < exp (-γ*k) ∧ exp (-γ*k) < 1 ∧
    ∀ x x', dist (B x) (B x') ≤ exp (-γ*k)*dist x x' := by
  let := p.futureMetric hγ
  refine ⟨exp_pos _,exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Nat.cast_pos.mpr hk)),fun x x' => ?_⟩
  rcases hB with hb|⟨v,n,hn,hb⟩
  · rw [hb x x',dist_self]; exact mul_nonneg (exp_pos _).le dist_nonneg
  rw [← hi,← hi x x']
  exact p.preceding_dist hγ h₁ (p.previous_spacing h₃ hn (hb x)) (hb x) (hb x')

end Flows.Billiards3D.Section.Coded
