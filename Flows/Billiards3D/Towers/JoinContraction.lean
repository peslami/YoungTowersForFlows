import Flows.Billiards3D.Towers.JoinFutureMetric
import Flows.Billiards3D.Rectangles.Spacing

/-! # The preceding hit adds collision symbols to the future -/

open Set Real Billiard3D MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K : ℝ} {n₀ N : ℕ}
    (p : Coded S z β n₀ N C lam)

/-- Unit diameter. -/
theorem unit_diameter (hγ : 0 < γ) :
    letI := p.futureMetric hγ
    ∀ x x' : p.block.I, dist x x' ≤ 1 := by
  let := p.futureMetric hγ
  intro x x'
  change Word.gap γ (p.future x) (p.future x') ≤ 1
  unfold Word.gap
  split
  · exact zero_le_one
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le)
    (Nat.cast_nonneg _))

/-- Agreement bounds distance. -/
theorem dist_of_agree (hγ : 0 < γ) {x x' : p.block.I} {y : p.block.J} {n : ℕ}
    (ha : Agree (p.block.orbitAt (x,y)) (p.block.orbitAt (x',y)) (Icc 0 n)) :
    letI := p.futureMetric hγ
    dist x x' ≤ exp (-γ*n) := by
  let := p.futureMetric hγ
  by_cases h : x = x'
  · subst x'; rw [dist_self]; exact (exp_pos _).le
  obtain ⟨k,hk,hq⟩ := p.distance_depth hγ x x' h y
  exact hk.trans_le (Word.exp_mono hγ ((hq y n).mp ha))

/-- Comparison through the preceding hit.
At two points with common past, both preceding hits are n collisions earlier.
The smaller spacing k can be used in the exponent. -/
theorem preceding_dist (hγ : 0 < γ) {H : p.block.I × p.block.J → ℝ}
    (h₁ : p.block.Q1 H K) {k n : ℕ} (hk : k ≤ n)
    {x x' u u' : p.block.I} {y v : p.block.J}
    (h : p.block.point (u,v) = (p.block.orbitAt (x,y)).point S (-(n:ℤ)))
    (h' : p.block.point (u',v) = (p.block.orbitAt (x',y)).point S (-(n:ℤ))) :
    letI := p.futureMetric hγ
    dist u u' ≤ exp (-γ*k)*dist x x' := by
  let := p.futureMetric hγ
  by_cases he : x = x'
  · subst x'
    have he' : (u,v) = (u',v) :=
      p.block.chart.injective (Subtype.ext (h.trans h'.symm))
    rw [show u = u' from congrArg Prod.fst he',dist_self,dist_self,mul_zero]
  obtain ⟨m,hm,ha⟩ := p.distance_depth hγ x x' he y
  have hp := (h₁.2.1 y x x').union ((ha y m).mpr le_rfl)
    ⟨0,by simp⟩
  have hs : Agree ((p.block.orbitAt (x,y)).shift (-(n:ℤ)))
      ((p.block.orbitAt (x',y)).shift (-(n:ℤ))) (Icc 0 ((k+m:ℕ):ℤ)) := by
    refine hp.shift _ ?_
    intro i hi
    rw [mem_union,mem_Iic,mem_Icc]
    rw [mem_Icc] at hi
    omega
  have ha₁ := agree_of_point p.horizon (S := S)
    ((p.block.orbit_point (u,v)).trans (h.trans (point_shift _ _ _).symm))
  have ha₂ := agree_of_point p.horizon (S := S)
    ((p.block.orbit_point (u',v)).trans (h'.trans (point_shift _ _ _).symm))
  rw [hm,← exp_add,← mul_add,← Nat.cast_add]
  exact p.dist_of_agree hγ ((ha₁.mono (subset_univ _)).trans
    (hs.trans (ha₂.symm.mono (subset_univ _))))

end Flows.Billiards3D.Section.Coded
