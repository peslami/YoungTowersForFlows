import Flows.Billiards3D.Towers.WordPast
import Flows.Billiards3D.Towers.JoinExtension

/-! # Transport of finite and infinite itineraries through first returns -/

open Set Billiard3D Real MeasureTheory
noncomputable section
namespace Flows.Billiards3D.Section.Coded
open Orbit

variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {S : Projection T M} {z : Orbit T} {β C lam γ K : ℝ} {n₀ N k n : ℕ}
    (d : Coded S z β n₀ N C lam) (R : Steps S)

/-- Forward hit. -/
theorem next_hit {p : d.block.I × d.block.J} (h : d.block.hit R.next p = n) :
    d.block.point (d.block.revisit R.next p) = (d.block.orbitAt p).point S n := by
  rw [d.block.next_return R,h]

/-- Backward hit. -/
theorem prev_hit {p : d.block.I × d.block.J} (h : d.block.hit R.prev p = n) :
    d.block.point (d.block.revisit R.prev p) = (d.block.orbitAt p).point S (-(n:ℤ)) := by
  rw [d.block.previous_return R,h]

/-- Transport agreement between two returned points.
Only the times and projected endpoints have to be specified. -/
theorem move_agreement {p q u v : d.block.I × d.block.J} {i : ℤ} {A B : Set ℤ}
    (hp : d.block.point u = (d.block.orbitAt p).point S i)
    (hq : d.block.point v = (d.block.orbitAt q).point S i)
    (h : Agree (d.block.orbitAt p) (d.block.orbitAt q) A)
    (hs : ∀ j ∈ B, i+j ∈ A) :
    Agree (d.block.orbitAt u) (d.block.orbitAt v) B := by
  have hu := agree_of_point d.horizon (S := S)
    ((d.block.orbit_point u).trans (hp.trans (point_shift _ _ _).symm))
  have hv := agree_of_point d.horizon (S := S)
    ((d.block.orbit_point v).trans (hq.trans (point_shift _ _ _).symm))
  exact (hu.mono (subset_univ _)).trans
    ((h.shift i hs).trans (hv.symm.mono (subset_univ _)))

/-- Common new past. At fixed initial past,
the finite word and return index determine the returned past. -/
theorem returned_past {x x' : d.block.I} {y : d.block.J}
    (h : d.block.hit R.next (x,y) = n) (h' : d.block.hit R.next (x',y) = n)
    (he : ∀ i : ℕ, i ≤ n → d.future x i = d.future x' i) :
    (d.block.revisit R.next (x,y)).2 = (d.block.revisit R.next (x',y)).2 := by
  have h₀ := (d.same_second (x,y) (x',y)).mp rfl
  have h₁ : Agree (d.block.orbitAt (x,y)) (d.block.orbitAt (x',y)) (Icc 0 n) :=
    (d.forwardPairs_iff n _ _).mpr he
  apply (d.same_second _ _).mpr
  refine d.move_agreement (d.next_hit R h) (d.next_hit R h')
    (h₀.union h₁ ⟨0,by simp⟩) ?_
  intro j hj
  rw [mem_Iic] at hj
  rw [mem_union,mem_Iic,mem_Icc]
  omega

/-- Contraction of the past. At a fixed future
the preceding common word gains the full number of collision symbols. -/
theorem following_dist (hγ : 0 < γ) {x u : d.block.I} {y y' v v' : d.block.J}
    (h : d.block.point (u,v) = (d.block.orbitAt (x,y)).point S n)
    (h' : d.block.point (u,v') = (d.block.orbitAt (x,y')).point S n) :
    letI := d.pastMetric hγ
    dist v v' ≤ exp (-γ*n)*dist y y' := by
  let := d.pastMetric hγ
  by_cases he : y = y'
  · subst y'
    have he' : (u,v) = (u,v') := d.block.embedded.injective (h.trans h'.symm)
    rw [show v = v' from congrArg Prod.snd he',dist_self,dist_self,mul_zero]
  obtain ⟨m,hm,ha⟩ := d.past_depth hγ y y' he x
  have hp := ((d.same_first (x,y) (x,y')).mp rfl).union ((ha x m).mpr le_rfl)
    ⟨0,by simp⟩
  rw [hm,← exp_add,← mul_add,← Nat.cast_add]
  refine d.past_dist_of_agree hγ (y := u) (d.move_agreement h h' hp ?_)
  intro j hj
  rw [mem_union,mem_Ici,mem_Icc]
  rw [mem_Icc] at hj
  omega

end Flows.Billiards3D.Section.Coded
