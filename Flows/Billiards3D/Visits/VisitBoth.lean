import Flows.Billiards3D.Visits.VisitChain

/-! # VisitBoth -/

open Billiard3D Real Set
noncomputable section
namespace Flows.Billiards3D.Section.Orbit
variable {T : Table} {w u : Orbit T} {m : ℕ} {δ D β A r : ℝ}

/-- Both flight directions use clearance of the same orbit.
Apply the tests only at scale m+1 and only at the reference word. -/
theorem Good.both (h : w.Good β (m+1)) (k : ℕ) (hk : k < m) :
    let s := exp (-β*((m:ℝ)+1))
    (w.Far k s ∧ s ≤ w.cosine (↑k+1)) ∧
    (w.rev.Far k s ∧ s ≤ w.rev.cosine (↑k+1)) := by
  have hc (i : ℤ) (hi : |i| ≤ (m:ℤ)) :
      (w.shift i).Clearance (exp (-β*((m:ℝ)+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      h (m+1) le_rfl i (by omega) _ (.refl _ _)
  have hf := shifted_clearance.mp (hc k (by rw [abs_le]; omega))
  have hp := shifted_clearance.mp (hc (↑k+1) (by rw [abs_le]; omega))
  have hr := shifted_clearance.mp (hc (-↑k) (by rw [abs_le]; omega))
  have hb := shifted_clearance.mp (hc (-(↑k+1)) (by rw [abs_le]; omega))
  exact ⟨⟨hf.2.2.2,hp.2.1⟩,⟨hr.2.2.1.reverse,by rw [cosine_rev]; exact hb.2.1⟩⟩

/-- Agreement in both time directions under finite bounds
on the two products of reciprocal cosines. -/
theorem Uniform.both (H : Uniform T δ D) (hb : w.ball 0 = u.ball 0)
    (h : w.Good β (m+1)) (ha : w.angles m ≤ A^m) (hr : w.rev.angles m ≤ A^m)
    (hq : separation w u 0 ≤ r)
    (ht : 8*D^2*((16*D^2*A)^m*(5*D*r)) < exp (-β*((m:ℝ)+1))^2) :
    Agree w u (Icc (-(m:ℤ)) m) := by
  have hd := zero_lt_one.trans_le H.one
  have h₀ : 0 ≤ separation w u 0 := by unfold separation; positivity
  have h₁ : 0 ≤ r := h₀.trans hq
  have aux (z y : Orbit T) (hx : z.angles m ≤ A^m) (hy : separation z y 0 ≤ 5*D*r) :
      8*D^2*(z.multiplier D m * separation z y 0) < exp (-β*((m:ℝ)+1))^2 := by
    refine lt_of_le_of_lt ?_ ht
    rw [mul_pow (16*D^2) A]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (mul_le_mul_of_nonneg_left hy (z.multiplier_pos H.one m).le).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (16*D^2)^m)) (by positivity)
  have f := H.chain hb (exp_pos _) (fun k hk => (h.both k hk).1)
    (aux w u ha (hq.trans (le_mul_of_one_le_left h₁ (by linarith only [H.one]))))
  have g := H.chain (w := w.rev) (u := u.rev) (by rw [ball_rev,ball_rev,neg_zero,hb])
    (exp_pos _) (fun k hk => (h.both k hk).2)
    (aux w.rev u.rev hr ((H.reversed hb).trans (mul_le_mul_of_nonneg_left hq (by positivity))))
  apply agree_iff.mpr
  refine ⟨0,fun i hi => ?_⟩
  obtain ⟨hl,hu⟩ := hi
  have hv : w.ball i = u.ball i := by
    rcases le_total 0 i with hpos|hneg
    · simpa only [Int.toNat_of_nonneg hpos] using (f i.toNat (by omega)).1
    have hh := (g (-i).toNat (by omega)).1
    rwa [ball_rev,ball_rev,Int.toNat_of_nonneg (by omega),neg_neg] at hh
  rw [hv,add_zero]
  exact ⟨rfl,rfl⟩

end Flows.Billiards3D.Section.Orbit
