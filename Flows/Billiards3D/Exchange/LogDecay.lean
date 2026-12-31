import Flows.Billiards3D.Exchange.LogSplit

/-! # A common terminal word gives error decay on each side of a crossing -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {d : Control T} {R C lam β e : ℝ} {w u : Orbit T} {l i r : ℤ}

/-- A fixed position at the left endpoint.
The estimate uses only the incidence of the reference orbit. -/
theorem left_gap (hp : PairRates T C lam) (ha : Agree w u (Icc l r))
    (hl : dq w u l = 0) (hi : l ≤ i) (hr : i < r) :
    w.cosine i * gap w u i ≤
      (2*C*exp lam) * exp (-lam*((r:ℝ)-i)) * ‖dq w u r‖ := by
  have hc := zero_lt_one.trans_le hp.one
  have hu := w.cosine_pos i
  have hw := w.cosine_le_one i
  have hh : Agree w u (Icc l (r-1+1)) := by rwa [sub_add_cancel]
  have hb := (hp.left w u i (r-1) (by omega) (.inr ⟨l,hi,hh,hl⟩)).2.2
  rw [sub_add_cancel,Int.cast_sub,Int.cast_one,
    show -lam*((r:ℝ)-1-i) = lam+-lam*((r:ℝ)-i) by ring,exp_add] at hb
  have hv := le_trans (le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _)
    (norm_nonneg _))) hb
  have hv' := (mul_le_of_le_one_left (norm_nonneg _) hw).trans hv
  have hq : w.cosine i * ‖dq w u i‖ ≤ C * (exp lam * exp (-lam*((r:ℝ)-i))) * ‖dq w u r‖ := by
    rcases hi.eq_or_lt with rfl|hi
    · rw [hl,norm_zero,mul_zero]
      positivity
    have h₁ := (hp.left w u (i-1) (r-1) (by omega) (.inr ⟨l,by omega,hh,hl⟩)).2.2
    rw [sub_add_cancel,sub_add_cancel,Int.cast_sub,Int.cast_sub,sub_sub_sub_cancel_right] at h₁
    have hs : w.cosine i ≤ √(w.cosine i + u.cosine i) := by
      exact (Real.le_sqrt hu.le (add_nonneg hu.le (u.cosine_pos i).le)).mpr
        ((pow_le_of_le_one hu.le hw (by decide : (2:ℕ) ≠ 0)).trans
          (le_add_of_nonneg_right (u.cosine_pos i).le))
    exact le_trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
      (((le_add_of_nonneg_left (norm_nonneg _)).trans h₁).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (exp_pos _).le (one_le_exp hp.positive.le)) hc.le) (norm_nonneg _)))
  unfold gap
  linarith only [hv',hq]

/-- Reversed gap. -/
theorem reversed_gap (h : Bounds d R) (ha : Agree w u (Icc l r)) (hi : i ∈ Icc l r) :
    gap w.rev u.rev (-i) ≤ (4+4*R)*gap w u i := by
  have hh := ha.rev (B := {-i}) (by simpa only [forall_mem_singleton,neg_neg] using hi)
  have hv := hh.turn (i := -i-1) (by simp)
  rw [sub_add_cancel,dq_rev,dv_rev w u (-i-1),neg_neg,show -(-i-1)-1 = i by omega,norm_neg] at hv
  have hm : (w.rev.radius (-i))⁻¹ ≤ R := h.radius _
  have hp := zero_lt_one.trans_le h.one
  rw [gap,gap,dq_rev,neg_neg]
  linarith only [hv,mul_le_mul_of_nonneg_right hm (norm_nonneg (dq w u i)),
    norm_nonneg (dq w u i),norm_nonneg (dv w u i),mul_nonneg hp.le (norm_nonneg (dv w u i))]

/-- Absorb incidence. -/
theorem absorb_incidence {b c H x y : ℝ} (hc : 0 < c)
    (he : 0 < e) (hH : 0 < H) (hc' : e * exp (-β*x) ≤ c)
    (hl : c * b ≤ H * exp (-lam*y)) (hβ : 0 ≤ β) (hr : 24*β ≤ lam)
    (hx : x ≤ 3*y) (hy : 0 ≤ y) :
    b ≤ c^3 * (H / e^4 * exp (-(lam/2)*y)) := by
  have ha : -lam*y ≤ (4:ℕ)*(-β*x) + -(lam/2)*y := by
    norm_num
    linarith only [mul_le_mul_of_nonneg_left hx hβ,mul_le_mul_of_nonneg_right hr hy]
  apply (mul_le_mul_iff_right₀ hc).mp
  calc
    c*b ≤ H * exp (-lam*y) := hl
    _ ≤ H * exp ((4:ℕ)*(-β*x) + -(lam/2)*y) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ha) hH.le
    _ = (e*exp (-β*x))^4 * (H / e^4 * exp (-(lam/2)*y)) := by
      rw [exp_add,exp_nat_mul]
      field_simp
    _ ≤ c^4 * (H / e^4 * exp (-(lam/2)*y)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc' _) (by positivity)
    _ = _ := by ring

/-- Local cost. -/
theorem local_cost (h : Bounds d R) (ha : Agree w u (Icc l r)) (hi : i ∈ Icc l r)
    {H : ℝ} (hH : 0 ≤ H) (hsmall : R * H ≤ 1/2)
    (hg : gap w u i ≤ w.cosine i ^ 3 * H) :
    cost w u i ≤ 8*H ∧ cost w.rev u.rev (-i) ≤ (4+4*R)*(8*H) := by
  have hc := w.cosine_pos i
  have hp := zero_lt_one.trans_le h.one
  have hh := (data ha hi (h.radius _) h.one).2.1.trans
    (mul_le_mul_of_nonneg_left hg hp.le)
  rw [mul_left_comm] at hh
  have he := hh.trans (mul_le_mul
    (pow_le_of_le_one hc.le (w.cosine_le_one _) (by decide : (3:ℕ) ≠ 0)) hsmall
    (by positivity) hc.le)
  have hv : w.cosine i / 2 ≤ min (w.cosine i) (u.cosine i) :=
    le_min (half_le_self hc.le) (by linarith only [(abs_le.mp he).1])
  have hm := inv_anti₀ (half_pos hc) hv
  have hi' := zero_le_one.trans (inverseCos_one w u i)
  have hu : cost w u i ≤ 8*H := by
    refine (mul_le_mul (pow_le_pow_left₀ hi' hm 3) hg (gap_nonneg _ _ _) (by positivity)).trans_eq ?_
    field_simp
    ring
  refine ⟨hu,?_⟩
  have hs : inverseCos w.rev u.rev (-i) = inverseCos w u i := by
    rw [inverseCos,inverseCos,w.cosine_rev,u.cosine_rev,neg_neg]
  rw [cost,hs]
  exact (mul_le_mul_of_nonneg_left (reversed_gap h ha hi) (pow_nonneg hi' _)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hu (by positivity))

/-- Decay from the terminal index of a common word.
The same constant controls a flight viewed in either direction. -/
def TerminalDecay (T : Table) (β e a D : ℝ) (N : ℕ) : Prop :=
  ∀ (w u : Orbit T) (l i r : ℤ), Agree w u (Icc l r) → dq w u l = 0 →
    l ≤ i → i < r → ↑N ≤ r-i → |i| ≤ 3*(r-i) →
    e * exp (-β*|(i:ℝ)|) ≤ w.cosine i →
      cost w u i ≤ D * exp (-a*((r:ℝ)-i)) ∧
      cost w.rev u.rev (-i) ≤ D * exp (-a*((r:ℝ)-i))

/-- Two incidence-weighted estimates with the same exponent.
The left and right endpoints of finite trajectories are included by reversing
the relevant orbit before application. The distance threshold is uniform. -/
theorem terminal_decay (d : Control T) (hp : PairRates T C lam)
    (hβ : 0 ≤ β) (hr : 24*β ≤ lam) (he : 0 < e) :
    ∃ (D : ℝ) (N : ℕ), 0 < D ∧ TerminalDecay T β e (lam/2) D N := by
  obtain ⟨R,h⟩ := bounds d
  have hR := zero_lt_one.trans_le h.one
  have hC := zero_lt_one.trans_le hp.one
  have h₀ := d.radius_pos
  let H := 2*C*exp lam*(2*d.R)
  have hH : 0 < H := by unfold H; positivity
  have hRate := half_pos hp.positive
  have hh : 0 < 2*R*(H/e^4) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (log (2*R*(H/e^4))/(lam/2))
  refine ⟨(4+4*R)*(8*(H/e^4)),N,by positivity,?_⟩
  intro w u l i r ha hl hi hj hn hx hc
  have hy : 0 ≤ (r:ℝ)-i := sub_nonneg.mpr (by exact_mod_cast hj.le)
  have hz : |(i:ℝ)| ≤ 3*((r:ℝ)-i) := by exact_mod_cast hx
  have ht : (N:ℝ) ≤ (r:ℝ)-i := by exact_mod_cast hn
  have hs : R * (H / e^4 * exp (-(lam/2)*((r:ℝ)-i))) ≤ 1/2 := by
    have h₁ := Real.exp_le_exp.mpr ((div_le_iff₀' hRate).mp (hN.trans ht))
    rw [Real.exp_log hh] at h₁
    rw [neg_mul,exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [h₁]
  have hl' : w.cosine i * gap w u i ≤ H * exp (-lam*((r:ℝ)-i)) :=
    (left_gap hp ha hl hi hj).trans ((mul_le_mul_of_nonneg_left
      (dq_bound w u d.radius r) (by positivity)).trans_eq (by unfold H; ring))
  have hg := absorb_incidence (w.cosine_pos i) he hH hc hl' hβ hr hz hy
  have hw := local_cost h ha ⟨hi,hj.le⟩ (by positivity) hs hg
  simp only [mul_assoc]
  refine ⟨hw.1.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hR])),hw.2⟩
end Flows.Billiards3D.Section.Curvature
