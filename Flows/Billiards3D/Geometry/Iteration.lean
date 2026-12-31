import Flows.Billiards3D.Geometry.Transverse

/-! # The scalar estimate for a full block -/

open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Control

variable {T : Table} (d : Control T) {w u : Orbit T} {i : ℤ}

/-- A uniform coefficient for the block inequality. -/
def factor := 1 + 2*(4^d.K*d.base) + (2+d.R)*d.δ⁻¹

/-- Factor one. -/
theorem factor_one : 1 ≤ d.factor := by
  have hp := d.base_pos
  have hr := d.radius_pos
  have hδ := d.gap.1
  unfold factor
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

/-- Pairing. -/
theorem pairing (w u : Orbit T) (i : ℤ) :
    |D w u i| ≤ transverseSq w u i + (1+d.R)*‖dv w u i‖^2 := by
  have hh := transverse.pairing (dq w u i) (w.v_unit i) (u.v_unit i)
  rw [D,abs_neg]
  unfold transverseSq dv
  have hb := mul_le_mul_of_nonneg_right (dq_bound w u d.radius i)
    (sq_nonneg ‖u.v i - w.v i‖)
  apply hh.trans
  linarith only [hb,
    sq_nonneg (‖transverse (w.v i) (dq w u i)‖ - ‖u.v i - w.v i‖),
    sq_nonneg ‖transverse (w.v i) (dq w u i)‖,sq_nonneg ‖u.v i - w.v i‖]

/-- Drop on a block.
The scale and the coefficient depend only on the fixed table bounds. -/
theorem drop (h : Agree w u (Icc i (i+d.K))) :
    ‖transverse (w.v i) (dq w u i)‖^2 + ‖dv w u i‖^2 + |D w u i| ≤
      d.factor * (D w u i - D w u (i+d.K)) := by
  have hk := d.one
  have ha : i ∈ Icc i (i+d.K) := ⟨le_rfl,by omega⟩
  have hb : i+1 ∈ Icc i (i+d.K) := ⟨by omega,by omega⟩
  have hc : i+d.K ∈ Icc i (i+d.K) := ⟨by omega,le_rfl⟩
  have hv := (d.step h ha hb).1.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (h.antitone hb hc hb.2) _) (inv_nonneg.mpr d.gap.1.le))
  have hw := mul_le_mul_of_nonneg_left hv (by have := d.radius_pos; positivity : 0 ≤ 2+d.R)
  have he := d.block h
  have hh := d.pairing w u i
  have hd := h.antitone ha hc ha.2
  unfold transverseSq at he hh
  unfold factor
  linarith only [hw,he,hh,hd]

/-- Abs drop. -/
theorem abs_drop (h : Agree w u (Icc i (i+d.K))) :
    |D w u i| ≤ d.factor * (D w u i - D w u (i+d.K)) :=
  (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans (d.drop h)

end Flows.Billiards3D.Section.Control
end

/- Iterate the scalar block bound in both time directions. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section

/-- Forward iteration on a finite interval.
The loss of at most one block appears in the prefactor. -/
theorem exponential_steps {f : ℤ → ℝ} {i j K : ℤ} {lam : ℝ}
    (hK : 0 < K) (hl : 0 < lam) (hij : i ≤ j)
    (hm : AntitoneOn f (Icc i j))
    (hs : ∀ k, i ≤ k → k+K ≤ j → f (k+K) ≤ exp (-lam*K)*f k) :
    f j ≤ exp (lam*K)*exp (-lam*((j:ℝ)-i)) * max (f i) 0 := by
  suffices aux : ∀ n : ℕ, ∀ k ∈ Icc i j, k-i < n →
      f k ≤ exp (lam*K)*exp (-lam*((k:ℝ)-i)) * max (f i) 0 by
    exact aux (j-i+1).toNat j ⟨hij,le_rfl⟩ (by omega)
  intro n
  induction n with
  | zero =>
    intro k hk h
    simp only [mem_Icc] at hk
    omega
  | succ n ih =>
    intro k hk hn
    by_cases h : k-K < i
    · have he : 1 ≤ exp (lam*K)*exp (-lam*((k:ℝ)-i)) := by
        rw [← exp_add,one_le_exp_iff]
        have hq : (k:ℝ) - i ≤ K := by exact_mod_cast (by omega : k-i ≤ K)
        linarith only [mul_le_mul_of_nonneg_left hq hl.le]
      exact (hm (left_mem_Icc.mpr hij) hk hk.1).trans
        ((le_max_left _ _).trans (le_mul_of_one_le_left (le_max_right _ _) he))
    have ht := ih (k-K) ⟨le_of_not_gt h,(sub_le_self k hK.le).trans hk.2⟩ (by omega)
    have hw := hs (k-K) (le_of_not_gt h) (by simpa only [sub_add_cancel] using hk.2)
    rw [sub_add_cancel] at hw
    refine (hw.trans (mul_le_mul_of_nonneg_left ht (exp_pos _).le)).trans_eq ?_
    rw [← mul_assoc,← mul_assoc, mul_comm (exp (-lam*K)),mul_assoc (exp (lam*K)),
      ← exp_add,Int.cast_sub]
    congr 3
    ring

namespace Control

variable {T : Table} (d : Control T) {w u : Orbit T} {i j : ℤ}

/-- The decay rate for the scalar quantity. -/
def rate := -log (d.factor/(1+d.factor)) / d.K

/-- Rate pos. -/
theorem rate_pos : 0 < d.rate := by
  have hc := zero_lt_one.trans_le d.factor_one
  have hk : 0 < (d.K:ℝ) := by exact_mod_cast d.one
  exact div_pos (neg_pos.mpr (log_neg (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith)))) hk

/-- Ratio. -/
theorem ratio : exp (-d.rate*d.K) = d.factor/(1+d.factor) := by
  have hc := zero_lt_one.trans_le d.factor_one
  have hk : 0 < (d.K:ℝ) := by exact_mod_cast d.one
  rw [rate,neg_mul,div_mul_cancel₀ _ hk.ne',neg_neg,exp_log (by positivity)]

/-- One block. -/
theorem one_block (h : Agree w u (Icc i (i+d.K))) :
    D w u (i+d.K) ≤ exp (-d.rate*d.K)*D w u i ∧
    -D w u i ≤ exp (-d.rate*d.K)*(-D w u (i+d.K)) := by
  have ha := d.abs_drop h
  have hd := h.antitone (left_mem_Icc.mpr (by omega))
    (right_mem_Icc.mpr (by omega)) (by omega)
  have hc := zero_lt_one.trans_le d.factor_one
  rw [d.ratio,div_mul_eq_mul_div,div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hd,(le_abs_self _).trans ha]
  rw [le_div_iff₀ (by positivity)]
  linarith only [(neg_le_abs _).trans ha]

/-- The two scalar bounds of the common itinerary. -/
theorem scalar (h : Agree w u (Icc i j)) (hij : i ≤ j) :
    D w u j ≤ exp (d.rate*d.K)*exp (-d.rate*((j:ℝ)-i)) * max (D w u i) 0 ∧
    -D w u i ≤ exp (d.rate*d.K)*exp (-d.rate*((j:ℝ)-i)) * max (-D w u j) 0 := by
  have hk : 0 < (d.K:ℤ) := by have := d.one; omega
  constructor
  · simpa only [Int.cast_natCast] using
      exponential_steps hk d.rate_pos hij h.antitone (fun k hl hr => by
        rw [Int.cast_natCast]
        exact (d.one_block (h.mono (Icc_subset_Icc hl hr))).1)
  have hm : AntitoneOn (fun k => -D w u (-k)) (Icc (-j) (-i)) := by
    intro a ha b hb hab
    exact neg_le_neg (h.antitone (by simp only [mem_Icc] at *; omega)
      (by simp only [mem_Icc] at *; omega) (by omega))
  have hs (k : ℤ) (hl : -j ≤ k) (hr : k+d.K ≤ -i) :
      -D w u (-(k+d.K)) ≤ exp (-d.rate*(↑(d.K:ℤ)))*(-D w u (-k)) := by
    have hh : Agree w u (Icc (-(k+d.K)) (-(k+d.K)+d.K)) :=
      h.mono (Icc_subset_Icc (by omega) (by omega))
    rw [Int.cast_natCast]
    simpa only [show -(k+(d.K:ℤ))+d.K = -k by omega] using (d.one_block hh).2
  simpa only [neg_neg,Int.cast_natCast,Int.cast_neg,neg_sub_neg] using
    exponential_steps hk d.rate_pos (neg_le_neg hij) hm hs

end Control
end Flows.Billiards3D.Section
