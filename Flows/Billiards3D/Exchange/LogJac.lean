import Flows.Billiards3D.Exchange.LogArea

/-! # Logarithmic area along a common finite itinerary -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {d : Control T} {R : ℝ} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Plane change. -/
theorem plane_change {v v' : E3} (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) (X Y : Op) :
    ‖X * plane v - Y * plane v'‖ ≤ ‖X-Y‖ + ‖Y‖ * (2*‖v-v'‖) := by
  have hp : ‖plane v-plane v'‖ ≤ 2*‖v-v'‖ := by
    rw [plane,plane,sub_sub_sub_cancel_left,norm_sub_rev]
    exact rank_difference hv.le hv'.le
  rw [show X*plane v-Y*plane v' = (X-Y)*plane v + Y*(plane v-plane v') by rw [sub_mul,mul_sub]; abel]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (plane_norm hv)))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))))

/-- Cos floor. -/
theorem cos_floor (w u : Orbit T) (i : ℤ) :
    (w.cosine i)⁻¹ ≤ inverseCos w u i ∧ (u.cosine i)⁻¹ ≤ inverseCos w u i :=
  let h := lt_min (w.cosine_pos i) (u.cosine_pos i)
  ⟨inv_anti₀ h (min_le_left _ _),inv_anti₀ h (min_le_right _ _)⟩

/-- Rotation cost. -/
theorem rotation_cost (w u : Orbit T) (i : ℤ) :
    inverseCos w u i * ‖u.v i-w.v i‖ ≤ cost w u i :=
  (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg (dq w u i)))
    (zero_le_one.trans (inverseCos_one w u i))).trans (cost_first w u i)

/-- Projected change. -/
theorem projected_change (h : Bounds d R) (ha : Agree w u A) (hi : i ∈ A) (n m : ℕ) :
    ‖projected u i m-projected w i n‖ ≤
      ‖K u i m-K w i n‖ + (16*R^2 + 8*R*d.δ⁻¹ + 10*R)*cost w u i := by
  have hp := zero_lt_one.trans_le h.one
  have he := plane_change (u.v_unit i) (w.v_unit i) (out u i m) (out w i n)
  have ht := mul_le_mul_of_nonneg_right (out_norm h w i (cos_floor w u i).1 n)
    (show 0 ≤ 2*‖u.v i-w.v i‖ by positivity)
  have hh := mul_le_mul_of_nonneg_left (rotation_cost w u i) hp.le
  unfold projected
  linarith only [he,ht,hh,out_change d ha hi (h.radius _) h.one n m]

/-- Uniform coefficient for the logarithm of a flight area. -/
def flightCost (d : Control T) (R : ℝ) :=
  3 * R * (coeff d R + (16*R^2 + 8*R*d.δ⁻¹ + 10*R) + 1)

/-- Flight cost ge. -/
theorem flightCost_ge (h : Bounds d R) : 3*R ≤ flightCost d R := by
  have hp := zero_lt_one.trans_le h.one
  have hv := d.gap.1
  have hc := coeff_nonneg d h.one
  unfold flightCost
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))

/-- A single stretch with fixed source.
The previous errors have geometric weights. -/
theorem log_step (h : Bounds d R) (n : ℕ)
    (ha : Agree w u (Icc (i-↑(n+1)) (i+1))) :
    |log (stretch u i n) - log (stretch w i n)| ≤
      flightCost d R * (weighted d w u i (n+1) + cost w u (i+1)) := by
  have hi : i ∈ Icc (i-↑(n+1)) (i+1) := by rw [mem_Icc]; omega
  have ht := projected_change h ha hi n n
  have hl := length_change ha hi (by rw [mem_Icc]; omega)
  have hk := compare_source d h.one h.radius n
    (i := i) (ha.mono (Icc_subset_Icc le_rfl (by omega)))
  have hp := zero_lt_one.trans_le h.one
  have hv := d.gap.1
  have hc := coeff_nonneg d h.one
  have he : ‖projected u i n-projected w i n‖ + |w.length i-u.length i| ≤
      (coeff d R + (16*R^2 + 8*R*d.δ⁻¹ + 10*R) + 1) *
      (weighted d w u i (n+1) + cost w u (i+1)) := by
    have hm := cost_le d w u i (n+1)
    have hj := cost_nonneg w u (i+1)
    linarith only [ht,hl,hk,hm,
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 16*R^2 + 8*R*d.δ⁻¹ + 10*R by positivity),
      mul_nonneg (show 0 ≤ coeff d R + (16*R^2 + 8*R*d.δ⁻¹ + 10*R) by positivity) hj]
  refine (log_stretch h w u i n n).trans ?_
  rw [flightCost,← mul_assoc,mul_assoc (3*R)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- Log scalar. -/
theorem log_scalar {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : x⁻¹ ≤ R) (hb : y⁻¹ ≤ R) :
    |log x-log y| ≤ R * |x-y| := by
  have h {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : b⁻¹ ≤ R) :
      log a-log b ≤ R * |a-b| := by
    rw [← Real.log_div ha.ne' hb.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
    rw [show a/b-1 = b⁻¹*(a-b) by field_simp]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      |>.trans' (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr hb).le)
  have h' := h hy hx ha
  rw [abs_sub_comm] at h'
  exact abs_le.mpr ⟨by linarith only [h'],h hx hy hb⟩

/-- Log cosine. -/
theorem log_cosine (h : Bounds d R) (ha : Agree w u A) (hi : i ∈ A) :
    |log (u.cosine i)-log (w.cosine i)| ≤ R * cost w u i := by
  obtain ⟨hw,hu⟩ := cos_floor w u i
  refine (log_scalar (u.cosine_pos i) (w.cosine_pos i) hu hw).trans ?_
  have he := (data ha hi (h.radius _) h.one).2.1
  refine (mul_le_mul_of_nonneg_left he (zero_le_one.trans (inverseCos_one _ _ _))).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cost_first _ _ _) (zero_le_one.trans h.one)

/-- Counting each error once.
The final weighted sum pays for all subsequent stretches. -/
theorem log_budget (h : Bounds d R) {C : ℝ} (hc : 0 < C)
    (he : C * (1-factor d) = flightCost d R) (n : ℕ) (ha : Agree w u (Icc i (i+n+1))) :
    |log (jac u i n) - log (jac w i n)| + C * weighted d w u (i+n+1) (n+1) ≤
      (flightCost d R + C) * ∑ j ∈ Finset.range (n+2), cost w u (i+j) := by
  have hp := zero_lt_one.trans_le h.one
  induction n with
  | zero =>
    have hl := log_scalar (w.length_pos i) (u.length_pos i)
      ((inv_anti₀ d.gap.1 (d.lower w i)).trans h.short)
      ((inv_anti₀ d.gap.1 (d.lower u i)).trans h.short)
    have hh := hl.trans (mul_le_mul_of_nonneg_left
      (length_change ha (by rw [mem_Icc]; omega) (by rw [mem_Icc]; omega)) hp.le)
    rw [abs_sub_comm] at hh
    rw [jac_zero,jac_zero,Real.log_pow,Real.log_pow,← mul_sub,abs_mul,
      Nat.cast_zero,add_zero,weighted_step,weighted_zero,Finset.sum_range_succ,
      Finset.sum_range_one,Nat.cast_zero,add_zero,Nat.cast_one]
    norm_num only [Nat.cast_ofNat,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h₀ := cost_nonneg w u i
    have h₁ := cost_nonneg w u (i+1)
    have hm : 2*R ≤ flightCost d R := by linarith only [hp,flightCost_ge h]
    linarith only [hh,mul_le_mul_of_nonneg_right hm (add_nonneg h₀ h₁),
      mul_le_of_le_one_right (mul_nonneg hc.le h₀) (factor_lt d).le]
  | succ n ih =>
    have hi := ih (ha.mono (Icc_subset_Icc le_rfl (by omega)))
    have hs := log_step h n (w := w) (u := u) (i := i+n+1)
      (ha.mono (Icc_subset_Icc (by omega) (by omega)))
    rw [jac_succ,jac_succ,Real.log_mul (jac_pos u i n).ne' (stretch_pos u _ n).ne',
      Real.log_mul (jac_pos w i n).ne' (stretch_pos w _ n).ne',add_sub_add_comm,
      Finset.sum_range_succ,show i+↑(n.succ+1) = i+n+1+1 by omega,
      show i+↑n.succ+1 = i+n+1+1 by omega,weighted_step]
    refine (add_le_add_left ((abs_add_le _ _).trans (add_le_add le_rfl hs)) _).trans ?_
    linarith only [hi,congrArg (· * weighted d w u (i+n+1) (n+1)) he]

/-- the exchange estimate, logarithm of the point-source Jacobian.
The interval contains both endpoint collisions. -/
theorem logj (d : Control T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w u : Orbit T) (i : ℤ) (n : ℕ), Agree w u (Icc i (i+n+1)) →
      |log (jac u i n) - log (jac w i n)| ≤
        C * ∑ j ∈ Finset.range (n+2), cost w u (i+j) := by
  obtain ⟨R,h⟩ := bounds d
  have hp := zero_lt_one.trans_le h.one
  have hk := (show 0 < 3*R by positivity).trans_le (flightCost_ge h)
  have hf := sub_pos.mpr (factor_lt d)
  have hc := div_pos hk hf
  refine ⟨_,add_pos hk hc,fun w u i n ha => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg hc.le (weighted_nonneg d w u (i+n+1) (n+1)))).trans
    (log_budget h hc (div_mul_cancel₀ _ hf.ne') n ha)
end Flows.Billiards3D.Section.Curvature
