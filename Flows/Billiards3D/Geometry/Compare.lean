import Flows.Billiards3D.Geometry.Source
import Flows.Billiards3D.Geometry.Alignment

/-! # Dependence on the collision data of a pair -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ}

/-- Geometric error at a single collision. -/
def gap (w u : Orbit T) (i : ℤ) := ‖dq w u i‖ + ‖dv w u i‖
/-- Inverse cos. -/
def inverseCos (w u : Orbit T) (i : ℤ) := (min (w.cosine i) (u.cosine i))⁻¹
/-- Cost. -/
def cost (w u : Orbit T) (i : ℤ) := inverseCos w u i ^ 3 * gap w u i

/-- Gap nonneg. -/
theorem gap_nonneg (w u : Orbit T) (i : ℤ) : 0 ≤ gap w u i := by unfold gap; positivity

/-- Inverse cos one. -/
theorem inverseCos_one (w u : Orbit T) (i : ℤ) : 1 ≤ inverseCos w u i :=
  (one_le_inv₀ (lt_min (w.cosine_pos i) (u.cosine_pos i))).mpr
    ((min_le_left _ _).trans (w.cosine_le_one i))

/-- Gap cost. -/
theorem gap_cost (w u : Orbit T) (i : ℤ) : gap w u i ≤ cost w u i :=
  le_mul_of_one_le_left (gap_nonneg w u i) (one_le_pow₀ (inverseCos_one w u i))

/-- Cost nonneg. -/
theorem cost_nonneg (w u : Orbit T) (i : ℤ) : 0 ≤ cost w u i :=
  (gap_nonneg w u i).trans (gap_cost w u i)

/-- Cost first. -/
theorem cost_first (w u : Orbit T) (i : ℤ) : inverseCos w u i * gap w u i ≤ cost w u i :=
  mul_le_mul_of_nonneg_right (le_self_pow₀ (inverseCos_one w u i) (by decide : (3:ℕ) ≠ 0))
    (gap_nonneg w u i)

/-- Cost second. -/
theorem cost_second (w u : Orbit T) (i : ℤ) :
    inverseCos w u i ^ 2 * gap w u i ≤ cost w u i :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (inverseCos_one w u i) (by decide : 2 ≤ 3))
    (gap_nonneg w u i)

variable {R : ℝ}

/-- Three comparisons on a single sphere. -/
theorem data (h : Agree w u A) (hi : i ∈ A) (hr : (w.radius i)⁻¹ ≤ R) (hR : 1 ≤ R) :
    ‖u.normal i - w.normal i‖ ≤ R*gap w u i ∧
    |u.cosine i - w.cosine i| ≤ R*gap w u i ∧
    ‖eta u i - eta w i‖ ≤ 3*R*gap w u i := by
  have hc := (h.cosine hi).trans (add_le_add (le_mul_of_one_le_left (norm_nonneg _) hR)
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  have hc' : |u.cosine i - w.cosine i| ≤ R * gap w u i := hc.trans_eq (by unfold gap; ring)
  have hn : ‖u.normal i - w.normal i‖ ≤ R*gap w u i := by
    rw [Orbit.normal,Orbit.normal,h.radius hi,← smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (w.radius_pos i))]
    exact mul_le_mul hr (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
      (zero_le_one.trans hR)
  refine ⟨hn,hc',?_⟩
  have he : eta u i - eta w i = (u.normal i - w.normal i) -
      ((u.cosine i - w.cosine i) • u.v i + w.cosine i • dv w u i) := by
    unfold eta transverse Orbit.cosine dv
    rw [sub_smul,smul_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,u.v_unit,
    abs_of_pos (w.cosine_pos i)]
  have hv : w.cosine i * ‖dv w u i‖ ≤ R*gap w u i :=
    mul_le_mul ((w.cosine_le_one i).trans hR) (le_add_of_nonneg_left (norm_nonneg _))
      (norm_nonneg _) (zero_le_one.trans hR)
  linarith only [hc',hn,hv]

/-- Inv cosine. -/
theorem inv_cosine (w u : Orbit T) (i : ℤ) :
    |(u.cosine i)⁻¹ - (w.cosine i)⁻¹| ≤ inverseCos w u i ^ 2 * |u.cosine i - w.cosine i| := by
  have hw := w.cosine_pos i
  have hu := u.cosine_pos i
  have hm := lt_min hw hu
  rw [show (u.cosine i)⁻¹ - (w.cosine i)⁻¹ =
    (u.cosine i)⁻¹*(w.cosine i)⁻¹*(w.cosine i - u.cosine i) by field_simp,
    abs_mul,abs_of_pos (by positivity : 0 < (u.cosine i)⁻¹*(w.cosine i)⁻¹),
    abs_sub_comm (w.cosine i),sq]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (inv_anti₀ hm (min_le_right _ _)) (inv_anti₀ hm (min_le_left _ _))
      (inv_pos.mpr hw).le (inv_pos.mpr hm).le) (abs_nonneg _)

end Flows.Billiards3D.Section.Curvature
end

/- The two scalar coefficients of the jump. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ} {R : ℝ}

/-- Diff smul. -/
theorem diff_smul (a b : ℝ) (X Y : Op) :
    ‖a • X - b • Y‖ ≤ |a-b| * ‖X‖ + |b| * ‖X-Y‖ := by
  rw [show a • X - b • Y = (a-b) • X + b • (X-Y) by rw [sub_smul a b X,smul_sub b X Y]; abel]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]

/-- J split. -/
theorem J_split (w : Orbit T) (i : ℤ) :
    J w i = (2*(w.radius i)⁻¹) •
      (w.cosine i • (1:Op) + (w.cosine i)⁻¹ • rank (eta w i)) := by
  rw [J,smul_add,smul_smul,smul_smul]
  congr 2 <;> ring

/-- Angular. -/
theorem angular (h : Agree w u A) (hi : i ∈ A) (hr : (w.radius i)⁻¹ ≤ R) (hR : 1 ≤ R) :
    ‖(u.cosine i)⁻¹ • rank (eta u i) - (w.cosine i)⁻¹ • rank (eta w i)‖ ≤
      7*R * cost w u i := by
  obtain ⟨_,hc,he⟩ := data h hi hr hR
  have hp := zero_le_one.trans hR
  have hv := zero_le_one.trans (inverseCos_one w u i)
  have hm := lt_min (w.cosine_pos i) (u.cosine_pos i)
  have hx := (inv_cosine w u i).trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  have ht := (rank_difference (eta_norm u i) (eta_norm w i)).trans
    (mul_le_mul_of_nonneg_left he (by norm_num))
  have hb : |(w.cosine i)⁻¹| ≤ inverseCos w u i := by
    rw [abs_of_pos (inv_pos.mpr (w.cosine_pos i))]
    exact inv_anti₀ hm (min_le_left _ _)
  refine (diff_smul _ _ _ _).trans ?_
  have ha := mul_le_mul_of_nonneg_left (rank_norm (eta_norm u i))
    (abs_nonneg ((u.cosine i)⁻¹ - (w.cosine i)⁻¹))
  have hh := mul_le_mul hb ht (norm_nonneg _) hv
  linarith only [ha,hx,hh,mul_le_mul_of_nonneg_left (cost_first w u i) hp,
    mul_le_mul_of_nonneg_left (cost_second w u i) hp]

/-- Uniform change of the jump across a common sphere. -/
theorem jump_difference (h : Agree w u A) (hi : i ∈ A) (hr : (w.radius i)⁻¹ ≤ R) (hR : 1 ≤ R) :
    ‖J u i - J w i‖ ≤ 16*R^2 * cost w u i := by
  have hp := zero_le_one.trans hR
  have hc := (data h hi hr hR).2.1.trans
    (mul_le_mul_of_nonneg_left (gap_cost w u i) hp)
  have ht : ‖u.cosine i • (1:Op) - w.cosine i • (1:Op)‖ ≤ R*cost w u i := by
    rw [← sub_smul (u.cosine i) (w.cosine i) (1:Op),norm_smul,Real.norm_eq_abs,
      show ‖(1:Op)‖ = 1 from ContinuousLinearMap.norm_id,mul_one]
    exact hc
  rw [J_split,J_split,h.radius hi,← smul_sub (2*(w.radius i)⁻¹) (_:Op) (_:Op),norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) (inv_pos.mpr (w.radius_pos i))),
    add_sub_add_comm]
  have hb := (norm_add_le _ _).trans (add_le_add ht (angular h hi hr hR))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
    hb (norm_nonneg _) (by positivity)).trans_eq (by ring)

end Flows.Billiards3D.Section.Curvature
end

/- Comparison at two corresponding collisions. -/
open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ} {R : ℝ}

/-- Contraction left. -/
theorem contraction_left {X : Op} (hx : ‖X‖ ≤ 1) (B : Op) : ‖X * B‖ ≤ ‖B‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans_eq (one_mul _))

/-- Contraction right. -/
theorem contraction_right {X : Op} (hx : ‖X‖ ≤ 1) (B : Op) : ‖B * X‖ ≤ ‖B‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_one _))

/-- Transport change. -/
theorem transport_change {P Q : Op} (hp : ‖P‖ ≤ 1) (hq : ‖Q‖ ≤ 1) (X Y : Op) :
    ‖P * X * P - Q * Y * Q‖ ≤ ‖X-Y‖ + ‖P-Q‖ * (‖X‖+‖Y‖) := by
  have he : P * X * P - Q * Y * Q =
      (P-Q)*X*P + Q*(X-Y)*P + Q*Y*(P-Q) := by rw [sub_mul,sub_mul,mul_sub,sub_mul,mul_sub]; abel
  rw [he]
  have h₁ := (contraction_right hp ((P-Q)*X)).trans (norm_mul_le _ _)
  have h₂ := (contraction_right hp (Q*(X-Y))).trans (contraction_left hq _)
  have h₃ := (norm_mul_le (Q*Y) (P-Q)).trans (mul_le_mul_of_nonneg_right
    (contraction_left hq _) (norm_nonneg _))
  refine (norm_add_le _ _).trans ?_
  linarith only [h₁,h₂,h₃,norm_add_le ((P-Q)*X*P) (Q*(X-Y)*P)]

variable (d : Control T)

/-- Data coefficient for one collision and flight. -/
def loss (d : Control T) (R : ℝ) := 16*R^2 + 8*R*d.δ⁻¹ + (d.δ⁻¹)^2

/-- Loss ge. -/
theorem loss_ge (hR : 1 ≤ R) : (d.δ⁻¹)^2 ≤ loss d R := by
  have hp := zero_le_one.trans hR
  have hd := d.gap.1
  unfold loss
  exact le_add_of_nonneg_left (by positivity)

/-- Out change. -/
theorem out_change (h : Agree w u A) (hi : i ∈ A) (hr : (w.radius i)⁻¹ ≤ R) (hR : 1 ≤ R)
    (n m : ℕ) :
    ‖out u i m - out w i n‖ ≤ ‖K u i m - K w i n‖ + (16*R^2 + 8*R*d.δ⁻¹)*cost w u i := by
  have hp := zero_le_one.trans hR
  have hd := d.gap.1
  have hw : ‖rho w i‖ ≤ 1 := reflect_norm (w.normal_unit i)
  have hu : ‖rho u i‖ ≤ 1 := reflect_norm (u.normal_unit i)
  have ht := (data h hi hr hR).1.trans
    (mul_le_mul_of_nonneg_left (gap_cost w u i) hp)
  have he : ‖rho u i-rho w i‖ ≤ 4*(R*cost w u i) :=
    (reflect_difference (u.normal_unit i) (w.normal_unit i)).trans
      (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hs := mul_le_mul he (add_le_add (K_upper d u i m) (K_upper d w i n))
    (by positivity) ((norm_nonneg _).trans he)
  unfold out theta
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  linarith only [transport_change hu hw (K u i m) (K w i n),hs,jump_difference h hi hr hR]

/-- Length change. -/
theorem length_change (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    |w.length i - u.length i| ≤ cost w u i + cost w u (i+1) := by
  rw [abs_sub_comm]
  exact (h.time hi hj).trans (add_le_add
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (gap_cost _ _ _))
    ((le_add_of_nonneg_right (norm_nonneg _)).trans (gap_cost _ _ _)))

/-- Uniform comparison across one step. -/
theorem K_change (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A)
    (hr : (w.radius i)⁻¹ ≤ R) (hR : 1 ≤ R) (n m : ℕ) :
    ‖K u (i+1) (m+1) - K w (i+1) (n+1)‖ ≤ factor d ^ 2 * ‖K u i m - K w i n‖ +
      loss d R * (cost w u i + cost w u (i+1)) := by
  rw [K_step,K_step]
  have he := (out_form u i m).estimate (out_form w i n)
    (u.length_pos i) (w.length_pos i) (factor_pos d).le d.gap.1
    (d.lower u i) (d.lower w i) (pull_bound d u i m) (pull_bound d w i n)
  have ht := mul_le_mul_of_nonneg_right (length_change h hi hj) (sq_nonneg d.δ⁻¹)
  have hv := mul_le_mul_of_nonneg_left (out_change d h hi hr hR n m) (sq_nonneg (factor d))
  have hh : 0 ≤ 16*R^2 + 8*R*d.δ⁻¹ := by
    have := zero_le_one.trans hR
    have := d.gap.1
    positivity
  have hv' := mul_le_mul_of_nonneg_right
    (pow_le_one₀ (factor_pos d).le (factor_lt d).le (n := 2)) (mul_nonneg hh (cost_nonneg w u i))
  unfold loss
  linarith only [he,ht,hv,hv',mul_nonneg hh (cost_nonneg w u (i+1))]

end Flows.Billiards3D.Section.Curvature
end

/- Iteration with the weights from the terminal collision. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} (d : Control T) (w u : Orbit T) (i : ℤ)

/-- Weighted sum of the incidence errors.
The first index in the common word is i-n. -/
def weighted (n : ℕ) :=
  ∑ j ∈ Finset.range (n+1), factor d ^ j * cost w u (i-j)

/-- Weighted zero. -/
theorem weighted_zero : weighted d w u i 0 = cost w u i := by simp [weighted]

/-- Weighted step. -/
theorem weighted_step (n : ℕ) :
    weighted d w u (i+1) (n+1) = cost w u (i+1) + factor d * weighted d w u i n := by
  unfold weighted
  rw [Finset.sum_range_succ',add_comm,Finset.mul_sum,pow_zero,one_mul,Nat.cast_zero,sub_zero]
  refine congrArg (cost w u (i+1) + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Nat.cast_succ,add_sub_add_right_eq_sub,pow_succ']
  ring

/-- Weighted nonneg. -/
theorem weighted_nonneg (n : ℕ) : 0 ≤ weighted d w u i n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (factor_pos d).le _) (cost_nonneg _ _ _)

/-- Cost le. -/
theorem cost_le (n : ℕ) : cost w u i ≤ weighted d w u i n := by
  cases n with
  | zero => rw [weighted_zero]
  | succ n =>
    have ht := weighted_step d w u (i-1) n
    rw [sub_add_cancel] at ht
    rw [ht]
    exact le_add_of_nonneg_right (mul_nonneg (factor_pos d).le (weighted_nonneg _ _ _ _ _))

/-- A coefficient absorbing the two neighboring costs. -/
def coeff (R : ℝ) := loss d R / (factor d * (1-factor d))

variable {R : ℝ}

/-- Coeff scale. -/
theorem coeff_scale {R : ℝ} :
    loss d R = coeff d R * (factor d - factor d ^ 2) := by
  have hv := factor_pos d
  have hu := sub_pos.mpr (factor_lt d)
  unfold coeff
  rw [show factor d - factor d ^ 2 = factor d * (1-factor d) by ring,
    div_mul_cancel₀ _ (mul_pos hv hu).ne']

/-- Coeff nonneg. -/
theorem coeff_nonneg (hR : 1 ≤ R) : 0 ≤ coeff d R :=
  div_nonneg ((sq_nonneg _).trans (loss_ge d hR))
    (mul_nonneg (factor_pos d).le (sub_nonneg.mpr (factor_lt d).le))

/-- Loss bound. -/
theorem loss_bound (hR : 1 ≤ R) :
    loss d R ≤ coeff d R * factor d ∧ coeff d R * factor d ≤ coeff d R := by
  constructor
  · rw [coeff_scale d (R := R)]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (coeff_nonneg d hR)
  exact mul_le_of_le_one_right (coeff_nonneg d hR) (factor_lt d).le

/-- Absorb. -/
theorem absorb (hR : 1 ≤ R) (n : ℕ) :
    factor d ^ 2 * (coeff d R * weighted d w u i n) +
        loss d R * (cost w u i + cost w u (i+1)) ≤
      coeff d R * weighted d w u (i+1) (n+1) := by
  have ht := mul_le_mul_of_nonneg_left (cost_le d w u i n)
    ((sq_nonneg _).trans (loss_ge d hR))
  have hu := mul_le_mul_of_nonneg_right (le_trans (loss_bound d hR).1 (loss_bound d hR).2)
    (cost_nonneg w u (i+1))
  have hv := congrArg (fun x => x * weighted d w u i n) (coeff_scale d (R := R))
  rw [weighted_step]
  linarith only [ht,hu,hv]

end Flows.Billiards3D.Section.Curvature
end

/- Two point sources on a common interval. -/
open Set Billiard3D Real
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {w u : Orbit T} {i : ℤ} {A : Set ℤ} {R : ℝ} (d : Control T)

/-- Initial change. -/
theorem initial_change (h : Agree w u A) (hi : i ∈ A) (hj : i+1 ∈ A) :
    ‖K u (i+1) 0 - K w (i+1) 0‖ ≤ (d.δ⁻¹)^2 * (cost w u i + cost w u (i+1)) := by
  have hp := w.length_pos i
  have hu := u.length_pos i
  have hh := length_change h hi hj
  have he : (u.length i)⁻¹ - (w.length i)⁻¹ =
      (u.length i)⁻¹ * (w.length i)⁻¹ * (w.length i - u.length i) := by field_simp
  rw [K_initial,K_initial,← sub_smul _ _ (1:Op),norm_smul,Real.norm_eq_abs,
    show ‖(1:Op)‖ = 1 from ContinuousLinearMap.norm_id,mul_one,he,abs_mul,
    abs_of_pos (by positivity : 0 < (u.length i)⁻¹ * (w.length i)⁻¹),sq]
  exact mul_le_mul (mul_le_mul (inv_anti₀ d.gap.1 (d.lower u i))
    (inv_anti₀ d.gap.1 (d.lower w i)) (inv_pos.mpr hp).le (inv_pos.mpr d.gap.1).le)
    hh (abs_nonneg _) (mul_nonneg (inv_pos.mpr d.gap.1).le (inv_pos.mpr d.gap.1).le)

/-- The source coincides with the first index of agreement. -/
theorem compare_source (hR : 1 ≤ R) (hr : ∀ j, (T.radius j)⁻¹ ≤ R) (n : ℕ)
    (h : Agree w u (Icc (i-↑(n+1)) i)) :
    ‖K u i n - K w i n‖ ≤ coeff d R * weighted d w u i (n+1) := by
  induction n generalizing i with
  | zero =>
    have hi : i-1 ∈ Icc (i-↑(0+1:ℕ)) i := by rw [mem_Icc]; omega
    have hh := initial_change d h hi (by rw [mem_Icc]; omega)
    have ht := weighted_step d w u (i-1) 0
    rw [weighted_zero,sub_add_cancel] at ht
    rw [sub_add_cancel] at hh
    rw [ht]
    have hv := (loss_ge d hR).trans (loss_bound d hR).1
    linarith only [hh,mul_le_mul_of_nonneg_right hv (cost_nonneg w u (i-1)),
      mul_le_mul_of_nonneg_right (hv.trans (loss_bound d hR).2) (cost_nonneg w u i)]
  | succ n ih =>
    have hi : i-1 ∈ Icc (i-↑(n.succ+1)) i := by rw [mem_Icc]; omega
    have ht := K_change d h hi (by rw [mem_Icc]; omega) (hr _) hR n n
    have hg := ih (i := i-1) (h.mono (Icc_subset_Icc (by omega) (by omega)))
    have hu := absorb d w u (i-1) hR (n+1)
    rw [sub_add_cancel] at ht hu
    exact ht.trans ((add_le_add_left
      (mul_le_mul_of_nonneg_left hg (sq_nonneg _)) _).trans hu)

/-- For Lemma 19.4. Sources strictly earlier than the common word. -/
theorem compare_earlier (hR : 1 ≤ R) (hr : ∀ j, (T.radius j)⁻¹ ≤ R) (n m p : ℕ)
    (hm : n ≤ m) (hp : n ≤ p) (h : Agree w u (Icc (i-n) i)) :
    ‖K u i m - K w i p‖ ≤ coeff d R * weighted d w u i n +
      2*d.δ⁻¹ * factor d ^ n := by
  induction n generalizing i m p with
  | zero =>
    rw [pow_zero,mul_one]
    refine (norm_sub_le _ _).trans ((add_le_add (K_upper d u i m) (K_upper d w i p)).trans ?_)
    rw [← two_mul]
    exact le_add_of_nonneg_left (mul_nonneg (coeff_nonneg d hR) (weighted_nonneg _ _ _ _ _))
  | succ n ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have hi : i-1 ∈ Icc (i-↑(n+1)) i := by rw [mem_Icc]; omega
    have ht := K_change d h hi (by rw [mem_Icc]; omega) (hr _) hR p m
    have hg := ih (i := i-1) m p (by omega) (by omega) (h.mono (Icc_subset_Icc (by omega) (by omega)))
    have hu := absorb d w u (i-1) hR n
    rw [sub_add_cancel] at ht hu
    have hv := mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (factor_pos d).le (factor_lt d).le (by decide : (2:ℕ) ≠ 0))
      (by have := d.gap.1; have := factor_pos d; positivity : 0 ≤ 2*d.δ⁻¹ * factor d ^ n)
    rw [pow_succ]
    linarith only [ht,hu,hv,mul_le_mul_of_nonneg_left hg (sq_nonneg (factor d))]

end Flows.Billiards3D.Section.Curvature
end
