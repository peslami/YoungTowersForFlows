import Flows.Billiards3D.Exchange.LogRanges

/-! # Compare each side of the split endpoint density separately -/

open Set Billiard3D Real
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Section.Curvature

variable {T : Table} {d : Control T} {D β e a R : ℝ} {w u : Orbit T} {i : ℤ} {N k n m q : ℕ}

/-- Logarithms of the two factors in the endpoint density.
The separation determinant is paired with the earlier half. -/
def leftLog (w : Orbit T) (k n m q : ℕ) :=
  log (w.cosine (-(n:ℤ))) - log (jac w (-(n:ℤ)) m) - log (separationArea w (2*k) m q)

/-- Right log. -/
def rightLog (w : Orbit T) (k n q : ℕ) := log (w.cosine n) - log (jac w (2*k) q)

/-- Cost summand. -/
theorem cost_summand (w u : Orbit T) (i : ℤ) {m j : ℕ} (hj : j ≤ m+1) :
    cost w u (i+j) ≤ ∑ t ∈ Finset.range (m+2), cost w u (i+t) :=
  Finset.single_le_sum (f := fun t : ℕ => cost w u (i+t)) (fun _ _ => cost_nonneg _ _ _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

/-- Envelope pos. -/
theorem envelope_pos (ha : 0 < a) (hD : 0 < D) (k : ℕ) : 0 < envelope D a k :=
  mul_pos (mul_pos hD (inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))))) (exp_pos _)

variable (h : TerminalDecay T β e a D N) (ha : 0 < a) (hD : 0 < D) (hN : N ≤ k) (hk : 0 < k)
include h ha hD hN hk

/-- Incidence and each comparison at the intermediate collision. -/
theorem left_errors (b : Bounds d R) (hl : LeftEnd w u β e k n)
    (hm : n+2*k = m+1) (hq : k ≤ q) :
    |log (u.cosine (-(n:ℤ))) - log (w.cosine (-(n:ℤ)))| ≤ R * envelope D a k ∧
    ‖K u (2*k) m - K w (2*k) m‖ ≤ coeff d R * envelope D a k ∧
    ‖K u.rev (-(2*k)) q - K w.rev (-(2*k)) q‖ ≤
      coeff d R * envelope D a k + 2*d.δ⁻¹ * factor d^k ∧
    cost w u (2*k) ≤ envelope D a k := by
  obtain ⟨h₁,h₂⟩ := left_sum h ha hD hN hk hl d
  rw [hm] at h₁
  have h₃ := cost_summand w u (-(n:ℤ)) (m := m) (Nat.zero_le _)
  have h₄ := cost_summand w u (-(n:ℤ)) (m := m) (le_refl _)
  rw [Nat.cast_zero,add_zero] at h₃
  rw [show -(n:ℤ)+↑(m+1) = 2*k by omega] at h₄
  refine ⟨(log_cosine b hl.balls (i := -(n:ℤ)) (by rw [mem_Icc]; omega)).trans
    (mul_le_mul_of_nonneg_left (h₃.trans h₁) (zero_le_one.trans b.one)),?_,?_,h₄.trans h₁⟩
  · have hv := compare_source d b.one b.radius m (i := 2*k)
      (hl.balls.mono (Icc_subset_Icc (by omega) (by omega)))
    refine hv.trans (mul_le_mul_of_nonneg_left ?_ (coeff_nonneg d b.one))
    have ht := sum_weighted d w u (-(n:ℤ)) (m+1)
    rw [show -(n:ℤ)+↑(m+1) = 2*k by omega] at ht
    exact ht.trans h₁
  have hv := compare_earlier d b.one b.radius k q q hq hq (i := -(2*k))
    (hl.balls.rev (by intro j hj; rw [mem_Icc] at hj ⊢; omega))
  exact hv.trans (add_le_add_left (mul_le_mul_of_nonneg_left h₂ (coeff_nonneg d b.one)) _)

/-- Right incidence. -/
theorem right_incidence (b : Bounds d R) (hr : RightEnd w u β e n)
    (hq : 2*k+q+1 = n) :
    |log (u.cosine n)-log (w.cosine n)| ≤ R * envelope D a k := by
  have h₁ := right_sum h ha hD hN hk hr (by omega)
  rw [show n-2*k = q+1 by omega] at h₁
  have h₂ := cost_summand w u (2*k) (m := q) (le_refl _)
  rw [show 2*(k:ℤ)+↑(q+1) = n by omega] at h₂
  exact (log_cosine b hr.balls (i := n) (by rw [mem_Icc]; omega)).trans
    (mul_le_mul_of_nonneg_left (h₂.trans h₁) (zero_le_one.trans b.one))

omit h ha hD hN hk in
/-- Abs log diff. -/
theorem abs_log_diff {x y z X Y Z : ℝ} :
    |(x-y-z)-(X-Y-Z)| ≤ |x-X|+|y-Y|+|z-Z| := by
  rw [show x-y-z-(X-Y-Z) = (x-X)-(y-Y)-(z-Z) by ring]
  exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)

omit hN hk in
/-- Logarithmic error on either side of the split.
The same coefficient works for all lengths and endpoint positions. -/
theorem log_ends (hT : T.FiniteHorizon) (d : Control T) :
    ∃ B : ℝ, 0 < B ∧ ∀ k n m q : ℕ, N ≤ k → 0 < k → 4*k ≤ n →
      n+2*k = m+1 → 2*k+q+1 = n → ∀ w u : Orbit T,
      (LeftEnd w u β e k n →
        |leftLog u k n m q - leftLog w k n m q| ≤ B * (envelope D a k + factor d^k)) ∧
      (RightEnd w u β e n →
        |rightLog u k n q - rightLog w k n q| ≤ B * (envelope D a k + factor d^k)) := by
  obtain ⟨R,b⟩ := bounds d
  obtain ⟨J,hJ,jacBound⟩ := logj d
  obtain ⟨S,hS,sepBound⟩ := log_separation hT d
  have hp := zero_lt_one.trans_le b.one
  have hd := d.gap.1
  have hc := coeff_nonneg d b.one
  let B := R+J+S*(2*coeff d R+1+2*d.δ⁻¹)
  have hb : 0 < B := by unfold B; positivity
  refine ⟨B,hb,?_⟩
  intro k n m q hN hk hn hm hq w u
  have he := envelope_pos ha hD k
  have hf := pow_pos (factor_pos d) k
  constructor
  · intro hl
    obtain ⟨h₁,h₂,h₃,h₄⟩ := left_errors h ha hD hN hk b hl hm (q := q) (by omega)
    have hs := sepBound w u (2*k) (hl.balls.mono (singleton_subset_iff.mpr
      (by rw [mem_Icc]; omega))) m q m q
    have h₅ := hs.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add h₂ h₃) h₄) hS.le)
    have hj := jacBound w u (-(n:ℤ)) m (hl.balls.mono (Icc_subset_Icc le_rfl (by omega)))
    have ht := (left_sum h ha hD hN hk hl d).1
    rw [hm] at ht
    have h₆ := hj.trans (mul_le_mul_of_nonneg_left ht hJ.le)
    unfold leftLog B
    refine abs_log_diff.trans ?_
    linarith only [h₁,h₅,h₆,mul_nonneg (show 0 ≤ R+J+S*(2*coeff d R+1) by positivity) hf.le,
      mul_nonneg (show 0 ≤ S*(2*d.δ⁻¹) by positivity) he.le]
  intro hr
  have h₁ := right_incidence h ha hD hN hk b hr hq
  have hj := jacBound w u (2*k) q (hr.balls.mono (Icc_subset_Icc (by omega) (by omega)))
  have ht := right_sum h ha hD hN hk hr (by omega)
  rw [show n-2*k = q+1 by omega] at ht
  have h₂ := hj.trans (mul_le_mul_of_nonneg_left ht hJ.le)
  rw [rightLog,rightLog,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [← add_mul]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right hf.le) he.le hb.le

/-- Section density in the two endpoint positions.
The application uses a positive half-length. -/
def endDensity (w : Orbit T) (n : ℕ) :=
  w.cosine (-(n:ℤ)) * w.cosine n / jac w (-(n:ℤ)) (n+(n-1))

omit h ha hD hN hk in
/-- End density pos. -/
theorem endDensity_pos (w : Orbit T) (n : ℕ) : 0 < endDensity w n :=
  div_pos (mul_pos (w.cosine_pos _) (w.cosine_pos _)) (jac_pos _ _ _)

omit h ha hD hN hk in
/-- End density split. -/
theorem endDensity_split (hT : T.FiniteHorizon) (d : Control T) (w : Orbit T)
    (hm : n+2*k = m+1) (hq : 2*k+q+1 = n) :
    log (endDensity w n) = leftLog w k n m q + rightLog w k n q := by
  rw [endDensity,Real.log_div (mul_pos (w.cosine_pos _) (w.cosine_pos _)).ne'
    (jac_pos _ _ _).ne',Real.log_mul (w.cosine_pos _).ne' (w.cosine_pos _).ne',
    show n+(n-1) = m+1+q by omega,jac_split]
  rw [show -(n:ℤ)+m+1 = 2*k by omega,
    Real.log_mul (mul_pos (jac_pos _ _ _) (jac_pos _ _ _)).ne'
      (separation_pos hT d w _ _ _).ne',
    Real.log_mul (jac_pos _ _ _).ne' (jac_pos _ _ _).ne',leftLog,rightLog]
  ring

omit h ha hD hN hk in
/-- Decay envelope. -/
theorem decay_envelope (d : Control T) (ha : 0 < a) (hD : 0 < D) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ k : ℕ,
      envelope D a k + factor d^k ≤ L * exp (-c*k) := by
  have hl := sub_pos.mpr (exp_lt_one_iff.mpr (show -a < 0 by linarith))
  have hf := neg_pos.mpr (log_neg (factor_pos d) (factor_lt d))
  refine ⟨D*(1-exp (-a))⁻¹+1,_,by positivity,lt_min ha hf,fun k => ?_⟩
  have hk : (0:ℝ) ≤ k := by positivity
  rw [envelope,add_mul,one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hk)) (by positivity)) ?_
  have ht := neg_le_neg (min_le_right a (-log (factor d)))
  rw [neg_neg] at ht
  exact le_trans (le_of_eq (by rw [mul_comm,exp_nat_mul,exp_log (factor_pos d)]))
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hk))

omit hN hk in
/-- The finite exchange in logarithmic coordinates.
Each term is compared with the trajectory sharing its endpoint. -/
theorem log_ratio (hT : T.FiniteHorizon) (d : Control T) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ k n : ℕ, N ≤ k → 0 < k → 4*k ≤ n →
      ∀ w u x y : Orbit T, LeftEnd w x β e k n → RightEnd u x β e n →
      LeftEnd u y β e k n → RightEnd w y β e n →
      |log (endDensity w n * endDensity u n) - log (endDensity x n * endDensity y n)| ≤
        L * exp (-c*k) := by
  obtain ⟨B,hB,h₁⟩ := log_ends h ha hD hT d
  obtain ⟨L,c,hL,hc,h₂⟩ := decay_envelope d ha hD
  refine ⟨4*B*L,c,by positivity,hc,?_⟩
  intro k n hk₀ hk hn w u x y hwx hux huy hwy
  let m := n+2*k-1
  let q := n-2*k-1
  have hm : n+2*k = m+1 := by unfold m; omega
  have hq : 2*k+q+1 = n := by unfold q; omega
  have H := h₁ k n m q hk₀ hk hn hm hq
  have h₃ := abs_le.mp ((H w x).1 hwx)
  have h₄ := abs_le.mp ((H u x).2 hux)
  have h₅ := abs_le.mp ((H u y).1 huy)
  have h₆ := abs_le.mp ((H w y).2 hwy)
  have h₇ := mul_le_mul_of_nonneg_left (h₂ k) hB.le
  rw [Real.log_mul (endDensity_pos _ _).ne' (endDensity_pos _ _).ne',
    Real.log_mul (endDensity_pos _ _).ne' (endDensity_pos _ _).ne',
    endDensity_split hT d w hm hq,endDensity_split hT d u hm hq,
    endDensity_split hT d x hm hq,endDensity_split hT d y hm hq]
  exact abs_le.mpr ⟨by linarith only [h₃.2,h₄.2,h₅.2,h₆.2,h₇],
    by linarith only [h₃.1,h₄.1,h₅.1,h₆.1,h₇]⟩

omit h ha hD hN hk in
/-- Density ratio. -/
theorem density_ratio {x y L c : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hL : 0 < L) (hc : 0 < c) (hm : m ≤ 4*k+3)
    (he : |log x-log y| ≤ L * exp (-c*k)) :
    x ≤ (1+(exp L*L*exp c)*exp (-(c/4)*m))*y := by
  let t := L*exp (-c*k)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ L := mul_le_of_le_one_right hL.le
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
  have h₁ : exp t ≤ 1+exp L*t := by
    have hv := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos t).le
    rw [← exp_add,add_neg_cancel,exp_zero] at hv
    linarith only [hv,mul_le_mul_of_nonneg_right (exp_le_exp.mpr hu) ht.le]
  have h₂ : exp (-c*k) ≤ exp c * exp (-(c/4)*m) := by
    rw [← exp_add,exp_le_exp]
    have hv : (m:ℝ) ≤ 4*k+3 := by exact_mod_cast hm
    linarith only [hc,mul_le_mul_of_nonneg_left hv hc.le]
  have h₃ := exp_le_exp.mpr (sub_le_iff_le_add.mp (le_trans (le_abs_self _) he))
  rw [exp_log hx,exp_add,exp_log hy] at h₃
  refine h₃.trans (mul_le_mul_of_nonneg_right (h₁.trans (add_le_add le_rfl ?_)) hy.le)
  unfold t
  rw [← mul_assoc, mul_assoc (exp L * L)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

omit hN hk in
/-- The upper density comparison with exponential excess.
The parameter m is the length of the word prescribed to the right of zero. -/
theorem finite_ratio (hT : T.FiniteHorizon) (d : Control T) :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧ ∀ k n m : ℕ, N ≤ k → 0 < k → 4*k ≤ n → m ≤ 4*k+3 →
      ∀ w u x y : Orbit T, LeftEnd w x β e k n → RightEnd u x β e n →
      LeftEnd u y β e k n → RightEnd w y β e n →
      endDensity w n * endDensity u n ≤
        (1+B*exp (-c*m)) * (endDensity x n * endDensity y n) := by
  obtain ⟨L,c,hL,hc,h₁⟩ := log_ratio h ha hD hT d
  refine ⟨exp L * L * exp c,c/4,by positivity,by positivity,?_⟩
  intro k n m hk₀ hk hn hm w u x y hwx hux huy hwy
  exact density_ratio (mul_pos (endDensity_pos _ _) (endDensity_pos _ _))
    (mul_pos (endDensity_pos _ _) (endDensity_pos _ _)) hL hc hm
      (h₁ k n hk₀ hk hn w u x y hwx hux huy hwy)
end Flows.Billiards3D.Section.Curvature
