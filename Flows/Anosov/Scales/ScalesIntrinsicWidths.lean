module

public import Flows.Anosov.Scales.ScalesSideGeometry
public import Flows.Anosov.Scales.ScalesDiskDerivatives

/-! # Comparing coordinate and intrinsic widths -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n m : ℕ} {l l' x y C : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

/-- Comparability.
Use the same multiplicative constant in both directions. -/
def Comparable (K a b : ℝ) := a ≤ K*b ∧ b ≤ K*a

/-- Increasing the constant.
Retain comparability for nonnegative quantities. -/
theorem Comparable.mono {K H a b : ℝ} (h : Comparable K a b) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hk : K ≤ H) : Comparable H a b :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hk hb),
    h.2.trans (mul_le_mul_of_nonneg_right hk ha)⟩

/-- Length comparison.
Apply distortion to the product of a derivative and a width. -/
theorem Comparable.length {K f d w D u : ℝ} (h : Comparable K f d) (hK : 0 ≤ K)
    (hw : 0 ≤ w) (hd : Comparable (exp D) u (d*w)) :
    Comparable (exp D*K) u (f*w) := by
  constructor
  · refine hd.1.trans ?_
    rw [mul_assoc,← mul_assoc K]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.2 hw) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right h.1 hw).trans ?_
  rw [mul_assoc,mul_comm (exp D),mul_assoc]
  exact mul_le_mul_of_nonneg_left hd.2 hK

/-- Inverting a width estimate.
Use the fixed range of terminal lengths. -/
theorem Comparable.inverse {K f g w H L : ℝ} (h : Comparable K H (f*w))
    (hK : 0 ≤ K) (hl : 0 < l) (hs : l ≤ H) (hL : H ≤ L)
    (hg : 0 < g) (he : g*f = 1) :
    Comparable (K*max 1 (max L l⁻¹)) w g := by
  have h₁ := (le_max_left L l⁻¹).trans (le_max_right 1 _)
  have h₂ := (le_max_right L l⁻¹).trans (le_max_right 1 _)
  constructor
  · calc
      w = g*(f*w) := by rw [← mul_assoc,he,one_mul]
      _ ≤ g*(K*max 1 (max L l⁻¹)) := mul_le_mul_of_nonneg_left
        (h.2.trans (mul_le_mul_of_nonneg_left (hL.trans h₁) hK)) hg.le
      _ = _ := mul_comm _ _
  have ha : l*g ≤ K*w := by
    refine (mul_le_mul_of_nonneg_right (hs.trans h.1) hg.le).trans_eq ?_
    calc
      _ = K*((g*f)*w) := by ring
      _ = _ := by rw [he,one_mul]
  calc
    g = l⁻¹ * (l*g) := (inv_mul_cancel_left₀ hl.ne' g).symm
    _ ≤ max 1 (max L l⁻¹) * (K*w) :=
      mul_le_mul h₂ ha (mul_pos hl hg).le (zero_le_one.trans (le_max_left _ _))
    _ = _ := by ring

/-- Intrinsic widths.
Compare both short sides to the intrinsic expansion and contraction factors. -/
theorem intrinsic_widths (P : Parameters A) (hl : 0 < l) :
    ∃ K > 0, ∀ n (Q : Band P n l), ∀ x ∈ Icc Q.a Q.b, ∀ y ∈ Icc Q.c Q.d,
      let p := disk Q.U.b (x,y)
      Comparable K (Q.b-Q.a) (A.un (-n) (A.act n p)) ∧
      Comparable K |coord Q.S.g n Q.d - coord Q.S.g n Q.c| (A.st n p * (Q.d-Q.c)) := by
  obtain ⟨K,hK,h⟩ := derivatives (l := l) P
  have hm : 0 < max 1 (max P.L l⁻¹) := lt_max_of_lt_left zero_lt_one
  refine ⟨exp P.osc*K * max 1 (max P.L l⁻¹),by positivity,?_⟩
  intro n Q x hx y hy p
  obtain ⟨hu,hu',hs,hs'⟩ := h n Q x hx y hy
  have hw := sub_nonneg.mpr Q.hor.le
  have hv := sub_nonneg.mpr Q.ver.le
  have hp : 0 < A.un (-n) (A.act n p) := A.factor_pos A.unstable_line _ _
  have he : A.un (-n) (A.act n p) * A.un n p = 1 :=
    A.factor_reciprocal A.unstable_line (fun t z v => (A.invariant t z v).2.mp) n p
  obtain ⟨hf,hg⟩ := P.regular Q.track
  have ht := P.widths Q.U n Q.R Q.S Q.track
  obtain ⟨h₁,h₂⟩ := Passage.distortion hf hg P.rate P.length
    (fun _ hk => (ht _ hk.le).1) (fun _ hk => (ht _ hk.le).2) le_rfl
  have ha := width hf Q.hor Q.first.ge (Q.first.ge hx) h₁
  have hb := width hg Q.ver Q.second (Q.second hy) h₂
  have hH := Q.diameter (left_mem_Icc.mpr Q.hor.le) (right_mem_Icc.mpr Q.hor.le)
  have hd := Comparable.length ⟨hu,hu'⟩ hK.le hw (D := P.osc) ha
  have hg' := Comparable.length ⟨hs,hs'⟩ hK.le hv (D := P.osc) hb
  refine ⟨hd.inverse (by positivity) hl Q.reached hH hp he,?_⟩
  exact hg'.mono (abs_nonneg _) (mul_nonneg (A.factor_pos A.stable_line _ _).le hv)
    (le_mul_of_one_le_right (by positivity) (le_max_left _ _))

end Flows.Anosov.Scales
