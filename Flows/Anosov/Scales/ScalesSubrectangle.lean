module

public import Flows.Anosov.Scales.ScalesFractions

/-! # Controlling the circuit on a subrectangle -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Relative

/-- Successive subtractions.
Project in the two coordinate directions. -/
theorem split_project (T : ℝ → ℝ → ℝ → ℝ → ℝ) (p q : ℝ → ℝ)
    (a b c d x z y v : ℝ) :
    T x z y v - (ell p x z / ell p a b) * (ell q y v / ell q c d) * T a b c d =
      project q c d (T x z) y v +
      (ell q y v / ell q c d) * project p a b (fun i j => T i j c d) x z := by
  unfold project
  ring

/-- Combined projection errors.
Control the error remaining after both subtractions. -/
theorem subrectangle (T : ℝ → ℝ → ℝ → ℝ → ℝ) (p q : ℝ → ℝ)
    {a b c d x z y v D η K w s : ℝ} (hq : Weight (Icc c d) D q) (hcd : c < d)
    (hy : y ∈ Icc c d) (hv : v ∈ Icc c d) (hη : 0 < η) (he : η ≤ 1)
    (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hf : |project q c d (T x z) y v| ≤ K*w*|z-x|^η*|v-y|^η)
    (hr : |project p a b (fun i j => T i j c d) x z| ≤ K*s*|z-x|^η*|d-c|^η) :
    |T x z y v - (ell p x z / ell p a b) * (ell q y v / ell q c d) * T a b c d| ≤
      K * (w + exp D / exp (-D) * s) * |z-x|^η * |v-y|^η := by
  rw [split_project]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (hq.fraction hcd hy hv hη he)
    (show 0 ≤ K*s*|z-x|^η by positivity)
  refine (add_le_add hf (mul_le_mul_of_nonneg_left hr (abs_nonneg _))).trans ?_
  convert add_le_add_right h (K*w*|z-x|^η*|v-y|^η) using 1 <;> ring

/-- Uniform fraction bound.
Compare relative and ordinary fractions on the full interval. -/
theorem fraction_bound {a b y v η D m : ℝ} {p : ℝ → ℝ}
    (hp : Weight (Icc a b) D p) (hab : a < b)
    (hy : y ∈ Icc a b) (hv : v ∈ Icc a b)
    (hη : 0 < η) (he : η ≤ 1) (hm : 0 < m) (hl : m ≤ |b-a|^η) :
    |ell p y v / ell p a b| ≤ (exp D / exp (-D) / m) * |v-y|^η := by
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hm).mpr ((mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans
    (hp.fraction hab hy hv hη he))

/-- Circuit size.
Separate the contribution of the whole rectangle from the two errors. -/
theorem circuit_size {T L u v X Y K R w s : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hR : 1 ≤ R) (hu : |u| ≤ R * X) (hv : |v| ≤ R * Y)
    (h : |T - u*v*L| ≤ K * (w + R*s) * X * Y) :
    |T| ≤ (K*R + R^2) * (w + s + |L|) * X * Y := by
  have hr : 0 < R := by linarith
  have ha : w + R*s ≤ R*(w + s + |L|) := by
    nlinarith [mul_nonneg hr.le (abs_nonneg L)]
  have hb : |L| ≤ w + s + |L| := by linarith
  have ht := abs_add_le (T-u*v*L) (u*v*L)
  rw [sub_add_cancel,abs_mul (u*v),abs_mul u] at ht
  refine ht.trans ((add_le_add
    (h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hK) hX) hY))
    (mul_le_mul (mul_le_mul hu hv (abs_nonneg _) (by positivity)) hb
      (abs_nonneg _) (by positivity))).trans_eq ?_)
  ring

/-- Two subrectangle estimates.
Apply the projected estimates in both directions. -/
theorem both_bounds {D η m K : ℝ} (hη : 0 < η) (he : η ≤ 1)
    (hm : 0 < m) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ → ℝ → ℝ → ℝ → ℝ) (p q : ℝ → ℝ)
      (a b c d : ℝ), a < b → c < d → m ≤ |b-a|^η → m ≤ |d-c|^η →
      Weight (Icc a b) D p → Weight (Icc c d) D q →
      ∀ w s : ℝ, 0 ≤ w → 0 ≤ s →
      ∀ x ∈ Icc a b, ∀ z ∈ Icc a b, ∀ y ∈ Icc c d, ∀ v ∈ Icc c d,
      |project q c d (T x z) y v| ≤ K*w*|z-x|^η*|v-y|^η →
      |project p a b (fun i j => T i j c d) x z| ≤ K*s*|z-x|^η*|d-c|^η →
      |T x z y v - (ell p x z / ell p a b) * (ell q y v / ell q c d) * T a b c d| ≤
        C * (w + s) * |z-x|^η * |v-y|^η ∧
      |T x z y v| ≤ C * (w + s + |T a b c d|) * |z-x|^η * |v-y|^η := by
  let E := exp D / exp (-D)
  let R := max 1 (max E (E/m))
  have hr : 1 ≤ R := le_max_left _ _
  have hr' : 0 < R := one_pos.trans_le hr
  have h₁ : E ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : E/m ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K*R+R^2,by positivity,?_⟩
  intro T p q a b c d hab hcd hm₁ hm₂ hp hq w s hw hs x hx z hz y hy v hv hf hg
  have h := subrectangle T p q hq hcd hy hv hη he hK hs hf hg
  have h₃ : w + E*s ≤ w + R*s := by gcongr
  have h₄ := h.trans (show K*(w + E*s)*|z-x|^η*|v-y|^η ≤ K*(w + R*s)*|z-x|^η*|v-y|^η by gcongr)
  constructor
  · refine h₄.trans ?_
    have hl : K*(w+R*s) ≤ (K*R+R^2)*(w+s) := by
      calc
        _ ≤ K*(R*(w+s)) := mul_le_mul_of_nonneg_left (by nlinarith) hK
        _ = K*R*(w+s) := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (sq_nonneg _)
    gcongr
  exact circuit_size (by positivity) (by positivity) hK hw hs hr
    ((fraction_bound hp hab hx hz hη he hm hm₁).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity)))
    ((fraction_bound hq hcd hy hv hη he hm hm₂).trans
      (mul_le_mul_of_nonneg_right h₂ (by positivity))) h₄

end Flows.Anosov.Scales
