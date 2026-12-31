module

public import Flows.Anosov.Scales.ScalesSideGeometry

/-! # Selecting one of three circuit values -/

@[expose] public section
open Set Metric Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' x y z u : ℝ}
    {Q : Band P n l} {R : Band P' n l'}

/-- Three candidates.
Apply the lower bounds for both widths and the projected term. -/
theorem choose_three {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (K : ℝ) :
    ∃ c > 0, ∀ w s L H V W : ℝ, 0 ≤ w → 0 ≤ s →
      a*w ≤ |H| → b*s ≤ |V| → d*|L| ≤ |W| + K*(w+s) →
      c*scale w s L ≤ |H| ∨ c*scale w s L ≤ |V| ∨ c*scale w s L ≤ |W| := by
  let E := max (max (1/a) (1/b)) (max (1/d) K)
  have h₁ : 1/a ≤ E := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : 1/b ≤ E := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : 1/d ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : K ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  have hE : 0 < E := (by positivity : 0 < 1/a).trans_le h₁
  refine ⟨1/(3*E+2*E^3),by positivity,?_⟩
  intro w s L H V W hw hs hh hv ht
  let N := max |H| (max |V| |W|)
  have h₅ : |H| ≤ N := le_max_left _ _
  have h₆ : |V| ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have h₇ : |W| ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hN := (abs_nonneg H).trans h₅
  have hw' : w ≤ E*N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hN)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ha,mul_comm]
    exact hh.trans h₅
  have hs' : s ≤ E*N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ hN)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hb,mul_comm]
    exact hv.trans h₆
  have ht' : |L| ≤ E*(N + E*(w+s)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₃ (by positivity))
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hd,mul_comm]
    exact ht.trans (add_le_add h₇ (mul_le_mul_of_nonneg_right h₄ (add_nonneg hw hs)))
  rw [← le_max_iff,← le_max_iff,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
  exact maximum_bound hw' hs' ht'

/-- Power bound.
Use the uniform bound on the stable diameter. -/
theorem Band.power (Q : Band P n l) {η : ℝ} (he : 0 < η) (he' : η ≤ 1)
    (hy : y ∈ Icc Q.c Q.d) (hu : u ∈ Icc Q.c Q.d) : |u-y| ^ η ≤ 4 := by
  calc
    _ ≤ (4:ℝ)^η := rpow_le_rpow (abs_nonneg _) (Q.stable_diameter hy hu) he.le
    _ ≤ (4:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) he'
    _ = _ := rpow_one _

/-- Projected lower bound.
Keep the additive error in the two short sides. -/
theorem projected_lower {f T U L D a b C w s : ℝ}
    (hd : D ≤ |f|) (ht : |T| = |L|) (ha : a ≤ 4) (hb : b ≤ 4)
    (ha' : 0 ≤ a) (hc : 0 ≤ C) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hu : |U-f*T| ≤ C*(w+s)*a*b) :
    D*|L| ≤ |U| + 16*C*(w+s) := by
  have he := (abs_sub_abs_le_abs_sub (f*T) U)
  rw [abs_mul,ht,abs_sub_comm] at he
  have h₁ := mul_le_mul_of_nonneg_left hb (show 0 ≤ C*(w+s)*a by positivity)
  have h₂ := mul_le_mul_of_nonneg_left ha (show 0 ≤ C*(w+s) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hd (abs_nonneg L)
  linarith


/-- Forward value.
Remove the orientation after taking absolute values. -/
theorem Paired.forward_value (h : Paired Q R) (y v : ℝ) :
    |circuit Q R R.c R.d y v| = |(A.coefficients Q.U.b).time Q.a Q.b y v| := by
  unfold circuit
  rcases R.image_ends Q.hor h.horizontal with ⟨he,hf⟩|⟨he,hf⟩
  · rw [he,hf]
  rw [he,hf,Circulation.Form.reverse_x,abs_neg]

/-- Additivity on a subinterval.
Restrict the second pair of endpoints. -/
theorem Additive.restrict {T : ℝ → ℝ → ℝ → ℝ → ℝ} {I J J' : Set ℝ}
    (h : Additive T I J) (hs : J' ⊆ J) : Additive T I J' where
  first x hx z hz u hu y hy v hv := h.first x hx z hz u hu y (hs hy) v (hs hv)
  second x hx z hz y hy v hv u hu :=
    h.second x hx z hz y (hs hy) v (hs hv) u (hs hu)
end Flows.Anosov.Scales
