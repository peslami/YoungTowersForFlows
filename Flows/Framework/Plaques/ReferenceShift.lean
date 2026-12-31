module

public import Flows.Framework.Plaques.ReferenceBounds

/-! # Reference comparison for a delayed observation -/

@[expose] public section
open MeasureTheory Set Filter Function
open scoped ENNReal
namespace Flows.Framework
variable {X Y ι M : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace M] [MetricSpace M] [MetricSpace X] [MetricSpace Y] [MeasurableSpace ι]
    {ψ : BorelFlow M} {T : YoungStructure ψ X Y ι}
    {u : Profile X Y} {g : M → ℝ} {r : (M → ℝ) → ℝ → ℝ}
    {K R α L β C P d c q t s J : ℝ}

/-- Delayed comparison. If the delay exceeds
the elapsed time, both observations have a uniform bound. -/
theorem ReferenceBounds.delayed (h : ReferenceBounds T r α R P d)
    (hu : u.Regular K α R) (hg : HolderControl g 1 L) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hq : 0 < q) (hd : q ≤ d) :
    |u.observe ψ T.u T.ν (t-s) g - u.mass T.ν * r g t| ≤
      ((1+2*R)*(1+P)+P)*K*L*(1+s)*Real.exp (-q*(t-s)) := by
  have hk := hu.constant
  have hl := hg.nonneg
  have hp := h.constant
  have hr := zero_lt_one.trans_le hu.radius
  obtain ⟨ho,hm⟩ := T.observation_bounds hu hg (t-s)
  rcases le_total s t with he | he
  · let E := Real.exp (-q*(t-s))
    have hE : 0 < E := Real.exp_pos _
    have ha : Real.exp (-d*(t-s)) ≤ E := Real.exp_le_exp.mpr (by nlinarith)
    refine (abs_sub_le _ (u.mass T.ν * r g (t-s)) _).trans ?_
    rw [← mul_sub,abs_mul]
    refine (add_le_add (h.compare u K hu L g hg _ (sub_nonneg.mpr he))
      (mul_le_mul hm (h.shift L g hg t s hs he) (abs_nonneg _) (by positivity))).trans ?_
    calc
      _ ≤ P*K*L*E + (1+2*R)*K*(P*L*(1+s)*E) := by gcongr
      _ ≤ P*K*L*(1+s)*E + (1+2*R)*K*((1+P)*L*(1+s)*E) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right (by positivity) (by linarith)) hE.le
        gcongr
        linarith
      _ = _ := by unfold E; ring
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ho (mul_le_mul hm (h.bound L g hg t ht)
    (abs_nonneg _) (by positivity))).trans ?_
  have hx : 1 ≤ Real.exp (-q*(t-s)) := Real.one_le_exp_iff.mpr (by nlinarith)
  calc
    _ = (1+2*R)*(1+P)*K*L*1*1 := by ring
    _ ≤ _ := by gcongr <;> linarith

/-- Absorption by the delay moment.
Reserve half of the delay exponent for the linear factor. -/
theorem absorb_delay (hc : 0 < c) (hq : q ≤ c/2) (hs : 0 ≤ s) (t : ℝ) :
    (1+s)*Real.exp (-q*(t-s)) ≤ (1+2/c)*Real.exp (-q*t)*Real.exp (c*s) := by
  have he := Real.add_one_le_exp (c/2*s)
  have ha : 1+s ≤ (1+2/c)*Real.exp (c/2*s) := by
    have h₁ : 1 ≤ Real.exp (c/2*s) := Real.one_le_exp_iff.mpr (by positivity)
    have h₂ : s ≤ 2/c * Real.exp (c/2*s) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      linarith
    linarith
  refine (mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans ?_
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

end Flows.Framework
