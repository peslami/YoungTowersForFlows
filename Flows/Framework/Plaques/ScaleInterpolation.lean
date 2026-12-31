module

public import Flows.Framework.Plaques.QuarterBounds
public import Flows.Framework.Plaques.ReferenceBounds

/-! # Trading half the exponent for decay in scale -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
variable {X Y M : Type*} [MeasurableSpace X] {K L R A B α γ r Q : ℝ}
    {u : Profile X Y}
noncomputable section

/-- Interpolation of two bounds.
The smaller of the two powers is at most their geometric mean. -/
theorem HeightBound.interpolate {v : ℝ → ℝ} {d : ℝ}
    (h : HeightBound v (K*d^α)) (h' : HeightBound v (K*r^α))
    (hk : 0 ≤ K) (ha : 0 ≤ α) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    HeightBound v (K*r^(α/2)*d^(α/2)) := by
  have he (s : ℝ) (hs : 0 ≤ s) : s^α = s^(α/2)*s^(α/2) := by
    rw [← Real.rpow_add_of_nonneg hs (by positivity) (by positivity)]
    ring_nf
  rcases le_total d r with hl | hl
  · apply h.mono
    rw [he d hd,← mul_assoc]
    gcongr
  apply h'.mono
  rw [he r hr,← mul_assoc]
  gcongr

/-- Scale comparison.
The width is positive and no greater than the dyadic factor. -/
theorem width_bounds (hq : 0 ≤ Q) (i : ℕ) :
    0 < dyadicWidth Q i ∧ dyadicWidth Q i ≤ (2:ℝ)⁻¹ ^ i ∧ (2:ℝ)⁻¹ ^ i ≤ 1 := by
  unfold dyadicWidth
  exact ⟨by positivity,mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by linarith)),pow_le_one₀ (by norm_num) (by norm_num)⟩

variable [MetricSpace X]

/-- Uniform scale estimates.
The zeroth input uses the original profile and the diameter bound.
At positive indices interpolate the scale and distance estimates. -/
theorem Profile.Regular.scale_bounds (h : u.Regular K α R)
    (hd : ∀ x z : X, dist x z ≤ 1) (hq : 0 ≤ Q) (i : ℕ) :
    let w := u.scaleInput Q i
    let D := K * ((2:ℝ)⁻¹ ^ i) ^ (α/2)
    (∀ x s, R+1 ≤ |s| → w.value x s = 0) ∧
    (∀ x, HeightBound (w.value x) D) ∧
    ∀ x z, HeightBound (fun s => w.value x s - w.value z s) (D * dist x z ^ (α/2)) := by
  have ha := h.exponent.1
  have hk := h.constant
  by_cases hi : i = 0
  · have hw := h.weaken hd (half_pos ha) (half_le_self ha.le)
      (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
    simpa only [hi,scaleInput,ite_true,pow_zero,Real.one_rpow,mul_one] using
      And.intro hw.support (And.intro hw.height hw.future)
  obtain ⟨hr,hl,hu⟩ := width_bounds hq i
  have he := hl.trans hu
  simp only [scaleInput,ite_eq_right hi]
  refine ⟨fun x s hs => Profile.quarter_support h.support _ x s ?_,fun x => ?_,fun x z => ?_⟩
  · rw [abs_of_pos hr]
    linarith
  · apply (h.quarter_height hr.le he x).mono
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_ge hr he
      (half_le_self ha.le)).trans (Real.rpow_le_rpow hr.le hl (half_pos ha).le)) hk.le
  obtain ⟨h₁,h₂⟩ := h.quarter_variation hr.le he x z
  apply (h₁.interpolate h₂ hk.le ha.le dist_nonneg hr.le).mono
  gcongr

end
end Flows.Framework
