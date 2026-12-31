module

public import Flows.Framework.Decay.WindowStep

/-! # Early and late times in the truncated estimate -/

@[expose] public section
open Set Filter
namespace Flows.Framework.WindowIteration
noncomputable section
variable {Z : Type*} {f : ℕ → ℝ → Z → ℝ}
    {C a b Q D c ξ T t q d H B : ℝ}
variable {L S : ℝ}

/-- Choice of parameters.
The lower scale controls the geometric series. The upper
intercept controls early times, including the zero index. -/
structure Parameters (C a b Q S D L c ξ : ℝ) : Prop where
  coefficient : 0 < C
  tail : 0 < a
  error : 0 < b
  scale : 0 ≤ Q
  cutoff : 0 < L
  late : 2*C ≤ b*L
  rate : 0 < c
  index : 0 < ξ
  loss : ξ * Real.log 2 ≤ a/2
  transfer : c*C ≤ a/2
  early : c*L ≤ ξ
  remainder : c ≤ b/2
  contraction : C * Real.exp (c*D-a/2*Q) * (∑' p, kernel a p) ≤ 1/2

/-- Early times.
The index factor absorbs the part of the cutoff that grows
linearly with the window index. -/
theorem Parameters.before (h : Parameters C a b Q S D L c ξ)
    {j : ℕ} (hq : q ≤ S + j*Real.log 2) (hd : d ≤ D) (ht : t ≤ d+L*q) :
    weight c ξ T t j ≤ Real.exp (c*(D+L*S)) := by
  apply Real.exp_le_exp.mpr
  have he : min t T ≤ D + L*(S+j*Real.log 2) :=
    (min_le_left _ _).trans (ht.trans (add_le_add hd (mul_le_mul_of_nonneg_left hq h.cutoff.le)))
  linarith [mul_le_mul_of_nonneg_left he h.rate.le,
    mul_le_mul_of_nonneg_right h.early (show 0 ≤ j*Real.log 2 by positivity)]

/-- Late times.
Half the error exponent pays for the scale and the other
half absorbs the growth of the truncated weight. -/
theorem Parameters.after (h : Parameters C a b Q S D L c ξ)
    (j : ℕ) (hq : 0 ≤ q) (hd : d ≤ D) (ht : d+L*q ≤ t) :
    c*min t T - ξ*Real.log 2*j + (C*q-b*(t-d)) ≤ c*D := by
  have he : 0 ≤ t-d := by linarith [mul_nonneg h.cutoff.le hq]
  have hx := h.index
  linarith [mul_le_mul_of_nonneg_left (min_le_left t T) h.rate.le,
    mul_le_mul_of_nonneg_left hd h.rate.le,
    mul_le_mul_of_nonneg_right h.late hq,
    mul_le_mul_of_nonneg_left ht h.error.le,
    mul_le_mul_of_nonneg_right h.remainder he,
    show 0 ≤ ξ*Real.log 2*j by positivity]

/-- Scale and delay bounds.
For each index choose its scale and delay independently of
the observation time. -/
def Recurrence (f : ℕ → ℝ → Z → ℝ) (C a b Q S D : ℝ) : Prop :=
  ∀ j : ℕ, ∃ q d : ℝ, Q ≤ q ∧ q ≤ S+j*Real.log 2 ∧ 0 ≤ d ∧ d ≤ D ∧
    ∀ t : ℝ, d ≤ t → ∀ z, Step f C a b q d t j z

/-- Uniform truncated bound.
The early-time estimate and the late-time contraction use
the same additive constant for every truncation. -/
theorem Parameters.truncated (h : Parameters C a b Q S D L c ξ)
    (hb : 0 < B) (hf : ∀ j t z, |f j t z| ≤ B) (hs : Recurrence f C a b Q S D) (T : ℝ) :
    Bound f c ξ T (2*(B*Real.exp (c*(D+L*S)) + C*Real.exp (c*D))) := by
  refine close ⟨_,initial h.rate h.index hb hf⟩ ?_
  intro H hH
  have hh := hH.1
  have hp := h.coefficient
  refine ⟨by positivity,fun j t z => ?_⟩
  obtain ⟨q,d,hq,hq',hd,hd',he⟩ := hs j
  have hq₀ := h.scale.trans hq
  rcases le_total t (d+L*q) with ht|ht
  · have hw := h.before (T := T) hq' hd' ht
    have hu := mul_le_mul hw (hf j t z) (abs_nonneg _) (Real.exp_pos _).le
    linarith [mul_pos hp (Real.exp_pos (c*D))]
  have ht' : d ≤ t := le_trans (le_add_of_nonneg_right (mul_nonneg h.cutoff.le hq₀)) ht
  refine ((he t ht' z).weighted h.tail h.rate h.index h.loss h.transfer hq hq₀ hd' hd hH).trans ?_
  have hu := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (h.after (T := T) j hq₀ hd' ht)) hp.le
  linarith [mul_le_mul_of_nonneg_right h.contraction hh,
    mul_pos hb (Real.exp_pos (c*(D+L*S)))]

end
end Flows.Framework.WindowIteration
