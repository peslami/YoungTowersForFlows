module

public import Flows.Framework.Profiles.TentContraction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # A cosine at one positive index

The tent has two affine pieces. Integrating each piece against
a cosine of period twice the width gives the exact multiplier.
Truncating the cosine leaves this calculation unchanged in
the interior of the support interval. -/

@[expose] public section
open MeasureTheory Real Set
noncomputable section
namespace Flows.Framework.Resonance
variable {r c s : ℝ}

/-- Oscillation at width r.
The half period is the width of the tent. -/
def oscillation (r s : ℝ) := cos (π*s/r)

/-- Truncated cosine.
Keep the two endpoints of the unit interval centered at zero. -/
def truncated (r c : ℝ) :=
  (Icc (-(1:ℝ)/2) (1/2)).indicator (fun s => c * oscillation r s)

/-- Half-period translation.
Subtracting one width reverses the sign. -/
theorem half_period (hr : 0 < r) (s : ℝ) : oscillation r (s-r) = -oscillation r s := by
  unfold oscillation
  rw [show π*(s-r)/r = π*s/r - π by field_simp,cos_sub_pi]

/-- Primitive on one affine piece.
Use the same formula for both slopes of the tent. -/
def affinePrimitive (r s k z : ℝ) :=
  -((r+k*z)*(r/π)) * sin (π*(s-z)/r) + k*(r/π)^2 * oscillation r (s-z)

/-- Integral against the affine weight.
The sine terms cancel on differentiating the primitive. -/
theorem affine_cosine (hr : 0 < r) (s k a b : ℝ) :
    (∫ z in a..b, (r+k*z) * oscillation r (s-z)) =
      affinePrimitive r s k b - affinePrimitive r s k a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro z _
    have he := (((hasDerivAt_id' z).const_sub s).const_mul π).div_const r
    have hd := ((((hasDerivAt_id' z).const_mul k).const_add r).mul_const (r/π)).neg
    unfold affinePrimitive oscillation
    convert (hd.mul he.sin).add (he.cos.const_mul (k*(r/π)^2)) using 1
    simp only [Pi.neg_apply]
    have := Real.pi_pos
    field_simp
    ring
  exact (show Continuous (fun z => (r+k*z) * oscillation r (s-z)) by
    unfold oscillation; fun_prop).intervalIntegrable _ _

/-- Tent multiplier.
At either endpoint the cosine is the negative of its central value. -/
theorem tent_cosine (hr : 0 < r) (s : ℝ) :
    tentAverage r (oscillation r) s = 4/π^2 * oscillation r s := by
  have hs : Function.support (fun z => tent r z * oscillation r (s-z)) ⊆ Ioc (-r) r := by
    intro z hz
    have h : |z| < r := lt_of_not_ge (fun h => left_ne_zero_of_mul hz (tent_zero h))
    exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have hc : Continuous (fun z => tent r z * oscillation r (s-z)) :=
    (continuous_tent r).mul (by unfold oscillation; fun_prop)
  rw [tent_translations,← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-r) 0)
      (hc.intervalIntegrable 0 r)]
  have hl : (∫ z in -r..0, tent r z * oscillation r (s-z)) =
      (r^2)⁻¹ * (∫ z in -r..0, (r+1*z) * oscillation r (s-z)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (neg_nonpos.mpr hr.le)] at hz
    dsimp only
    rw [tent,abs_of_nonpos hz.2,sub_neg_eq_add,max_eq_left (by linarith [hz.1]),
      div_eq_inv_mul,one_mul,mul_assoc]
  have hu : (∫ z in 0..r, tent r z * oscillation r (s-z)) =
      (r^2)⁻¹ * (∫ z in 0..r, (r+(-1)*z) * oscillation r (s-z)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le hr.le] at hz
    dsimp only
    rw [tent,abs_of_nonneg hz.1,max_eq_left (sub_nonneg.mpr hz.2),
      div_eq_inv_mul,neg_one_mul,← sub_eq_add_neg,mul_assoc]
  rw [hl,hu,affine_cosine hr,affine_cosine hr]
  have he := half_period hr (s+r)
  rw [add_sub_cancel_right] at he
  simp only [affinePrimitive,sub_zero,sub_neg_eq_add,show oscillation r (s+r) = -oscillation r s by
    rw [he,neg_neg],half_period hr]
  have := Real.pi_pos
  field_simp
  ring

/-- Truncation outside the averaging interval.
The entire tent stays inside the support at the given height. -/
theorem truncated_average (hr : 0 < r) (hs : |s| + r ≤ 1/2) (c : ℝ) :
    tentAverage r (truncated r c) s = c * (4/π^2 * oscillation r s) := by
  rw [← tent_cosine hr,tent_translations,tent_translations,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rcases le_or_gt r |z| with h | h
  · simp [tent_zero h]
  have hm : s-z ∈ Icc (-(1:ℝ)/2) (1/2) := by
    have he := (abs_sub s z).trans (add_le_add le_rfl h.le)
    simpa only [neg_div,mem_Icc] using abs_le.mp (he.trans hs)
  rw [truncated,indicator_of_mem hm,mul_left_comm]

/-- For Remark 6.8. Interior formula at positive indices.
The output subtracts two averages with opposite signs. -/
theorem output_inside (Q : ℝ) {j : ℕ} (hj : j ≠ 0) (c : ℝ)
    (hs : |s| + 2*dyadicWidth Q j ≤ 1/2) :
    heightOutput Q j (truncated (dyadicWidth Q j) c) s =
      8*c/π^2 * oscillation (dyadicWidth Q j) s := by
  have hr : 0 < dyadicWidth Q j := by unfold dyadicWidth; positivity
  have ht : |s-dyadicWidth Q j| + dyadicWidth Q j ≤ 1/2 := by
    have hh := abs_sub s (dyadicWidth Q j)
    rw [abs_of_pos hr] at hh
    linarith
  simp only [heightOutput,ite_eq_right hj]
  rw [truncated_average hr (by linarith : |s| + dyadicWidth Q j ≤ 1/2),
    truncated_average hr ht,half_period hr]
  ring

/-- Interior square integral.
The oscillating term in the primitive costs at most a width
divided by twice pi on any interval. -/
theorem cosine_square (hr : 0 < r) (a b : ℝ) :
    (b-a)/2 - r/(2*π) ≤ ∫ s in a..b, oscillation r s ^ 2 := by
  let F := fun z : ℝ => z/2 + r/(4*π)*sin (2*(π*z/r))
  have hd (z : ℝ) : HasDerivAt F (oscillation r z ^ 2) z := by
    have hz := (((hasDerivAt_id' z).const_mul π).div_const r).const_mul 2
    convert ((hasDerivAt_id' z).div_const 2).add (hz.sin.const_mul (r/(4*π))) using 1
    rw [oscillation,cos_two_mul]
    have := Real.pi_pos
    field_simp
    ring
  have hc : Continuous (fun z => oscillation r z ^ 2) := by unfold oscillation; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) (hc.intervalIntegrable _ _)]
  have hp : 0 ≤ r/(4*π) := by positivity
  unfold F
  have hl := mul_le_mul_of_nonneg_left (neg_one_le_sin (2*(π*b/r))) hp
  have hu := mul_le_mul_of_nonneg_left (sin_le_one (2*(π*a/r))) hp
  rw [show r/(2*π) = 2 * (r/(4*π)) by ring]
  linarith only [hl,hu]

end Flows.Framework.Resonance
