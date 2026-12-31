module

public import Flows.Framework.Replacement.PastDecay
public import Flows.Framework.Recovery.WeightedIntegral

/-! # Exponential height bounds from pointwise decay

Retain half the rate in the height weight. The square of the
remaining exponential is integrable and gives a common constant
for values, derivatives and differences at a fixed height. -/

@[expose] public section
open MeasureTheory Filter Function Real
open scoped NNReal
noncomputable section
namespace Flows.Framework.YoungStructure.Realization
variable {c B γ : ℝ}

/-- Height bound at half the decay rate.
The same constant works for every measurable height section. -/
theorem weighted_of_decay (hc : 0 < c) :
    ∃ E : ℝ, 0 < E ∧ ∀ (f : ℝ → ℝ) (B : ℝ), 0 ≤ B → Measurable f →
      (∀ s, |f s| ≤ B * exp (-c*|s|)) → WeightedHeight f (c/2) 0 (E*B) := by
  let u := fun s : ℝ => exp (-(c/2*|s|))
  let E := Real.sqrt (∫ s, u s ^ 2) + 1
  have he : 0 < E := by unfold E; positivity
  have hu : HeightBound u E := by
    refine ⟨he.le,WeightedHeight.inverse_square (half_pos hc),?_⟩
    have hi : 0 ≤ ∫ s, u s ^ 2 := integral_nonneg fun _ => sq_nonneg _
    unfold E
    nlinarith [Real.sq_sqrt hi,Real.sqrt_nonneg (∫ s, u s ^ 2)]
  refine ⟨E,he,?_⟩
  intro f B hB hm hf
  have hb := hu.scale (a := B) (L := E*B) (by rw [abs_of_nonneg hB,mul_comm])
  refine HeightBound.majorize (by fun_prop) hb.2.1 (fun s => ?_) hb.1 hb.2.2
  rw [← sq_abs,abs_mul,add_zero,abs_of_pos (exp_pos _)]
  apply pow_le_pow_left₀ (by positivity)
  refine (mul_le_mul_of_nonneg_left (hf s) (exp_pos _).le).trans_eq ?_
  unfold u
  rw [mul_left_comm,← exp_add]
  ring_nf

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {v : X → ℝ → ℝ}

/-- Global Lipschitz bound in height.
For distances above one use the sum of the two size bounds. -/
theorem ProfileDecay.height_lip (hv : ProfileDecay v γ B c) (hc : 0 < c)
    (hb : 0 ≤ B) (x : X) : LipschitzWith (⟨2*B,by positivity⟩ : ℝ≥0) (v x) := by
  have h (s : ℝ) : B * exp (-c*|s|) ≤ B := mul_le_of_le_one_right hb
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (abs_nonneg _)))
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [Real.dist_eq,Real.dist_eq]
  change _ ≤ 2*B * |s-t|
  rcases le_total |s-t| 1 with hs | hs
  · exact (hv.height x s t hs).trans
      (mul_le_mul_of_nonneg_right (by linarith [h s]) (abs_nonneg _))
  rw [two_mul]
  exact (abs_sub _ _).trans ((add_le_add ((hv.size x s).trans (h s))
    ((hv.size x t).trans (h t))).trans (le_mul_of_one_le_right (by positivity) hs))

/-- Derivative at the original height.
Only the local Lipschitz estimate based at the given height
enters the derivative bound. -/
theorem ProfileDecay.height_deriv (hv : ProfileDecay v γ B c) (hb : 0 ≤ B)
    (x : X) (s : ℝ) : |deriv (v x) s| ≤ B * exp (-c*|s|) := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' (by positivity)
  refine Metric.eventually_nhds_iff.mpr ⟨1,one_pos,fun t ht => ?_⟩
  rw [Real.dist_eq,abs_sub_comm] at ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm,abs_sub_comm t]
  exact hv.height x s t ht.le

/-- Weighted estimates at fixed origins.
Each section is its own locally absolutely continuous
representative. The future estimate holds for every pair. -/
theorem decay_weighted (X : Type*) [MetricSpace X] [MeasurableSpace X] (hc : 0 < c) :
    ∃ E : ℝ, 0 < E ∧ ∀ {v : X → ℝ → ℝ} {γ B : ℝ}, 0 ≤ B → ProfileDecay v γ B c →
      (∀ x, WeightedHeight (v x) (c/2) 0 (E*B)) ∧
      (∀ x, ∃ h : SobolevLine (v x), WeightedHeight (deriv h.value) (c/2) 0 (E*B)) ∧
      ∀ x z, WeightedHeight (fun s => v x s - v z s) (c/2) 0 (E*B*dist x z ^ γ) := by
  obtain ⟨E,he,h⟩ := weighted_of_decay hc
  refine ⟨E,he,?_⟩
  intro v γ B hb hv
  have hm (x) : Measurable (v x) := Measurable.of_uncurry_left hv.measurable
  have hw (x) := h _ B hb (hm x) (hv.size x)
  refine ⟨hw,?_,?_⟩
  · intro x
    have hd := h _ B hb (measurable_deriv _) (hv.height_deriv hb x)
    have hl := hv.height_lip hc hb x
    exact ⟨⟨v x,EventuallyEq.rfl,fun _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,
      (memLp_two_iff_integrable_sq (hm x).aestronglyMeasurable).mpr
        ((hw x).ordinary (half_pos hc).le (hm x)).2.1,
      (memLp_two_iff_integrable_sq (measurable_deriv _).aestronglyMeasurable).mpr
        (hd.ordinary (half_pos hc).le (measurable_deriv _)).2.1⟩,hd⟩
  intro x z
  rw [mul_assoc]
  exact h _ _ (by positivity) ((hm x).sub (hm z))
    (fun s => (hv.spatial x z s).trans_eq (mul_right_comm _ _ _))

end Flows.Framework.YoungStructure.Realization
