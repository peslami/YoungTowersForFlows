module

public import Flows.Framework.Cancellation.WidthEnvelope

/-! # Uniform rate for the two density errors and the change of partner -/

@[expose] public section
open MeasureTheory Set Filter Function
namespace Flows.Framework
noncomputable section
variable {u v A J L η γ δ d : ℝ}

/-- Common majorant for one replacement.
Both density terms have the same bound. Use the larger of
their rate and the rate for the change of partner. -/
theorem replacement_majorant (hu : 0 < u) (hv : 0 < v) (ha : 0 ≤ A)
    (hj : 0 ≤ J) (hl : 0 ≤ L) (he : η < γ) (hd : d ≤ δ)
    (k : ℕ) {w : ℝ} (hw : 0 ≤ w) :
    let g := Real.sqrt (L * Real.exp (d*((k:ℝ)+1)))
    let f := J*u^k*g*w
    (5*g*(2*A)^η*v^k*w)/(1-(2:ℝ)^(η-γ)) + (f+f) ≤
      ((5*(2*A)^η/(1-(2:ℝ)^(η-γ)) + 2*J) * (Real.sqrt L * Real.exp (δ/2))) *
        (max u v * Real.exp (δ/2))^k * w := by
  intro g f
  let P := 5*(2*A)^η/(1-(2:ℝ)^(η-γ))
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (show (1:ℝ) < 2 by norm_num) (sub_neg.mpr he))
  have hp' : 0 ≤ P := by unfold P; positivity
  have hg : 0 ≤ g := Real.sqrt_nonneg _
  have hx := absorb_endpoint (b := max u v) (by positivity) hl hd k
  have h₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.le (le_max_left u v) k) hg).trans hx
  have h₂ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv.le (le_max_right u v) k) hg).trans hx
  calc
    _ = (P*(v^k*g) + 2*J*(u^k*g))*w := by unfold P f; ring
    _ ≤ (P*(Real.sqrt L * Real.exp (δ/2) * (max u v * Real.exp (δ/2))^k) +
        2*J*(Real.sqrt L * Real.exp (δ/2) * (max u v * Real.exp (δ/2))^k))*w := by
      exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h₂ hp')
        (mul_le_mul_of_nonneg_left h₁ (by positivity))) hw
    _ = _ := by unfold P; ring

/-- Uniform sum after the initial block.
Fix the width discount and decay factor before specifying
the visit exponent, scale or number of initial returns. -/
theorem replacement_tail (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hv' : v < 1)
    (ha : 0 ≤ A) (hj : 0 ≤ J) (hl : 0 ≤ L) (he : η < γ) :
    ∃ δ θ κ K : ℝ, 0 < δ ∧ 0 < θ ∧ θ < 1 ∧ 0 < κ ∧ κ < 1 ∧ 0 ≤ K ∧
      ∀ {d : ℝ}, d ≤ δ → ∀ (W E : ℕ → ℝ), (∀ j, 0 ≤ W j) →
      ∀ start i : ℕ, start ≤ i →
      (∀ k, start ≤ k → k < i →
        let g := Real.sqrt (L * Real.exp (d*((k:ℝ)+1)))
        let f := J*u^k*g*W (i-k-1)
        E k ≤ (5*g*(2*A)^η*v^k*W (i-k-1))/(1-(2:ℝ)^(η-γ)) + (f+f)) →
      ∑ k ∈ Finset.Ico start i, E k ≤ K*κ^start*widthEnvelope θ W i := by
  obtain ⟨δ,θ,hδ,ht,ht'⟩ := common_rate (lt_max_of_lt_left hu) (max_lt hu' hv')
  let b := max u v * Real.exp (δ/2)
  have hb : 0 < b := by unfold b; positivity
  have ht₀ := hb.trans ht
  have hk := (div_lt_one ht₀).mpr ht
  have hp := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (show (1:ℝ) < 2 by norm_num) (sub_neg.mpr he))
  let C := (5*(2*A)^η/(1-(2:ℝ)^(η-γ)) + 2*J) * (Real.sqrt L * Real.exp (δ/2))
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨δ,θ,b/θ,C/θ/(1-b/θ),hδ,ht₀,ht',by positivity,hk,
    div_nonneg (by positivity) (sub_nonneg.mpr hk.le),?_⟩
  intro d hd W E hw start i hs h
  exact widthEnvelope_tail hb ht hc hs (hw i) fun k hk' hi =>
    (h k hk' hi).trans (replacement_majorant hu hv ha hj hl he hd k (hw _))

end
end Flows.Framework
