module

public import Flows.Framework.Cancellation.EnvelopeStep

/-! # A common visit parameter and a strict coefficient for the final width -/

@[expose] public section
open Set
namespace Flows.Framework.YoungStructure.Realization
noncomputable section
variable {θ δ ε₀ b x A : ℝ}

/-- Common visit parameter.
For the fixed block length `N`, keep growth within the loss tolerance
`δ` and strictly below the reciprocal of the envelope discount `θ`. -/
theorem block_visit_parameter {M : Type*} [MetricSpace M] [MeasurableSpace M]
    {ψ : BorelFlow M} {X Y ι : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace ι]
    {T : YoungStructure ψ X Y ι} {Z : Set X}
    (H : Visits.Family T.F Z T.ν) (hθ : 0 < θ) (hθ' : θ < 1)
    (hδ : 0 < δ) (hε₀ : 0 < ε₀) (N : ℕ) :
    ∃ ε : Ioc (0 : ℝ) H.δ, ε.val ≤ ε₀ ∧ Real.exp (H.C*ε.val*N) ≤ 1+δ ∧
      θ*Real.exp (H.C*ε.val*N) < 1 := by
  obtain ⟨u,hu,hu'⟩ := exists_between (show (1:ℝ) < 1/θ from
    (lt_div_iff₀ hθ).mpr (by simpa using hθ'))
  obtain ⟨E,hE,hg⟩ := visit_parameter H N (lt_min hδ (sub_pos.mpr hu))
  let ε : Ioc (0 : ℝ) H.δ :=
    ⟨min H.δ (min ε₀ E),lt_min H.range_pos (lt_min hε₀ hE),min_le_left _ _⟩
  have he : ε.val ≤ min ε₀ E := min_le_right _ _
  obtain ⟨he₀,he'⟩ := le_min_iff.mp he
  have hx := hg ε he'
  refine ⟨ε,he₀,hx.trans (add_le_add le_rfl (min_le_left _ _)),?_⟩
  rw [mul_comm]
  apply (lt_div_iff₀ hθ).mp
  exact lt_of_le_of_lt (by linarith [min_le_right δ (u-1)]) hu'

/-- Strict factor for the current width.
Both the loss threshold `1-δ` and the square root of the
coefficient `b` in the squared norm bound lie below one. -/
theorem block_factor (hδ : 0 < δ) (hδ' : δ < 1/2) (hb : 0 < b) (hb' : b < 1) :
    0 < max (1-δ) (Real.sqrt b) ∧ max (1-δ) (Real.sqrt b) < 1 := by
  have hs := Real.sqrt_lt_sqrt hb.le hb'
  rw [Real.sqrt_one] at hs
  exact ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),max_lt (by linarith) hs⟩

/-- Passage from the squared norm to the width.
Apply the squared bound only when the norm `x` reaches the
threshold `(1-δ)*A`. Below it, the first factor suffices. -/
theorem block_factor_bound (hb : 0 < b) (hx : 0 ≤ x) (hA : 0 ≤ A)
    (hnear : (1-δ)*A ≤ x → x^2 ≤ b*A^2) :
    x ≤ max (1-δ) (Real.sqrt b)*A := by
  rw [max_mul_of_nonneg _ _ hA]
  rcases le_total x ((1-δ)*A) with hl | hu
  · exact hl.trans (le_max_left _ _)
  have hs := Real.sqrt_le_sqrt (hnear hu)
  rw [Real.sqrt_sq hx,Real.sqrt_mul hb.le,Real.sqrt_sq hA] at hs
  exact hs.trans (le_max_right _ _)

end
end Flows.Framework.YoungStructure.Realization
