module

public import Flows.Framework.Criteria.Coherence
public import Flows.Framework.Criteria.Symbolic

/-! # Relative displacement on the symbolic space

The bound from the gauge retains the scale factor but has a fixed error.
The second bound comes from the contraction of futures and is independent
of the scale. Combining them gives a uniform exponent on the symbolic space.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace Flows.Framework

variable {X Y ι H : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace H]
  [MeasurableSpace Y] {B : BranchData X Y ι} {π : H → Y}
  {ν : Measure Y} {lam ζ K b β C : ℝ}

/-- Projected shift. Only the stable variable is
projected. -/
def projectedShift (s : X → Y → ℝ) (π : H → Y) (x : X) (u : H) : ℝ :=
  s x (π u)

/-- Relative displacement estimate. The same exponent
and constant serve every scale, gauge and pair of futures. -/
def PrefixEstimate (B : BranchData X Y ι) (π : H → Y) (ν : Measure Y)
    (b β C M η : ℝ) : Prop :=
  ∀ (r L : ℝ), 0 < r → 1 ≤ L → ∀ (D : X → X → Y → ℝ≥0∞),
    (∀ x x', ∀ᵐ y ∂ν, ∀ v, magnitude B.shift x x' y v ≤ ENNReal.ofReal C * D x x' y) →
    ∀ x x', AlongPair B D ν b (C * r ^ (1 + 2 * β)) x x' →
    (∀ᵐ y ∂ν, D x x' y ≤ ENNReal.ofReal (C * r * L)) →
    ∀ u v, |displacement (projectedShift B.shift π) x x' u v| ≤
      M * r * L * dist u v ^ η

/-- Uniform relative estimate. Only the two specified
futures and their inverse images occur in the coherence hypotheses. -/
theorem StripEstimates.prefix_estimate (h : StripEstimates B lam ζ K)
    (hK : 0 ≤ K) (hd : ∀ x x' : X, dist x x' ≤ 1)
    (hf : ∀ i x x', dist (B.inverse i x) (B.inverse i x') ≤ lam * dist x x')
    (hp : CommonPrefixes B π) (hν : ν ≠ 0)
    (hb : 0 ≤ b) (hb' : b < 1) (hβ : 0 < β) (hC : 0 < C) :
    ∃ M η : ℝ, C ≤ M ∧ 0 < η ∧ PrefixEstimate B π ν b β C M η := by
  have hhalf : 0 < ζ / 2 := half_pos h.exponent
  have ha := Real.rpow_pos_of_pos h.positive (ζ / 2)
  have ha' := Real.rpow_lt_one h.positive.le h.strict hhalf
  have hdiv : 0 < 1 - b := sub_pos.mpr hb'
  let P := 2 * K + 2 * C * C + 2 * C * (C / (1 - b))
  obtain ⟨η,hη,hrel⟩ := relative_bound ha ha' hb hb' (show 0 < 2 * β by positivity)
    (show 0 ≤ 2 * K by positivity) (show 0 ≤ 2 * C * C by positivity)
    (show 0 ≤ 2 * C * (C / (1 - b)) by positivity)
  refine ⟨max C P, η, le_max_left _ _, hη, ?_⟩
  intro r L hr hL D hg x x' hcoh hsize u v
  have hL' := zero_le_one.trans hL
  by_cases huv : u = v
  · subst v
    simp [displacement, Real.zero_rpow hη.ne', sub_eq_add_neg, add_assoc]
  obtain ⟨w,y,z,hdist,hu,hv⟩ := hp u v huv
  change |displacement B.shift x x' (π u) (π v)| ≤ _
  rw [hu,hv,hdist]
  have h₂ := hcoh.prefix_bound hν hb hb' (by positivity) (by positivity) hsize h hC.le hg w y z
  refine (hrel w.length r L _ hr hL (h.geometric hK hd hf w x x' y z) ?_).trans ?_
  · refine h₂.trans_eq ?_
    ring
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C P) hr.le) hL') (by positivity)

end Flows.Framework
