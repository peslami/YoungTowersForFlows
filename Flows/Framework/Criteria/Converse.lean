module

public import Flows.Framework.Criteria.ProjectedMeasures

/-! # The symbolic converse

In the full box we need only the gauge estimate, the two sizes at the
central scale, the endpoint estimates and coherence along their continuations.
The proof retains the original exceptional sets of futures and triples. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Flows.Framework
variable {X Y H ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]
    {B : BranchData X Y ι} {π : H → Y} {νI : Measure X} {νJ : Measure Y} {νH : Measure H}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ M b β lam ζ K η : ℝ}

/-- Gauge sizes for almost every past. Integrate
first over futures, then over the chosen triples, then over the
geometric stable marginal. -/
def GaugeSizeAE (D : X → X → Y → ℝ≥0∞) (νI : Measure X) (νJ : Measure Y) (Z : Set X)
    (C ρ : ℝ) (σ : TripleMeasures X) : Prop :=
  ∀ᵐ z ∂νI.restrict Z, ∀ᵐ p ∂σ z, ∀ᵐ y ∂νJ,
    D z p.1 y ≤ ENNReal.ofReal (C * ρ * (p.2.2 : ℝ)) ∧
    D p.1 p.2.1 y ≤ ENNReal.ofReal (C * ρ)

/-- Central-scale witnesses. These are the clauses
of (F5) and (F6) used at the central scale in the full box, where both
the gauge and the family of measures can vary with the scale. -/
def CentralWitnesses (B : BranchData X Y ι) (νI : Measure X) (νJ : Measure Y)
    (Z : Set X) (W : Set (X → ℝ≥0∞)) (β b C c γ : ℝ) : Prop :=
  SmallDyadic fun r => ∃ (D : X → X → Y → ℝ≥0∞) (σ : TripleMeasures X),
    (∀ x x', ∀ᵐ y ∂νJ, ∀ v, magnitude B.shift x x' y v ≤ ENNReal.ofReal C * D x x' y) ∧
    EndpointBounds B.shift νI νJ Z W C c γ r σ ∧ GaugeSizeAE D νI νJ Z C r σ ∧
    ∀ᵐ z ∂νI.restrict Z, ∀ᵐ p ∂σ z,
      AlongPair B D νJ b (C * r ^ (1 + 2 * β)) z p.1 ∧
      AlongPair B D νJ b (C * r ^ (1 + 2 * β)) p.1 p.2.1

/-- Central member of a band. Both endpoints of the
band are allowed, and the central scale can always be selected. -/
theorem central_mem_band (hβ : 0 ≤ β) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    r ∈ Icc (r ^ (1 + β)) (r ^ (1 - β)) := by
  constructor
  · simpa using Real.rpow_le_rpow_of_exponent_ge hr hr' (le_add_of_nonneg_right hβ :
      (1 : ℝ) ≤ 1 + β)
  · simpa using Real.rpow_le_rpow_of_exponent_ge hr hr' (sub_le_self (1 : ℝ) hβ)

variable [MetricSpace H]

omit [MeasurableSpace H] in
/-- Relative sizes of both pairs. For the pair of
selected futures the endpoint factor is exactly one. -/
theorem PrefixEstimate.sizes (h : PrefixEstimate B π νJ b β C M η)
    {r : ℝ} (hr : 0 < r) {D : X → X → Y → ℝ≥0∞} {σ : TripleMeasures X}
    (hg : ∀ x x', ∀ᵐ y ∂νJ, ∀ v, magnitude B.shift x x' y v ≤ ENNReal.ofReal C * D x x' y)
    (hz : GaugeSizeAE D νI νJ Z C r σ)
    (ha : ∀ᵐ z ∂νI.restrict Z, ∀ᵐ p ∂σ z,
      AlongPair B D νJ b (C * r ^ (1 + 2 * β)) z p.1 ∧
      AlongPair B D νJ b (C * r ^ (1 + 2 * β)) p.1 p.2.1) :
    StarSize (projectedShift B.shift π) νI Z η M r σ := by
  apply (hz.and ha).mono
  intro z hboth
  apply (hboth.1.and hboth.2).mono
  rintro p ⟨hsize,ha₁,ha₂⟩ u v
  refine ⟨h r p.2.2 hr p.2.2.property D hg z p.1 ha₁
    (hsize.mono fun _ hy => hy.1) u v, ?_⟩
  have hd : ∀ᵐ y ∂νJ, D p.1 p.2.1 y ≤ ENNReal.ofReal (C * r * 1) := by
    rw [mul_one]
    exact hsize.mono fun _ hy => hy.2
  simpa only [mul_one] using h r 1 hr le_rfl D hg _ _ ha₂ hd u v

variable [MetricSpace X] [MetricSpace Y]

/-- Proposition 4.2 (Displacement for symbolic pasts). Use the marginal
on the domain of the symbolic coding and its image on the original pasts.
The result holds for any presentation supplying the common-prefix identity. -/
theorem symbolic_of_central [IsFiniteMeasure νH] (hs : StripEstimates B lam ζ K)
    (hK : 0 ≤ K) (hd : ∀ x x' : X, dist x x' ≤ 1)
    (hf : ∀ i x x', dist (B.inverse i x) (B.inverse i x') ≤ lam * dist x x')
    (hm : Measurable (Function.uncurry B.shift))
    (hc : CommonPrefixes B π) (hp : Measurable π) (hj : νH.map π = νJ) (hν : νJ ≠ 0)
    (hb : 0 ≤ b) (hb' : b < 1) (hβ : 0 < β) (hC : 0 < C)
    (h : CentralWitnesses B νI νJ Z W β b C c γ) :
    ∃ M η : ℝ, C ≤ M ∧ 0 < η ∧
      F5Star (projectedShift B.shift π) νI νH Z W η M c γ := by
  obtain ⟨M,η,hM,hη,he⟩ := hs.prefix_estimate hK hd hf hc hν hb hb' hβ hC
  obtain ⟨δ,hδ,hsmall⟩ := h
  refine ⟨M,η,hM,hη,δ,hδ,fun r hr hrδ hdy => ?_⟩
  obtain ⟨D,σ,hg,hend,hsize,ha⟩ := hsmall r hr hrδ hdy
  exact ⟨σ,hend.project hm hp hj hM,he.sizes hr hg hsize ha⟩

end Flows.Framework
