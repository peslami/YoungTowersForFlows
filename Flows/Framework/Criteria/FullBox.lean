module

public import Flows.Framework.Criteria.Converse

/-! # Selection of the central scale

At each outer scale fix the gauge before choosing the measures at the
inner scales. The family of measures can vary across the band.
Only clause (b) of coherence is needed for the converse. -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal

namespace Flows.Framework
variable {X Y H ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace H]
    {B : BranchData X Y ι} {π : H → Y} {νI : Measure X} {νJ : Measure Y} {νH : Measure H}
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {C c γ b β lam ζ K : ℝ}

/-- Full-box band witnesses. Coherence is required
along the two pairs in the selected triples and after each finite sequence
of inverse branches. The size threshold uses the inner scale and the
coherence error uses the outer scale. -/
def FullBoxBands (B : BranchData X Y ι) (νI : Measure X) (νJ : Measure Y)
    (Z : Set X) (W : Set (X → ℝ≥0∞)) (β b C c γ : ℝ) : Prop :=
  SmallDyadic fun r => ∃ D : X → X → Y → ℝ≥0∞,
    (∀ x x', ∀ᵐ y ∂νJ, ∀ v, magnitude B.shift x x' y v ≤ ENNReal.ofReal C * D x x' y) ∧
    ∀ ρ : ℝ, (∃ n : ℕ, ρ = (1 / 2 : ℝ)^n) →
      ρ ∈ Icc (r ^ (1 + β)) (r ^ (1 - β)) → ∃ σ : TripleMeasures X,
      EndpointBounds B.shift νI νJ Z W C c γ ρ σ ∧ GaugeSizeAE D νI νJ Z C ρ σ ∧
      ∀ᵐ z ∂νI.restrict Z, ∀ᵐ p ∂σ z,
        AlongPair B D νJ b (C * r ^ (1 + 2 * β)) z p.1 ∧
        AlongPair B D νJ b (C * r ^ (1 + 2 * β)) p.1 p.2.1

/-- Selection. The central scale gives the same error term
as the gauge iteration. We can take a nonnegative contraction factor. -/
theorem FullBoxBands.central (h : FullBoxBands B νI νJ Z W β b C c γ) (hβ : 0 ≤ β) :
    CentralWitnesses B νI νJ Z W β (max b 0) C c γ := by
  obtain ⟨δ,hδ,hr⟩ := h
  refine ⟨min δ 1,lt_min hδ zero_lt_one,fun r h₀ h₁ hd => ?_⟩
  obtain ⟨D,hg,hband⟩ := hr r h₀ (lt_min_iff.mp h₁).1 hd
  obtain ⟨σ,he,hz,ha⟩ := hband r hd (central_mem_band hβ h₀ (lt_min_iff.mp h₁).2.le)
  refine ⟨D,σ,hg,he,hz,?_⟩
  simpa only [AlongPair, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal b from bot_le)] using ha

/-- Exact coherence suffices. In particular, the full-box
conclusions of Proposition 4.1 supply the band witnesses. -/
theorem SingleBoxConclusion.bands {D : X → X → ℝ≥0∞}
    (h : SingleBoxConclusion B νI νJ Z W β C c γ b D) (hC : 1 ≤ C) :
    FullBoxBands B νI νJ Z W β b C c γ := by
  obtain ⟨δ,hδ,hband⟩ := h.size
  refine ⟨δ,hδ,fun r hr hrδ hdr => ⟨fun x x' _ => D x x',?_,?_⟩⟩
  · intro x x'
    apply Eventually.of_forall
    intro y v
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C := by
      simpa using ENNReal.ofReal_le_ofReal hC
    exact (h.bound x x' y v).trans (le_mul_of_one_le_left' h1)
  · intro ρ hd hρ
    obtain ⟨σ,he,hz⟩ := hband r hr hrδ hdr ρ hd hρ
    have hu (x x' : X) : AlongPair B (fun a a' _ => D a a') νJ b
        (C * r ^ (1 + 2 * β)) x x' := by
      intro w i
      exact Eventually.of_forall fun y => Eventually.of_forall fun v =>
        (h.coherence.change i _ _ y v).trans le_self_add
    exact ⟨σ,he,hz.mono (fun _ hz' => hz'.mono fun _ h => Eventually.of_forall h),
      Eventually.of_forall fun z => Eventually.of_forall fun p =>
      ⟨hu z p.1,hu p.1 p.2.1⟩⟩

variable [MetricSpace X] [MetricSpace Y] [MetricSpace H]

/-- Proposition 4.2 (Full-box converse). The stable marginal is the
image under the projection from the symbolic domain. All scales use one
positive exponent and one upper constant. -/
theorem symbolic_of_fullBox [IsFiniteMeasure νH] (hs : StripEstimates B lam ζ K)
    (hK : 0 ≤ K) (hd : ∀ x x' : X, dist x x' ≤ 1)
    (hf : ∀ i x x', dist (B.inverse i x) (B.inverse i x') ≤ lam * dist x x')
    (hm : Measurable (Function.uncurry B.shift))
    (hc : CommonPrefixes B π) (hp : Measurable π) (hj : νH.map π = νJ) (hν : νJ ≠ 0)
    (hb : b < 1) (hβ : 0 < β) (hC : 0 < C)
    (h : FullBoxBands B νI νJ Z W β b C c γ) :
    ∃ M η : ℝ, C ≤ M ∧ 0 < η ∧
      F5Star (projectedShift B.shift π) νI νH Z W η M c γ :=
  symbolic_of_central hs hK hd hf hm hc hp hj hν (le_max_right _ _)
    (max_lt hb zero_lt_one) hβ hC (h.central hβ.le)

end Flows.Framework
