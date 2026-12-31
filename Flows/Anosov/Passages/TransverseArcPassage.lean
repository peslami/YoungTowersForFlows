module

public import Flows.Anosov.Passages.TransversePassageTransfer

/-! # Normalized arc measures on a tracked passage -/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Space M] {A : Flow M} {s : Finset (Passage.Box A)}
    {n i : ℕ} {r K L η : ℝ} {U : Passage.Box A} {S : Passage.Itinerary A n}
    {B : Passage.Slice U n r} {μ : Measure M} {m m' : Measure (ℝ × ℝ)}
    {I J Q R I' J' : Set ℝ} {ν σ ν' σ' : Measure ℝ} {H H' : ℝ × ℝ → ℝ}
    {c C c' C' : ℝ} {γ γ' : ℝ → M}

/-- Comparison of corresponding arc measures.
Use transport of the full and restricted rectangles with the two transverse densities. -/
theorem arc_passage [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ν']
    [IsFiniteMeasure σ'] (hs : B.Tracks s S) (ho : OrdConnected B.I) (ho' : OrdConnected B.J)
    (hu : Passage.Regular S.f B.I n K L η) (hv : Passage.Regular S.g B.J n K L η)
    (hi : i ≤ n) (hb : InBox μ U.b m) (he : InBox μ (S.W i).b m')
    (ht : MeasurePreserving (A.act i) μ μ)
    (h : Density m ν σ I J H c C) (h' : Density m' ν' σ' I' J' H' c' C')
    (hq₀ : Q ⊆ B.I) (hr₀ : R ⊆ B.J) (hq : Q ⊆ I) (hr : R ⊆ J)
    (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hp : 0 < ν.real Q) (hw : 0 < σ.real R) (hg : ContinuousOn γ Q)
    (hq' : Passage.coord S.f i '' Q ⊆ I') (hr' : Passage.coord S.g i '' R ⊆ J')
    (hp' : 0 < ν'.real (Passage.coord S.f i '' Q))
    (hw' : 0 < σ'.real (Passage.coord S.g i '' R))
    (hg' : ContinuousOn γ' (Passage.coord S.f i '' Q))
    (hf : ∀ x ∈ Q, A.act i (γ x) = γ' (Passage.coord S.f i x)) :
    ∀ E : Set M, MeasurableSet E →
      (c/C)*(c'/C')*(arcMeasure ν' (Passage.coord S.f i '' Q) γ').real E ≤
        (arcMeasure ν Q γ).real (A.act i ⁻¹' E) ∧
      (c'/C')*(c/C)*(arcMeasure ν Q γ).real (A.act i ⁻¹' E) ≤
        (arcMeasure ν' (Passage.coord S.f i '' Q) γ').real E := by
  obtain ⟨ha,ha',_⟩ := passage_transfer hs ho ho' hu hv hi hb he ht hq₀ hr₀ hQ hR
  intro E hE
  refine arc_comparison h h' hq hr hQ hR hp hw hg hq' hr' ha ha' hp' hw' hg'
    ht.measurable rfl hf ?_ hE
  intro D hd hD
  exact congrArg ENNReal.toReal (passage_transfer hs ho ho' hu hv hi hb he ht
    (hd.trans hq₀) hr₀ hD hR).2.2

end Flows.Anosov.Transverse
