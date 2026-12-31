module

public import Flows.Anosov.Visits.VisitsExpandedSlice

/-! # Normalized comparison at a fixed time -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flow Transverse Visits
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Space M] {A : Flow M} {s : Finset (Passage.Box A)}
    {n : ℕ} {r K L η k : ℝ} {U : Passage.Box A} {S : Passage.Itinerary A n}
    {B : Passage.Slice U n r} {μ : Measure M} {m m' : Measure (ℝ × ℝ)}
    {I J Q R I' J' : Set ℝ} {ν σ ν' σ' : Measure ℝ} {H H' : ℝ × ℝ → ℝ}
    {c C c' C' : ℝ} {γ γ' : ℝ → M}
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ν'] [IsFiniteMeasure σ']

/-- Two-sided comparison.
Keep the same comparison constant for every measurable subset of the box. -/
theorem fixed_passage (hs : B.Tracks s S) (ho : OrdConnected B.I) (ho' : OrdConnected B.J)
    (hu : Passage.Regular S.f B.I n K L η) (hv : Passage.Regular S.g B.J n K L η)
    (hb : InBox μ U.b m) (he : InBox μ (S.W n).b m')
    (ht : MeasurePreserving (A.act n) μ μ)
    (h : Density m ν σ I J H c C) (h' : Density m' ν' σ' I' J' H' c' C')
    (hq₀ : Q ⊆ B.I) (hr₀ : R ⊆ B.J) (hq : Q ⊆ I) (hr : R ⊆ J)
    (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hp : 0 < ν.real Q) (hw : 0 < σ.real R) (hg : ContinuousOn γ Q)
    (hq' : Passage.coord S.f n '' Q ⊆ I') (hr' : Passage.coord S.g n '' R ⊆ J')
    (hg' : ContinuousOn γ' (Passage.coord S.f n '' Q))
    (hf : ∀ x ∈ Q, A.act n (γ x) = γ' (Passage.coord S.f n x))
    (hk : k ≤ (c'/C')*(c/C)) :
    (arcMeasure ν' (Passage.coord S.f n '' Q) γ') univ = 1 ∧
      ∀ E, MeasurableSet E →
        k*(arcMeasure ν' (Passage.coord S.f n '' Q) γ').real E ≤
          (arcMeasure ν Q γ).real (A.act n ⁻¹' E) ∧
        k*(arcMeasure ν Q γ).real (A.act n ⁻¹' E) ≤
          (arcMeasure ν' (Passage.coord S.f n '' Q) γ').real E := by
  obtain ⟨hQ',hR',hm⟩ := passage_transfer hs ho ho' hu hv le_rfl hb he ht hq₀ hr₀ hQ hR
  obtain ⟨hp',hw'⟩ := positive_images h h' hq hr hQ hR hp hw hq' hr' hQ' hR' hm
  have hq'' : ν' (Passage.coord S.f n '' Q) ≠ 0 :=
    fun hz => hp'.ne' (by simp [Measure.real,hz])
  refine ⟨normalized_mass hq'' (hg'.aemeasurable hQ'),?_⟩
  intro E hE
  have hE' := arc_passage hs ho ho' hu hv le_rfl hb he ht h h' hq₀ hr₀ hq hr hQ hR
    hp hw hg hq' hr' hp' hw' hg' hf E hE
  have hk' : k ≤ (c/C)*(c'/C') := by rwa [mul_comm]
  exact ⟨(mul_le_mul_of_nonneg_right hk' measureReal_nonneg).trans hE'.1,
    (mul_le_mul_of_nonneg_right hk measureReal_nonneg).trans hE'.2⟩

end Flows.Anosov.Records
