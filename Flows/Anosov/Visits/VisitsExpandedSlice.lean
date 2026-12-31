module

public import Flows.Anosov.Visits.VisitsTerminalHeight
public import Flows.Anosov.Visits.VisitsLabelSquare
public import Flows.Anosov.Passages.TransverseArcPassage

/-! # Transport of normalized arc measures -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Space M] {A : Flow M} {s : Finset (Passage.Box A)}
    {n : ℕ} {r K L η k : ℝ} {U : Passage.Box A} {S : Passage.Itinerary A n}
    {B : Passage.Slice U n r} {μ : Measure M} {m m' : Measure (ℝ × ℝ)}
    {I J Q R I' J' : Set ℝ} {ν σ ν' σ' : Measure ℝ} {H H' : ℝ × ℝ → ℝ}
    {c C c' C' : ℝ} {γ γ' : ℝ → M} {P : Measure M → Prop}
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ν'] [IsFiniteMeasure σ']

/-- Positive terminal masses.
Compare the two transverse measures by product densities. -/
theorem positive_images {Q' R' : Set ℝ}
    (h : Density m ν σ I J H c C) (h' : Density m' ν' σ' I' J' H' c' C')
    (hq : Q ⊆ I) (hr : R ⊆ J) (hQ : MeasurableSet Q) (hR : MeasurableSet R)
    (hp : 0 < ν.real Q) (hw : 0 < σ.real R)
    (hq' : Q' ⊆ I') (hr' : R' ⊆ J') (hQ' : MeasurableSet Q') (hR' : MeasurableSet R')
    (he : m (Q ×ˢ R) = m' (Q' ×ˢ R')) :
    0 < ν'.real Q' ∧ 0 < σ'.real R' := by
  have hb := (mul_pos h.lower (mul_pos hp hw)).trans_le (h.rectangle hq hr hQ hR).1
  rw [show m.real (Q ×ˢ R) = m'.real (Q' ×ˢ R') from congrArg ENNReal.toReal he] at hb
  have hu := hb.trans_le (h'.rectangle hq' hr' hQ' hR').2
  constructor
  · by_contra! hz
    rw [le_antisymm hz measureReal_nonneg,zero_mul,mul_zero] at hu
    exact lt_irrefl _ hu
  by_contra! hz
  rw [le_antisymm hz measureReal_nonneg,mul_zero,mul_zero] at hu
  exact lt_irrefl _ hu

/-- Expansion of a tracked slice.
Read the unstable length and terminal comparison in the initial labels. -/
theorem expands_of_slice (hs : B.Tracks s S) (ho : OrdConnected B.I) (ho' : OrdConnected B.J)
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
    (ha : ∀ x ∈ Q, γ x = B.point x B.y₀) (hk : k ≤ (c'/C')*(c/C))
    (hP : P (arcMeasure ν' (Passage.coord S.f n '' Q) γ')) :
    Expands A P k r ν γ Q := by
  obtain ⟨hQ',hR',hm⟩ := passage_transfer hs ho ho' hu hv le_rfl hb he ht hq₀ hr₀ hQ hR
  obtain ⟨hp',hw'⟩ := positive_images h h' hq hr hQ hR hp hw hq' hr' hQ' hR' hm
  have hq'' : ν' (Passage.coord S.f n '' Q) ≠ 0 :=
    fun hz => hp'.ne' (by simp [Measure.real,hz])
  refine ⟨n,_,Nat.cast_nonneg _,hP,normalized_mass hq'' (hg'.aemeasurable hQ'),?_,?_⟩
  · intro x hx y hy
    rw [ha x hx,ha y hy]
    exact B.unstable x (hq₀ hx) y (hq₀ hy)
  intro E hE
  have hE' := arc_passage hs ho ho' hu hv le_rfl hb he ht h h' hq₀ hr₀ hq hr hQ hR
    hp hw hg hq' hr' hp' hw' hg' hf E hE
  exact (mul_le_mul_of_nonneg_right hk measureReal_nonneg).trans hE'.2

end Flows.Anosov.Visits
