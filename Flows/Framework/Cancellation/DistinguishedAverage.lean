module

public import Flows.Framework.Cancellation.CoveredEnergy
public import Flows.Framework.Cancellation.UncoveredEnergy

/-! # The averaging bound on the distinguished set -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory
variable {B : Boxes.Data X (ℕ → ι)} {μ : Measure (ℕ → ι)} {ν : Measure X}
    {Z : Set X} {weights : Set (X → ℝ≥0∞)} {α r : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω} [IsFiniteMeasure π₀]
    {p : Ω → (X × X) × (ℕ → ι)} {Λ : Ω → ℝ}
    {η β t γ₁ : ℝ}

open Boxes
open EndpointBounds
variable {G : Boxes.Data X Y} {b ρ : ℝ} {w : X → ℝ≥0∞}
    {σ : G.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z weights C α r G) (hZ : MeasurableSet Z)
    (h : ∀ P : G.boxes, Witness T.B T.ν V.stableMeasure Z weights G P.val C c γ b β r ρ (σ P))

/-- Averaging on the distinguished set.
The full average uses the entry width at the longer increment.
The gap uses the restricted translation estimate inside the boxes
and the uniform height bound outside. -/
theorem distinguished_average [IsFiniteMeasure (T.ν.withDensity w)]
    [IsFiniteMeasure (V.weightedBase w)] (hw : Measurable w)
    (hv : EntryEstimates T v γ₁ D r) (hd : 0 ≤ D) (hr : 0 < r)
    (n : ℕ) {i : ℕ} (hi : 0 < i) (he : 0 < η) (he' : η ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hC : 0 ≤ C) (hc : 0 < c)
    (ha : 0 < a) (hs : ρ ∈ Icc (a*t/2) (a*t)) (hL : 0 ≤ L)
    (hn : (V.witnessSquare hg hZ h w).map
      (pairEndpoint false ∘ initialPair true ∘ witnessSide false) ≤
        ENNReal.ofReal L • V.weightedBase w)
    (hw' : w ∈ weights) (hK : 0 ≤ K) (hQ : 0 < Q)
    (hm : V.weightedBase w ≤ ENNReal.ofReal K • (T.ν.withDensity w).prod V.E.m.snd)
    (hp : ∀ S : Set (X × Y), V.weightedBase w (Prod.map id V.π ⁻¹' S) ≤
      ENNReal.ofReal Q * ((T.ν.withDensity w).prod V.stableMeasure) S)
    {N : ℕ} (hN : 0 < N) (hu : N*t ≤ 1) :
    let B := V.symbolicBoxes G
    let W := V.entryDifference B v n i η t
    let π₀ := V.witnessMeasure hg hZ h w
    let A := V.entryWidth (V.weightedBase w) B v n i η
    productHeight ((V.weightedBase w).restrict (Z ×ˢ univ)) W ≤
      (N : ℝ)^(η-1) * A + N * (Real.sqrt (K/c) *
        (2*(2*productHeight π₀ (pairGap W ∘ initialPair false) +
          2*(2/(c*a)*(2*productHeight π₀ (pairGap W ∘ initialPair true)) +
          5*Real.sqrt L * min 1 ((C*(C*a))^η) * A))) +
        Real.sqrt (Q * (C * r^α)) * (2 * (r^(-η)*(2*D)))) := by
  intro B W π₀ A
  have hB := V.symbolic_geometry hg
  have hcov : MeasurableSet B.covered := MeasurableSet.biUnion hB.countable fun P hP =>
    (hB.measurable P hP).1.prod (hB.measurable P hP).2
  obtain ⟨hf,hb⟩ := V.entryDifference_bounds hB hv n i η ht
  have hscale := translate_scale hd hr ht he.le he'
  rw [mul_comm (2*D)] at hscale
  have hbad := V.uncovered_energy hg hw' hC hr hQ hp hf
    (fun p => (hb p).mono hscale) (by positivity) t
  obtain ⟨hj,hk⟩ := V.original_translation hg hZ h hw hv hd hr n hi he he' ht ht' hC hc
    ha hs hL hn
  have hgood := V.covered_energy hg hZ h hv n hi η ht hc hK hm hj
  have hspl := split_energy (shiftEnergy_product (m := V.weightedBase w) hf hb t).1
    (fun _ => shiftEnergy_nonneg _ _) (Z ×ˢ univ) hcov
  have hav := (V.entryDifference_average_bound (m := V.weightedBase w) hB hv hd hr
    he.le he' n i ht hN hu).2
  exact (heightStepAverage_bound hf hb hN (Z ×ˢ univ) t).2.2.trans
    (add_le_add hav (mul_le_mul_of_nonneg_left
      (hspl.trans (add_le_add (hgood.trans (mul_le_mul_of_nonneg_left hk (by positivity))) hbad))
      (by positivity)))

/-- Four contributions relative to the envelope.
The average, the two pair gaps together, the residual shift
and the uncovered part each use one quarter of the tolerance. -/
theorem average_quarters {N : ℕ} {A M₀ E F U ξ ξ₀ : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (ha : 0 < a) (hM : 0 ≤ M₀)
    (hA : A ≤ 2*M₀) (hE : E ≤ ξ₀*M₀) (hF : F ≤ ξ₀*M₀)
    (h₁ : 2*(N:ℝ)^(η-1) ≤ ξ/4)
    (h₂ : N*Real.sqrt (K/c)*(4 + 8*(2/(c*a)))*ξ₀ ≤ ξ/4)
    (h₃ : N*Real.sqrt (K/c)*40*Real.sqrt L * min 1 ((C*(C*a))^η) ≤ ξ/4)
    (h₄ : N*U ≤ ξ/4*M₀) :
    (N:ℝ)^(η-1)*A + N*(Real.sqrt (K/c) *
      (2*(2*E + 2*(2/(c*a)*(2*F) + 5*Real.sqrt L * min 1 ((C*(C*a))^η) * A))) + U)
      ≤ ξ*M₀ := by
  calc
    _ ≤ (N:ℝ)^(η-1)*(2*M₀) + N*(Real.sqrt (K/c) *
      (2*(2*(ξ₀*M₀) + 2*(2/(c*a)*(2*(ξ₀*M₀)) +
        5*Real.sqrt L * min 1 ((C*(C*a))^η) * (2*M₀)))) + U) := by gcongr
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right h₁ hM,mul_le_mul_of_nonneg_right h₂ hM,
        mul_le_mul_of_nonneg_right h₃ hM,h₄]

end
end Flows.Framework.YoungStructure.Realization
