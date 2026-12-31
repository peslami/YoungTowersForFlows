module

public import Flows.Framework.Cancellation.SquareTranslation
public import Flows.Framework.Cancellation.ShiftTransfer

/-! # Translation at the original future -/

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

/-- Return to the original future.
Use the gap for the original future and the first future of
the triple to transfer the estimate on the same set. -/
theorem original_translation [IsFiniteMeasure (T.ν.withDensity w)]
    [IsFiniteMeasure (V.weightedBase w)] (hw : Measurable w)
    (hv : EntryEstimates T v γ₁ D r) (hd : 0 ≤ D) (hr : 0 < r)
    (n : ℕ) {i : ℕ} (hi : 0 < i) (he : 0 < η) (he' : η ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hC : 0 ≤ C) (hc : 0 < c)
    (ha : 0 < a) (hs : ρ ∈ Icc (a*t/2) (a*t)) (hL : 0 ≤ L)
    (hn : (V.witnessSquare hg hZ h w).map
      (pairEndpoint false ∘ initialPair true ∘ witnessSide false) ≤
        ENNReal.ofReal L • V.weightedBase w) :
    let B := V.symbolicBoxes G
    let W := V.entryDifference B v n i η t
    let m := (V.witnessSquare hg hZ h w).restrict (V.largeOffsets c ρ)
    let π₀ := V.witnessMeasure hg hZ h w
    Integrable (fun z => shiftEnergy (W (z.1.1,z.2.1)) t) m ∧
      Real.sqrt (∫ z, shiftEnergy (W (z.1.1,z.2.1)) t ∂m) ≤
        2*(2*productHeight π₀ (pairGap W ∘ initialPair false) +
          2*(2/(c*a)*(2*productHeight π₀ (pairGap W ∘ initialPair true)) +
          5*Real.sqrt L * min 1 ((C*(C*a))^η) * V.entryWidth (V.weightedBase w) B v n i η)) := by
  intro B W m π₀
  let μ := V.witnessSquare hg hZ h w
  let _ : IsFiniteMeasure π₀ := V.witness_finite hg hZ h hw
  let _ : IsFiniteMeasure μ := V.witnessSquare_finite hg hZ h hw
  obtain ⟨hj,hk⟩ := V.square_translation hg hZ h hw hv hd hr n hi he he' ht ht'
    hC hc ha hs hL hn
  let F := pairGap W ∘ initialPair false
  obtain ⟨hu,hb⟩ := V.entryDifference_bounds (V.symbolic_geometry hg) hv n i η ht
  have hf : Measurable (uncurry F) := measurable_pairGap hu (measurable_initial false).1
  have hm (z) : Measurable (W z) := hu.comp (measurable_const.prodMk measurable_id)
  have hi₀ := (HeightBound.product (m := π₀) hf (fun z =>
    (hb (pairEndpoint false (initialPair false z))).difference
      (hb (pairEndpoint true (initialPair false z))) (hm _) (hm _)) (by positivity)).1
  obtain ⟨_,hi₁,hi₂⟩ := V.witnessSide_bound hg hZ h hf hi₀ false
    (measurable_const (a := (0:ℝ)))
  simp only [add_zero] at hi₁ hi₂
  let p := pairEndpoint (X := X) (ι := ι) false ∘ initialPair false ∘ witnessSide false
  let q := pairEndpoint (X := X) (ι := ι) false ∘ initialPair true ∘ witnessSide false
  have hp : Measurable p := (measurable_pairEndpoint false).comp
    ((measurable_initial false).1.comp (measurable_witnessSide false))
  have hq : Measurable q := (measurable_pairEndpoint false).comp
    ((measurable_initial true).1.comp (measurable_witnessSide false))
  have hf' : Measurable (uncurry (W ∘ p)) := hu.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  have hg' : Measurable (uncurry (W ∘ q)) := hu.comp ((hq.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hx,hy⟩ := product_shift_transfer hf' hg' (fun z => hb (p z)) (fun z => hb (q z))
    hi₁ hj
  exact ⟨hx,hy.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hi₂ (by norm_num)) hk) (by norm_num))⟩

end
end Flows.Framework.YoungStructure.Realization
