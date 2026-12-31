module

public import Flows.Framework.Cancellation.SquareShifts
public import Flows.Framework.Cancellation.ShiftTelescope

/-! # Translation on the set of large rectangle displacements -/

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

/-- Large displacements.
Retain the rectangles on which the full step count is bounded. -/
def largeOffsets (c ρ : ℝ) := {z | c*ρ ≤ |V.witnessOffset z|}

/-- Translation at the first future of the triple.
The complete steps use the rectangle estimate. For the remaining
increment use the endpoint bound on the restricted measure. -/
theorem square_translation [IsFiniteMeasure (T.ν.withDensity w)]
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
    Integrable (fun z => shiftEnergy (W (z.1.2.1,z.2.1)) t) m ∧
      Real.sqrt (∫ z, shiftEnergy (W (z.1.2.1,z.2.1)) t ∂m) ≤
        2*(2/(c*a)*(2*productHeight π₀ (pairGap W ∘ initialPair true)) +
          5*Real.sqrt L * min 1 ((C*(C*a))^η) * V.entryWidth (V.weightedBase w) B v n i η) := by
  intro B W m π₀
  let μ := V.witnessSquare hg hZ h w
  let _ : IsFiniteMeasure μ := V.witnessSquare_finite hg hZ h hw
  let p := pairEndpoint (X := X) (ι := ι) false ∘ initialPair true ∘ witnessSide false
  have hp : Measurable p := (measurable_pairEndpoint false).comp
    ((measurable_initial true).1.comp (measurable_witnessSide false))
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity) hs.1
  have hS : MeasurableSet (V.largeOffsets c ρ) :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp V.measurable_witnessOffset)
  have hl : ∀ᵐ z ∂m, c*ρ ≤ |V.witnessOffset z| := ae_restrict_mem hS
  have hu := ae_restrict_of_ae (s := V.largeOffsets c ρ)
    (V.witnessOffset_le (w := w) hg hZ h hC hρ.le)
  let R := fun z => t - (⌊t / |V.witnessOffset z|⌋₊ : ℝ) * |V.witnessOffset z|
  have hR : ∀ᵐ z ∂m, |R z| ≤ C*(C*a)*t := by
    filter_upwards [hl,hu] with z hz hz'
    refine (shift_remainder_le ht.le ((mul_pos hc hρ).trans_le hz)).trans (hz'.trans ?_)
    rw [mul_assoc C, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2 hC) hC
  have hm : m.map p ≤ ENNReal.ofReal L • V.weightedBase w :=
    (Measure.map_mono Measure.restrict_le_self hp).trans hn
  have hB := V.symbolic_geometry hg
  obtain ⟨hj,hk⟩ := V.ae_entry_shift hB hv hd hr he he' n i ht ht' hp hL hm
    (measurable_residual V.measurable_witnessOffset t) (by positivity) hR
  rw [mul_div_cancel_right₀ _ ht.ne'] at hk
  obtain ⟨hf,hb⟩ := V.entryDifference_bounds hB hv n i η ht
  obtain ⟨hi₀,hi₁⟩ := V.rectangle_cost hg hZ h hw hv hd hr n hi η ht
  unfold productHeight at hi₁
  rw [integral_prod _ hi₀] at hi₁
  have hcost : Integrable (fun z => shiftEnergy (W (p z)) (V.witnessOffset z)) μ :=
    hi₀.integral_prod_left
  have hf' : Measurable (uncurry (W ∘ p)) := hf.comp ((hp.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨hi₂,hi₃⟩ := restricted_cost (S := V.largeOffsets c ρ)
    (measurable_shiftEnergy hf' (measurable_const (a := t))) (fun _ => shiftEnergy_nonneg _ _)
    hcost (fun _ => shiftEnergy_nonneg _ _) hj (fun _ => shiftEnergy_nonneg _ _)
    (show 0 ≤ 2/(c*a) by positivity) (by
      filter_upwards [hl] with z hz
      exact shiftEnergy_telescope (hb (p z)) (hf.comp (measurable_const.prodMk measurable_id))
        ht.le hc ha hs.1 hρ hz)
  exact ⟨hi₂,hi₃.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hi₁ (by positivity)) hk) (by norm_num))⟩

end
end Flows.Framework.YoungStructure.Realization
