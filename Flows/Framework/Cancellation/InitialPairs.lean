module

public import Flows.Framework.Cancellation.WitnessMeasure

/-! # Ordered pairs and their endpoint inequalities -/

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
open Boxes
variable {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
    {C α β b r : ℝ} {x z : X} {y v : ℕ → ι}
open EndpointBounds
variable {c γ ρ : ℝ} {w : X → ℝ≥0∞}
    {σ : D.boxes → TripleMeasures X}
    (hg : Geometry T.ν V.stableMeasure Z W C α r D) (hZ : MeasurableSet Z)
    (h : ∀ P : D.boxes, Witness T.B T.ν V.stableMeasure Z W D P.val C c γ b β r ρ (σ P))

/-- Two ordered pairs.
The first comparison uses the original future and the first
future of the triple. The second uses both futures of the triple. -/
def initialPair (j : Bool) (q : (X × Triple X) × (ℕ → ι)) :=
  if j then ((q.1.2.1,q.1.2.2.1),q.2) else ((q.1.1,q.1.2.1),q.2)

/-- Initial factor.
Only the first comparison uses the unbounded factor. -/
def initialFactor (j : Bool) (q : (X × Triple X) × (ℕ → ι)) : ℝ :=
  if j then 1 else q.1.2.2.2

omit [MetricSpace X] in
/-- Measurability of the initial data.
All coordinates are projections or constants. -/
theorem measurable_initial (j : Bool) :
    Measurable (initialPair (X := X) (ι := ι) j) ∧
    Measurable (initialFactor (X := X) (ι := ι) j) := by
  cases j <;> unfold initialPair initialFactor <;> constructor <;> simp <;> fun_prop

/-- Unrestricted middle endpoint.
At threshold one every triple belongs to the factor tail. -/
theorem witness_middle (hw : Measurable w) (hw' : w ∈ W)
    [IsFiniteMeasure (T.ν.withDensity w)] :
    (V.witnessMeasure hg hZ h w).map (Prod.map (fun p => p.2.1) id) ≤
      ENNReal.ofReal C • (T.ν.withDensity w).prod V.E.m.snd := by
  have he : factorTail X 1 = univ := eq_univ_of_forall fun p => p.2.2.2.property
  simpa only [he,preimage_univ,Measure.restrict_univ,Real.one_rpow,mul_one] using
    V.witness_first hg hZ h hw hw' (t := 1) le_rfl

/-- Ordered endpoint bounds for the weighted product.
Use the larger of one and the witness constant for both pairs.
For the second comparison every tail above one is empty. -/
theorem initial_product (hw : Measurable w) (hw' : w ∈ W)
    [IsFiniteMeasure (T.ν.withDensity w)] (j : Bool) :
    let n := V.witnessMeasure hg hZ h w
    let m := (T.ν.withDensity w).prod V.E.m.snd
    n.map (pairEndpoint false ∘ initialPair j) ≤ ENNReal.ofReal (max 1 C) • m ∧
    ∀ t : ℝ, 1 ≤ t → (n.restrict {q | t ≤ initialFactor j q}).map
      (pairEndpoint true ∘ initialPair j) ≤ ENNReal.ofReal (max 1 C * t^(-2*γ)) • m := by
  intro n m
  have hle : ENNReal.ofReal C • m ≤ ENNReal.ofReal (max 1 C) • m :=
    fun S => mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right _ _)) (m S)
  cases j
  · constructor
    · apply (V.witness_original hg hZ h hw).trans
      exact fun S => le_mul_of_one_le_left (by positivity)
        (ENNReal.one_le_ofReal.mpr (le_max_left _ _))
    intro t ht
    apply (V.witness_first hg hZ h hw hw' ht).trans
    exact fun S => mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (zero_le_one.trans ht) _)))
      (m S)
  refine ⟨(V.witness_middle hg hZ h hw hw').trans hle,?_⟩
  intro t ht
  rcases ht.eq_or_lt with he|he
  · subst t
    simp only [initialFactor,ite_true,le_refl,ofPred_true,Measure.restrict_univ,Real.one_rpow,mul_one]
    exact (V.witness_second hg hZ h hw hw').trans hle
  simp [initialFactor,he.not_ge]
  exact bot_le

/-- Initial endpoint estimates on the extension.
The comparison constant for the weighted joint measure is
uniform over all box families, witnesses, factors and weights. -/
theorem initial_endpoints :
    ∃ K : ℝ, 0 < K ∧ ∀ {D : Boxes.Data X Y} {Z : Set X} {W : Set (X → ℝ≥0∞)}
      {C α β b r c γ ρ : ℝ} {σ : D.boxes → TripleMeasures X}
      (hg : Geometry T.ν V.stableMeasure Z W C α r D) (hZ : MeasurableSet Z)
      (h : ∀ P : D.boxes, Witness T.B T.ν V.stableMeasure Z W D P.val C c γ b β r ρ (σ P))
      {w : X → ℝ≥0∞} [IsFiniteMeasure (T.ν.withDensity w)], Measurable w → w ∈ W →
      ∀ j : Bool, let n := V.witnessMeasure hg hZ h w
      let L := max 1 C * K
      n.map (pairEndpoint false ∘ initialPair j) ≤ ENNReal.ofReal L • V.weightedBase w ∧
      ∀ t : ℝ, 1 ≤ t → (n.restrict {q | t ≤ initialFactor j q}).map
        (pairEndpoint true ∘ initialPair j) ≤
          ENNReal.ofReal (L * t^(-2*γ)) • V.weightedBase w := by
  obtain ⟨K,hK,hm⟩ := V.product_le_weightedBase
  refine ⟨K,hK,?_⟩
  intro D Z W C α β b r c γ ρ σ hg hZ h w _ hw hw' j n L
  have ht (a : ℝ) : ENNReal.ofReal a • (T.ν.withDensity w).prod V.E.m.snd ≤
      ENNReal.ofReal (a*K) • V.weightedBase w := by
    rw [ENNReal.ofReal_mul' hK.le,mul_smul]
    exact fun S => mul_le_mul_right (hm w hw S) _
  obtain ⟨hf,hs⟩ := V.initial_product hg hZ h hw hw' j
  refine ⟨hf.trans (ht _),fun t he => ?_⟩
  unfold L
  rw [mul_right_comm (max 1 C) K]
  exact (hs t he).trans (ht _)

end
end Flows.Framework.YoungStructure.Realization
