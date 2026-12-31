module

public import ErgodicTheory.NaturalExtension.Branches
public import Flows.Framework.Criteria.DisplacementMeasures

/-! # The single-box criterion

Proposition 4.1 uses only the coordinate identities in (F2), three estimates
in (F3) and the measure data from (F5*). We first isolate these hypotheses
from the construction of a tower. The last deduction of exponential mixing
requires Theorem 3.5. -/

open MeasureTheory Set
open scoped ENNReal

@[expose] public section

namespace Flows.Framework

variable {X Y ι : Type*}

variable [MetricSpace X] [MetricSpace Y]

/-- Geometric hypotheses of the single-box argument.
The full Young structure will give these estimates on each branch. -/
structure StripEstimates (B : BranchData X Y ι) (lam ζ K : ℝ) : Prop where
  positive : 0 < lam
  strict : lam < 1
  exponent : 0 < ζ
  diameter : ∀ y v : Y, dist y v ≤ 1
  time : ∀ i x y, B.timeS (B.inverse i x) =
    B.timeU i y + B.shift x (B.stable i y) - B.shift (B.inverse i x) y
  contract : ∀ i y v, dist (B.stable i y) (B.stable i v) ≤ lam * dist y v
  regular : ∀ x x' y, |B.shift x y - B.shift x' y| ≤ K * dist x x' ^ ζ

variable {B : BranchData X Y ι} {lam ζ K η : ℝ}

/-- Contraction on every strip. Lemma 3.1 transports
the numerator even when two stable images coincide. -/
theorem StripEstimates.contract_gauge (h : StripEstimates B lam ζ K) (hη : 0 < η)
    (i : ι) (x x' : X) :
    singleGauge B.shift η (B.inverse i x) (B.inverse i x') ≤
      ENNReal.ofReal (lam ^ η) * singleGauge B.shift η x x' := by
  apply gauge_contract (magnitude B.shift) (powerDist η) (powerDist_ne η)
    (fun _ _ => ENNReal.ofReal_ne_top) (magnitude_diag B.shift) (B.inverse i)
    (B.stable i) _ _ (powerDist_contract hη h.positive _ (h.contract i))
  intro a b y v
  unfold magnitude
  rw [selfsimilar B.shift _ _ B.timeS (B.timeU i) (h.time i)]

section
variable [MeasurableSpace X] [MeasurableSpace Y]

/-- Full box. Full mass gives positive mass for the
unique box. The omitted set has zero weighted measure for each weight. -/
structure FullBox (νI : Measure X) (νJ : Measure Y) (Z : Set X)
    (W : Set (X → ℝ≥0∞)) : Prop where
  mass : (νI.prod νJ) (univ ×ˢ univ) = 1
  uncovered : ∀ w ∈ W, ((νI.withDensity w).prod νJ)
    ((Z ×ˢ univ) \ (univ ×ˢ univ)) = 0

omit [MetricSpace X] [MetricSpace Y] in
/-- Coverage. This holds independently of the scale. -/
theorem fullBox_coverage {νI : Measure X} {νJ : Measure Y} (hi : νI univ = 1)
    (hj : νJ univ = 1) (Z : Set X) (W : Set (X → ℝ≥0∞)) :
    FullBox νI νJ Z W := by
  let : IsFiniteMeasure νJ := ⟨by rw [hj]; exact ENNReal.one_lt_top⟩
  constructor
  · rw [Measure.prod_prod, hi, hj, one_mul]
  · intro w _
    simp

/-- Exact full-box coherence. At every positive
scale the error in both strip bounds is zero. All relevant pairs lie
in the full box and the exceptional set is empty. -/
structure FullBoxF6 (B : BranchData X Y ι) (D : X → X → Y → ℝ≥0∞)
    (l : ℝ) (νI : Measure X) (νJ : Measure Y) (W : Set (X → ℝ≥0∞)) : Prop where
  factor : 0 < l ∧ l < 1
  strip : ∀ i x x' y, D (B.inverse i x) (B.inverse i x') y ≤
    ENNReal.ofReal l * D x x' (B.stable i y)
  change : ∀ i x x' y v, D (B.inverse i x) (B.inverse i x') y ≤ ENNReal.ofReal l * D x x' v
  exceptional : ∀ w ∈ W, ((νI.withDensity w).prod νJ) ∅ = 0
  together : ∀ x x' : X, ∀ y : Y,
    (x,y) ∈ (univ : Set X) ×ˢ (univ : Set Y) ∧ (x',y) ∈ (univ : Set X) ×ˢ (univ : Set Y)

/-- All clauses of (F6). In particular, changing the past
does not introduce a new exceptional set. -/
theorem StripEstimates.fullBoxF6 (h : StripEstimates B lam ζ K) (hη : 0 < η)
    (νI : Measure X) (νJ : Measure Y) (W : Set (X → ℝ≥0∞)) :
    FullBoxF6 B (fun x x' _ => singleGauge B.shift η x x') (lam ^ η) νI νJ W where
  factor := ⟨Real.rpow_pos_of_pos h.positive _, Real.rpow_lt_one h.positive.le h.strict hη⟩
  strip i x x' _ := h.contract_gauge hη i x x'
  change i x x' _ _ := h.contract_gauge hη i x x'
  exceptional _ _ := measure_empty
  together _ _ _ := by simp

/-- Full-box conclusions. The gauge is constant
in the past. Both scale conditions use this same gauge. -/
structure SingleBoxConclusion (B : BranchData X Y ι) (νI : Measure X) (νJ : Measure Y)
    (Z : Set X) (W : Set (X → ℝ≥0∞)) (β C c γ l : ℝ) (D : X → X → ℝ≥0∞) : Prop where
  box : FullBox νI νJ Z W
  measurable : Measurable fun p : X × X => D p.1 p.2
  bound : ∀ x x' y v, magnitude B.shift x x' y v ≤ D x x'
  size : FullBoxF5 B.shift νI νJ Z W (fun x x' _ => D x x') β C c γ
  coherence : FullBoxF6 B (fun x x' _ => D x x') l νI νJ W

variable [BorelSpace X] [SecondCountableTopology X]

/-- Proposition 4.1 (Single-box implication). We prove the implication from
(F5*) to (F5) and (F6) for every admissible band exponent. The original
endpoint constants, weights and measures are retained. -/
theorem singleBox_of_star (h : StripEstimates B lam ζ K) (hη : 0 < η)
    {νI : Measure X} {νJ : Measure Y} (hi : νI univ = 1) (hj : νJ univ = 1)
    {Z : Set X} {W : Set (X → ℝ≥0∞)} {β C c γ : ℝ} (hβ : β < 1)
    (star : F5Star B.shift νI νJ Z W η C c γ) :
    SingleBoxConclusion B νI νJ Z W β C c γ (lam ^ η) (singleGauge B.shift η) where
  box := fullBox_coverage hi hj Z W
  measurable := singleGauge_measurable B.shift h.exponent h.regular η
  bound := displacement_le_gauge _ (powerDist η) (powerDist_ne η)
    (fun _ _ => ENNReal.ofReal_ne_top) (magnitude_diag B.shift) (powerDist_le hη h.diameter)
  size := star.fullBox hβ
  coherence := h.fullBoxF6 hη νI νJ W

end
end Flows.Framework
