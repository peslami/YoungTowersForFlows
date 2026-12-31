module

public import Flows.Anosov.Scales.VisitsShift

/-! # Two images of translated intervals -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits.Shift
open Records
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {I Z E : Set ℝ}
    {d m : ℝ} {w : ℝ → ℝ}

/-- Evaluating a projection.
Integrate a preimage over the normalized slices. -/
theorem read_pair {f : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hf : Measurable f)
    {W : Set (ℝ × ℝ × ℝ)} (hW : MeasurableSet W) :
    (displacementJoint ν Z w (triples ν d)).map f W =
    ∫⁻ x, slice ν d x {v | f (x,x,v,1) ∈ W} ∂initialWeight ν w Z := by
  have ht (u : ℝ) : IsFiniteMeasure (triples ν d u) := by unfold triples; infer_instance
  rw [Measure.map_apply hf hW,displacementJoint,
    Measure.bind_apply (hf hW) (measurable_attach triples_measurable).aemeasurable]
  apply lintegral_congr
  intro x
  rw [Measure.map_apply measurable_prodMk_left (hf hW),triples,
    Measure.map_apply (by fun_prop) (measurable_prodMk_left (hf hW))]
  rfl

/-- Mass at the starting point.
Use the bound one for every slice. -/
theorem start_mass (hE : MeasurableSet E) :
    (∫⁻ x, slice ν d x {_v : ℝ | x ∈ E} ∂initialWeight ν w Z) ≤ initialWeight ν w Z E := by
  rw [← setLIntegral_one,← lintegral_indicator hE]
  apply lintegral_mono
  intro x
  by_cases he : x ∈ E
  · by_cases h : ν (interval d x) = 0
    · simp [he,slice,Measure.restrict_apply,h]
    simp [he,slice_mass h]
  simp [he]

/-- All four masses.
Read the two origins and two destinations with unit multiplier. -/
theorem four_masses (hE : MeasurableSet E) (m : ℝ) :
    let μ := displacementJoint ν Z w (triples ν d)
    let α := initialWeight ν w Z
    firstImage μ (E ×ˢ univ ×ˢ univ) ≤ α E ∧
    secondImage μ (E ×ˢ univ ×ˢ univ) ≤ α E ∧
    firstImage μ (univ ×ˢ E ×ˢ Ici m) ≤ (if m ≤ 1 then α E else 0) ∧
    secondImage μ (univ ×ˢ E ×ˢ Ici m) = (if m ≤ 1 then ∫⁻ x, slice ν d x E ∂α else 0) := by
  intro μ α
  have hu : MeasurableSet (E ×ˢ (univ : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    hE.prod (MeasurableSet.univ.prod MeasurableSet.univ)
  have hv : MeasurableSet ((univ : Set ℝ) ×ˢ E ×ˢ Ici m) :=
    MeasurableSet.univ.prod (hE.prod measurableSet_Ici)
  unfold μ firstImage secondImage
  rw [read_pair (by fun_prop) hu,read_pair (by fun_prop) hu,
    read_pair (by fun_prop) hv,read_pair (by fun_prop) hv]
  have h := start_mass (ν := ν) (d := d) (Z := Z) (w := w) hE
  by_cases hm : m ≤ 1 <;> simp [hm,α,h]

end Flows.Anosov.Visits.Shift
