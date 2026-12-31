module

public import Flows.Anosov.Scales.VisitsAttach

/-! # Moving one label over a translated interval -/

@[expose] public section
open Set MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits.Shift
variable {ν : Measure ℝ} [IsFiniteMeasure ν] {I Z : Set ℝ} {d x : ℝ}

/-- Translated interval.
Use the closed interval from one to two scale lengths to the right. -/
def interval (d x : ℝ) := Icc (x+d) (x+2*d)

/-- Normalized slice.
Restrict the unstable marginal to the translated interval. -/
def slice (ν : Measure ℝ) (d x : ℝ) :=
  (ν (interval d x))⁻¹ • ν.restrict (interval d x)

/-- Shift triples.
Fix the first point and the multiplier and vary the second point. -/
def triples (ν : Measure ℝ) (d x : ℝ) :=
  (slice ν d x).map fun v => (x,v,(1:ℝ))

/-- Measurable interval mass.
Intersect the translated interval with a fixed measurable set. -/
theorem interval_mass {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun x => ν (E ∩ interval d x)) := by
  let D := {p : ℝ × ℝ | p.2 ∈ E ∧ p.1 + d ≤ p.2 ∧ p.2 ≤ p.1 + 2*d}
  have hd : MeasurableSet D := (measurable_snd hE).inter
    ((measurableSet_le (measurable_fst.add_const _) measurable_snd).inter
    (measurableSet_le measurable_snd (measurable_fst.add_const _)))
  exact measurable_measure_prodMk_left hd

/-- Slice mass.
Normalize on every interval of positive mass. -/
theorem slice_mass (h : ν (interval d x) ≠ 0) : slice ν d x univ = 1 := by
  rw [slice,smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,
    ENNReal.inv_mul_cancel h (measure_ne_top _ _)]

/-- Finite slices.
Include intervals of zero mass. -/
instance slice_finite : IsFiniteMeasure (slice ν d x) := by
  by_cases h : ν (interval d x) = 0
  · constructor
    simp [slice,Measure.restrict_apply,h]
  exact ⟨by rw [slice_mass h]; exact ENNReal.one_lt_top⟩

/-- Measurability of the triples.
Use the measurable slice family and the starting label. -/
theorem triples_measurable : Measurable (triples ν d) := by
  have ht : Measurable (fun x => ν (interval d x)) := by
    simpa only [univ_inter] using interval_mass (d := d) (ν := ν) MeasurableSet.univ
  have hs : Measurable (slice ν d) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp_rw [slice,smul_apply,smul_eq_mul,Measure.restrict_apply hE]
    exact ht.inv.mul (interval_mass hE)
  let f := fun p : ℝ × ℝ => (p.1,p.2,(1:ℝ))
  have hf : Measurable f := by unfold f; fun_prop
  have he (x : ℝ) : triples ν d x = ((slice ν d x).map (Prod.mk x)).map f := by
    rw [Measure.map_map hf measurable_prodMk_left]
    rfl
  rw [funext he]
  exact (Measure.measurable_map f hf).comp (measurable_attach hs)

/-- Support and mass.
Identify all three coordinates on a set of full measure. -/
theorem triples_at (h : ν (interval d x) ≠ 0) (hi : interval d x ⊆ I) (hI : MeasurableSet I) :
    triples ν d x univ = 1 ∧ ∀ᵐ p ∂triples ν d x, p.1 = x ∧
      p.2.1 ∈ Icc (x+d) (x+2*d) ∧ p.2.1 ∈ I ∧ p.2.2 = 1 := by
  have hf : Measurable (fun v : ℝ => (x,v,(1:ℝ))) := by fun_prop
  constructor
  · rw [triples,Measure.map_apply hf MeasurableSet.univ,preimage_univ,slice_mass h]
  unfold triples
  apply (ae_map_iff hf.aemeasurable ?_).mpr
  · apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact ⟨rfl,hv,hi hv,rfl⟩
  · exact (measurableSet_eq_fun measurable_fst measurable_const).inter
      ((measurable_snd.fst measurableSet_Icc).inter
        ((measurable_snd.fst hI).inter (measurableSet_eq_fun measurable_snd.snd measurable_const)))

end Flows.Anosov.Visits.Shift
