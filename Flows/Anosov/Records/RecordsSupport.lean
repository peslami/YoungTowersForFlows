module

public import Flows.Anosov.Records.RecordsComponentLower
public import Flows.Anosov.Scales.ScalesIntegrableSquare

/-! # Integrability on stopping components -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {ν σ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {ι : Type} [Countable ι]

/-- Integrable square.
Use the compact coordinate rectangle on every component. -/
theorem Stopping.integrable (P : Stopping ν ι) (U : Passage.Box A)
    (hs : ∀ i, P.piece i ⊆ labels U) (hy : ∀ᵐ y ∂σ, y ∈ labels U) (t : ℝ) :
    let f := fun p => evaluate (A.coefficients U.b).time p ^ 2
    Integrable f ((P.triples t).prod (σ.prod σ)) ∧ ∀ i, Integrable f (P.component t σ i) := by
  intro f
  have hstable : ∀ᵐ y ∂σ.prod σ, y.1 ∈ labels U ∧ y.2 ∈ labels U :=
    (Measure.quasiMeasurePreserving_fst.ae hy).and (Measure.quasiMeasurePreserving_snd.ae hy)
  have both (μ : Measure (ℝ × ℝ × ℝ)) [IsFiniteMeasure μ]
      (h : ∀ᵐ p ∂μ, p.1 ∈ labels U ∧ p.2.1 ∈ labels U) :
      Integrable f (μ.prod (σ.prod σ)) := by
    apply integrable_square
    have h₁ := (Measure.quasiMeasurePreserving_fst (ν := σ.prod σ)).ae h
    have h₂ := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae hstable
    filter_upwards [h₁,h₂] with p hp hq
    exact ⟨hp.1,hp.2,hq⟩
  constructor
  · have : IsFiniteMeasure (P.triples t) := ⟨by rw [P.triples_mass]; exact ENNReal.one_lt_top⟩
    apply both
    filter_upwards [P.together t] with p hp
    obtain ⟨i,hi,hj,_⟩ := hp
    exact ⟨hs i hi,hs i hj⟩
  intro i
  let := P.arc_finite i
  apply both
  have hm : Measurable (fun p : ℝ × ℝ => (p.1,p.2,t)) := by fun_prop
  have hD : MeasurableSet (labels U) := measurableSet_closedBall
  apply (ae_map_iff hm.aemeasurable
    ((measurable_fst hD).inter ((measurable_fst.comp measurable_snd) hD))).mpr
  have ha : ∀ᵐ x ∂P.arc i, x ∈ labels U :=
    (Measure.ae_smul_measure (ae_restrict_mem (μ := ν) (P.sets i)) _).mono fun _ hx => hs i hx
  exact (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae ha)

end Flows.Anosov.Records
