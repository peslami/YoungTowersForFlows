module

public import Flows.Anosov.Equilibrium.AppendixLabelLength
public import Flows.Anosov.Equilibrium.AppendixMeasuredAtlas

/-! # Projecting a conformal measure into a transverse coordinate -/

@[expose] public section
open Set Filter MeasureTheory Real Metric Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
open Normal
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a r t : ℝ} {D : LeafDistance A ℝ a}
open Equilibrium Transverse
variable {φ : M → ℝ} {α K P δ τ : ℝ} {C : Set (LeafDistance A ℝ a)}
    {c B : ℝ≥0∞}
variable {I : Set ℝ} {ν : Measure ℝ} {p : ℝ → ℝ} {l L : ℝ}

/-- Measure in plaque labels.
Restrict the arclength coordinate map to its domain before taking the pullback. -/
def projected (p : ℝ → ℝ) (I : Set ℝ) (m : Measure ℝ) :=
  (m.comap (I.domRestrict p)).map (Subtype.val : I → ℝ)

/-- A Borel parametrization of the plaque.
The lower distance bound makes the restriction injective. -/
theorem LabelArc.embedding (h : LabelArc p I l L) :
    ContinuousOn p I ∧ MeasurableEmbedding (I.domRestrict p) := by
  have hl : LipschitzOnWith ⟨L,h.upper.le⟩ p I :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => (h.bounds x hx y hy).2
  refine ⟨hl.continuousOn,hl.continuousOn.measurableEmbedding h.compact.measurableSet ?_⟩
  intro x hx y hy he
  have hh := (h.bounds x hx y hy).1
  rw [he,dist_self] at hh
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh h.lower) dist_nonneg)

/-- Mass in plaque labels.
Only the part inside the original label interval contributes. -/
theorem LabelArc.projected_apply (h : LabelArc p I l L) (m : Measure ℝ)
    {E : Set ℝ} (he : MeasurableSet E) :
    projected p I m E = m (p '' (E ∩ I)) := by
  rw [projected,Measure.map_apply measurable_subtype_coe he,h.embedding.2.comap_apply]
  congr 1
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx,x.property⟩,rfl⟩
  rintro ⟨x,⟨hx,hi⟩,rfl⟩
  exact ⟨⟨x,hi⟩,hx,rfl⟩

/-- Projected interval estimates.
A single projection supplies finite mass, interval powers and the geometric length bound. -/
theorem MassBounds.projection {ha : 0 < a} (h : MassBounds C ha φ P r δ τ c B)
    (hφ : HolderControl φ α K) (hα : 0 < α) (hr : 0 < r)
    (hc : Translated C) (hτ : 0 < τ) (hD : D ∈ C) (ht : D.ArcTranslation)
    (hp : LabelArc p I l L) :
    let m := projected p I (D.leafMeasure ha φ P r)
    IsFiniteMeasure m ∧ IntervalBounds m I ∧
      (φ = potential A → P = 0 → LengthBounds m I) := by
  intro m
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_ball (0:ℝ)).mp
    (hp.compact.image_of_continuousOn hp.embedding.1).isBounded
  obtain ⟨J,hJ,g⟩ := h.upper hφ hα hr hc hτ R
  have hf : IsFiniteMeasure m := by
    constructor
    unfold m
    rw [hp.projected_apply _ MeasurableSet.univ,univ_inter]
    exact (measure_mono hR).trans_lt ((g D hD 0).trans_lt (lt_top_iff_ne_top.mpr hJ))
  refine ⟨hf,h.interval_powers hφ hα hr hc hτ hD ht hp ?_,?_⟩
  · intro x hx y hy _
    exact congrArg ENNReal.toReal ((hp.projected_apply _ measurableSet_Icc).trans
      (by rw [inter_eq_self_of_subset_left (hp.interval.out hx hy)]))
  intro he he'
  subst φ P
  apply hp.length ha hr ht
  intro E hi _ hm
  exact (hp.projected_apply _ hm).trans (by rw [inter_eq_self_of_subset_left hi])

end Flows.Anosov.Flow.LeafDistance
