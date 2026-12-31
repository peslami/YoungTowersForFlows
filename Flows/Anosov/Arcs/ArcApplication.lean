module

public import Flows.Anosov.Arcs.ArcEquidistribution
public import Flows.Anosov.Arcs.ArcInterior

/-! # Arc estimates on the two finite atlases -/

@[expose] public section
open Set MeasureTheory Flows.Framework
noncomputable section
namespace Flows.Anosov.Arcs
open Flow
variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace Space M] {A : Flow M} {μ : Measure M}

/-- Realization of the arc family in a chart.
The stable label is fixed along each horizontal arc. The product formula
uses the full density on the box. -/
def InChart (A : Flow M) (μ : Measure M) (b : Box A.borelFlow) : Prop :=
  ProductFormula b μ ∧ ∃ (U : Flow.Chart M) (R : Heights A U),
    b.I = R.I ∧ b.J = R.J ∧ ∀ x ∈ b.I, ∀ y ∈ b.J, b.arc x y = R.oU x y

/-- Weighted and normalized estimates on one box. -/
theorem InChart.estimates {b : Box A.borelFlow} (h : InChart A μ b)
    (hμ : μ univ = 1) (hm : Scales.Rates A μ) :
    Estimates A.borelFlow μ b.toFamily := by
  obtain ⟨hb,U,R,hI,hJ,ha⟩ := h
  refine full_to_arc hμ (full_arc (A := A) rfl hμ ?_ b hb (place_continuous b (A := A) rfl)
    (open_box b rfl R hI hJ ha))
  intro a d ha ha' hd hd'
  obtain ⟨C,c,hC,hc,H,_⟩ := hm a d ha ha' hd hd'
  exact ⟨C,c,hC,hc,H⟩

/-- Common constants in both directions of time.
Use exponential mixing in positive time and invariance to obtain both estimates
on every arc of the forward and backward atlases. -/
theorem both_atlases {ι κ : Type*} [Finite ι] [Finite κ]
    (b : ι → Box A.borelFlow) (b' : κ → Box A.backward.borelFlow)
    (h : ∀ i, InChart A μ (b i)) (h' : ∀ j, InChart A.backward μ (b' j))
    (hμ : μ univ = 1) (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hm : Scales.Rates A μ) {γ α : ℝ} (hγ : γ ∈ Ioc (0 : ℝ) 1) (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ i, AtRate A.borelFlow μ (b i).toFamily γ α C c) ∧
      ∀ j, AtRate A.backward.borelFlow μ (b' j).toFamily γ α C c :=
  atlas_arcs (fun i => (b i).toFamily) (fun j => (b' j).toFamily)
    (fun i => (h i).estimates hμ hm) (fun j => (h' j).estimates hμ (hm.reverse hp)) hγ hα

end Flows.Anosov.Arcs
