module

public import Flows.Anosov.Sections.AnosovMixing

/-! # Equilibrium measures for transitive flows -/

@[expose] public section
open Set Filter Real MeasureTheory Flows.Framework
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Flow
open Scales Equilibrium
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a P : ℝ}
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- For Theorem B. Existence and uniqueness in the given metric.
Pass to the adapted metric only for construction of the conformal measures.
The variational inequalities and local product formula return to the given metric. -/
theorem Transitive.equilibrium (ht : A.Transitive)
    (hf : HolderControl φ α K) (ha : α ∈ Ioc (0:ℝ) 1) :
    ∃ (P : ℝ) (μ : Measure M), A.pressure φ = (P : EReal) ∧ A.Equilibrium φ μ ∧
      (∀ ν : Measure M, A.Equilibrium φ ν → ν = μ) ∧
      Measure.IsOpenPosMeasure μ ∧ Visits.Ergodic A μ := by
  obtain ⟨G⟩ := A.adapted_metric
  obtain ⟨C,hC,h⟩ := G.comparable_dist
  have hg := AdaptedMetric.change_bound _ G.space hC (fun x y => (h x y).2) ha.1 hf
  obtain ⟨P,hP,⟨ν,he,hu⟩,k⟩ := @conformal_measures M G.space _ G.model φ α _ G.a _ _
    ht G.pos (fun t ht x => (G.multipliers t ht x).1)
    (fun t ht x => (G.multipliers t ht x).2) hg ha
  have he' := (G.equilibrium_iff φ ν).mp he
  obtain ⟨_,H,_,_,_,_,_,hl⟩ := k.exists
  let _ : IsFiniteMeasure ν := ⟨he'.2.1.1.trans_lt ENNReal.one_lt_top⟩
  have hl' : LocalProducts A ν φ P (fun _ _ _ => True) := by
    apply G.local_products
    let _ := G.space
    exact ((hl ν he).plaques H.forward H.reverse).localProducts hg ha (fun _ _ _ _ _ => trivial)
  exact ⟨P,ν,(G.pressure_eq φ).symm.trans hP,he',
    fun μ hm => hu μ ((G.equilibrium_iff φ μ).mpr hm),
    hl'.full_support he'.2.1.2,hl'.ergodic he'.2.1⟩

/-- For Theorem B. Full support and ergodicity of any equilibrium measure. -/
theorem Transitive.support (ht : A.Transitive) (he : A.Equilibrium φ μ) :
    Measure.IsOpenPosMeasure μ ∧ Visits.Ergodic A μ := by
  obtain ⟨_,_,ha,hb,hf⟩ := he.1
  obtain ⟨_,ν,_,_,hu,hs⟩ := ht.equilibrium hf ⟨ha,hb⟩
  rwa [hu μ he]

end Flows.Anosov.Flow
