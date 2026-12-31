module

public import Flows.Anosov.Sections.SectionLocalConstant

/-! # Global constancy of the common limit -/

@[expose] public section
open Set MeasureTheory Filter Real Flows.Framework
open scoped Topology ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse Metric
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
    {F g : M → ℝ} {B : ℝ} {u : ℕ → ℝ}


variable [Measure.IsOpenPosMeasure μ]

omit [ChartedSpace Space M] [BorelSpace M] in
/-- Agreement on overlaps.
Nonempty open intersections have positive measure. Connectedness
then gives a single constant and compactness gives a finite cover. -/
theorem glue_constant [CompactSpace M] [ConnectedSpace M]
    (h : ∀ p : M, ∃ (E : Set M) (c : ℝ), IsOpen E ∧ p ∈ E ∧ ∀ᵐ x ∂μ.restrict E, g x = c) :
    ∃ c, ∀ᵐ x ∂μ, g x = c := by
  choose E c ho hp hg using h
  have he (x y : M) (hy : y ∈ E x) : c x = c y := by
    let D := E x ∩ E y
    have hh : μ D ≠ 0 := ((ho x).inter (ho y)).measure_ne_zero μ ⟨y,hy,hp y⟩
    have : NeZero (μ.restrict D) := ⟨fun h => hh (by
      simpa using congrArg (fun m : Measure M => m univ) h)⟩
    obtain ⟨z,hx',hy'⟩ := ((ae_restrict_of_ae_restrict_of_subset
      (show D ⊆ E x from inter_subset_left) (hg x)).and
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hg y))).exists
    exact hx'.symm.trans hy'
  have hc : IsLocallyConstant c := by
    intro S
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [(ho x).mem_nhds (hp x)] with y hy
    exact show c y ∈ S from he x y hy ▸ (show c x ∈ S from hx)
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover E ho
    (fun x _ => mem_iUnion.mpr ⟨x,hp x⟩)
  refine ⟨c p,?_⟩
  have hh : ∀ᵐ x ∂μ.restrict (⋃ i ∈ t, E i), g x = c p := by
    apply (ae_restrict_biUnion_iff E t.countable_toSet _).mpr
    intro i _
    rw [hc.apply_eq_of_preconnectedSpace p i]
    exact hg i
  rwa [eq_univ_of_univ_subset ht,Measure.restrict_univ] at hh

/-- A constant subsequential mean.
Only the product charts and invariance enter the averaging argument. -/
theorem constant_mean [IsFiniteMeasure μ] (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (hw : ∀ p, Nonempty (ProductChart A μ p)) {α : ℝ} (ha : 0 < α) (hF : HolderControl F α B) :
    ∃ (c : ℝ) (u : ℕ → ℝ), (∀ n, 0 < u n) ∧ Tendsto u atTop atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => mean A F (u n) x) atTop (𝓝 c) := by
  let := A.compact
  let := A.connected
  obtain ⟨g,u,hg,ht,hu,h⟩ := both_means hp (hF.continuous ha)
    (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x))
  obtain ⟨c,hc⟩ := glue_constant (fun p => local_constant (hw p).some ha hF hg hu ht h)
  refine ⟨c,u,ht,hu,?_⟩
  filter_upwards [hc,h] with x hx hy
  rw [← hx]
  exact hy.1
