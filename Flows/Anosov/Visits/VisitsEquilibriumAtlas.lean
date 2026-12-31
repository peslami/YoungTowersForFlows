module

public import Flows.Anosov.Passages.AnosovResidualAtlas
public import Flows.Anosov.Equilibrium.TransitiveEquilibrium
public import Flows.Anosov.Visits.VisitsGlobal

/-! # Exponential integrals for an equilibrium measure -/

@[expose] public section
open Set Metric MeasureTheory Real
open scoped ENNReal
noncomputable section
namespace Flows.Anosov
open Flows.Anosov.Flow Relative Transverse Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    [BorelSpace M] {A : Flow M} {μ : Measure M} {φ F : M → ℝ}

/-- Equilibrium marginals on a marked atlas.
Use the entire label interval in each box to normalize both transverse
measures. The same exponent works on every box. -/
theorem Flow.Transitive.visit_atlas (ht : A.Transitive) (he : A.Equilibrium φ μ) (p : M) :
    ∃ (P : Parameters A) (B : ∀ U ∈ P.s, MeasuredBox μ U) (L η : ℝ),
      0 < L ∧ Scales.Marked P L p ∧ η ∈ Ioc (0:ℝ) 1 ∧
      ∀ U, ∀ hU : U ∈ P.s, TransverseProduct (B U hU) (labels U) (labels U) η := by
  obtain ⟨P,L,hL,hp,η,hη,h⟩ := ht.product_atlas he p
  have ho (U : Passage.Box A) : OrdConnected (labels U) :=
    convex_iff_ordConnected.mp (convex_closedBall _ _)
  have hn (U : Passage.Box A) : (interior (labels U)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by linarith [U.pos]))⟩
  obtain ⟨B,hB,_⟩ := h labels labels (fun U _ =>
    ⟨Subset.rfl,Subset.rfl,ho U,ho U,hn U,hn U⟩)
  exact ⟨P,B,L,η,hL,hp,hη,hB⟩

/-- Lemma 12.1 (Exponential integrals).
For a fixed observable of negative mean, each sufficiently small
positive exponent gives a bound uniform in nonnegative time. -/
theorem Flow.Transitive.exponential_integral (ht : A.Transitive)
    (he : A.Equilibrium φ μ) {α H : ℝ} (hα : 0 < α)
    (hf : Framework.HolderControl F α H) (hm : (∫ x, F x ∂μ) < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ ∈ Ioc 0 ε, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t, 0 ≤ t →
      (∫ x, exp (ρ * total A F t x) ∂μ) ≤ C * exp (-c*t) := by
  let _ : IsFiniteMeasure μ := ⟨he.2.1.1.trans_lt ENNReal.one_lt_top⟩
  refine Visits.exponential he.2.1.2 (ht.support he).2 he.2.1.1 ?_ hα hf hm
  intro p
  obtain ⟨P,B,_⟩ := ht.visit_atlas he p
  exact covered_product B p

end Flows.Anosov
