module

public import Flows.Anosov.Scales.ScalesStableUnion
public import Flows.Anosov.Visits.VisitsMeasuredVisits

/-! # Closed sublevels of the improper integral -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}


variable {F χ : M → ℝ}

/-- Closed sublevels.
Apply lower semicontinuity along convergent sequences. -/
theorem closed_level (A : Flow M) (hF : Continuous F) (c : ℝ≥0∞) :
    IsClosed {p | improper A F p ≤ c} := by
  apply IsSeqClosed.isClosed
  intro x p hx hp
  let f := fun (n : ℕ) (t : ℝ) => ENNReal.ofReal (exp (total A F t (x n)))
  have hm (n : ℕ) : Measurable (f n) :=
    (continuous_iff_continuousAt.mpr fun u =>
      (total_derivative A hF (x n) u).continuousAt).rexp.measurable.ennreal_ofReal
  have ht (t : ℝ) : Tendsto (fun n => f n t) atTop
      (𝓝 (ENNReal.ofReal (exp (total A F t p)))) :=
    ((ENNReal.continuous_ofReal.comp (total_continuous A hF t).rexp).tendsto p).comp hp
  have h := lintegral_liminf_le (μ := volume.restrict (Ici (0:ℝ))) (u := atTop) hm
  simp only [fun t => (ht t).liminf_eq] at h
  apply h.trans
  apply liminf_le_of_le (by isBoundedDefault)
  intro b hb
  obtain ⟨i,hi⟩ := hb.exists
  exact hi.trans (hx i)

/-- Compact projection.
Project a closed set contained in the open core. -/
theorem compact_projection {S : Set M} (hs : IsClosed S) (hu : S ⊆ U.core) :
    IsCompact ((fun p => (U.b p).1.1) '' S) ∧
      ((fun p => (U.b p).1.1) '' S) ⊆ ball (0:ℝ) U.r := by
  let := A.compact
  refine ⟨hs.isCompact.image_of_continuousOn
    ((U.b.continuousOn.mono (fun p hp => (hu hp).1)).fst.fst),?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have hc : U.b p ∈ ball (0:Coordinates) U.r := (hu hp).2
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq] at hc
  exact (max_lt_iff.mp (max_lt_iff.mp hc).1).1

end Flows.Anosov.Visits
