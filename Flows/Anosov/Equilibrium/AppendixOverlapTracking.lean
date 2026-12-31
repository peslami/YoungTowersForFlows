module

public import Flows.Anosov.Equilibrium.AppendixCenterProduct

/-! # Tracking across two boxes at the same orbit -/

@[expose] public section
open Set Real MeasureTheory Function Flows.Framework Metric
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a R S T σ τ t : ℝ} {p q z w : M}

/-- Comparison by two tracked arcs.
Transport the first estimate by the time between the common orbit points.
Remove the second shift only after applying the triangle inequality. -/
theorem overlap_tracking (A : Flow M) (a : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (L : ℝ) :
    ∃ D ≥ 0, ∀ p q z w σ τ t, A.Tracks p z σ a R → A.Tracks q w τ a S →
      A.act t z = w → |τ| ≤ L → |t| ≤ L → A.Tracks p q (σ+t-τ) a D := by
  obtain ⟨C,hC,h⟩ := Records.bounded_times A L
  refine ⟨C*(S+C*R),by positivity,?_⟩
  rintro p q z w σ τ t hp hq rfl hu ht b hb
  have k := (h t ht _ _).trans (mul_le_mul_of_nonneg_left (hp b hb) hC.le)
  rw [A.add,add_comm t b,← A.add] at k
  have hm := dist_triangle_left (A.act (b+τ) q) (A.act t (A.act (b+σ) p))
    (A.act b (A.act t z))
  have hn := (h (-τ) (by rwa [abs_neg]) _ _).trans (mul_le_mul_of_nonneg_left
    (hm.trans (add_le_add (hq b hb) k)) hC.le)
  simp only [A.add,show -τ+(b+τ) = b by ring,
    show -τ+(t+(b+σ)) = b+(σ+t-τ) by ring] at hn
  exact hn.trans_eq (by ring)

/-- Transport of the forward logarithmic weight.
Evaluate the two routes from the first center to the second orbit point. -/
theorem overlap_cost (hφ : HolderControl φ α K) (hα : 0 < α)
    (ha : 0 < a) (hR : 0 ≤ R) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hp : A.Tracks p z σ a R) (hq : A.Tracks q w τ a S)
    (he : A.act t z = w) (hk : A.Tracks p q (σ+t-τ) a T) (P : ℝ) :
    A.omegaPlus φ P p q (σ+t-τ) + A.omegaPlus φ P q w τ =
      A.omegaPlus φ P p z σ + A.omegaPlus φ P z w t := by
  have h := A.tracks_act z t a
  rw [he] at h
  rw [← hk.cocycle hq hφ hα ha hT hS P,sub_add_cancel,hp.cocycle h hφ hα ha hR le_rfl P]

end Flows.Anosov.Flow
