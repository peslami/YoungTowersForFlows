module

public import Flows.Anosov.Visits.VisitsPastChart

/-! # Cost of the stable comparison -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Metric
variable {b : Chart M} {z : ℝ × ℝ} {r D η : ℝ} {E : Set Coordinates}

/-- Distortion of the logarithmic cost.
Compare at fixed first label in a single chart. -/
theorem loss_chart (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hD : 0 ≤ D) (hb : A.Adapted b) (N : Heights.Neighborhood A b z r)
    (hd : E ⊆ b.target) (hs : MapsTo Prod.fst E (ball z N.ρ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ E, ∀ q ∈ E, q.1.1 = p.1.1 → improper A F (b.symm q) ≠ ∞ →
      loss A F D (b.symm p) - loss A F D (b.symm q) ≤ C := by
  obtain ⟨L,hL,h⟩ := variation hF he hb N hd hs
  refine ⟨D*|log L|,by positivity,?_⟩
  intro p hp q hq hx hf
  apply loss_le hD (abs_nonneg _) hf
  intro t ht
  have ha := (h 1 ⟨one_pos,le_rfl⟩ 0 le_rfl t ht p hp q hq).2 hx
  simp only [future,one_mul] at ha
  rw [← exp_log hL,← exp_add,exp_le_exp] at ha
  exact (sub_le_iff_le_add.mpr ha).trans (le_abs_self _)

/-- Exponentiation.
Use the one-sided bound for all positive exponents up to one. -/
theorem exp_diff {a d C ρ : ℝ} (hr : ρ ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) (h : a-d ≤ C) :
    exp (ρ*a) ≤ exp C * exp (ρ*d) := by
  rw [← exp_add,exp_le_exp]
  have he := (mul_le_mul_of_nonneg_left h hr.1.le).trans (mul_le_of_le_one_left hC hr.2)
  linarith

end Flows.Anosov.Visits
