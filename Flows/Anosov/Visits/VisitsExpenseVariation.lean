module

public import Flows.Anosov.Visits.VisitsLossChart

/-! # Variation of the weighted integrand -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open Flow Metric
open scoped NNReal
variable [MeasurableSpace M] [BorelSpace M] {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ}
    {H η : ℝ}

/-- Weighted plaque comparison.
Allow a different bound on each rectangle and a common coefficient of the logarithmic loss. -/
def ExpenseVariation (A : Flow M) (F G : M → ℝ) (D : ℝ) :=
  ∀ {b : Chart M} {z : ℝ × ℝ} {r : ℝ} {E : Set Coordinates},
    A.Adapted b → ∀ N : Heights.Neighborhood A b z r,
    E ⊆ b.target → MapsTo Prod.fst E (ball z N.ρ) →
    ∃ L : ℝ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) 1, ∀ t, 0 ≤ t → ∀ u, 0 ≤ u →
      let V := fun x => expense A F D ρ x * future A G ρ u x
      WeightedVariation b E L (fun p => improper A F p ≠ ∞)
        (past A G ρ t) V (fun x => past A G ρ t x / expense A F D ρ x) V

/-- Transfer of the loss to the future.
Combine distortion estimates at fixed first or second labels. -/
theorem Cutoff.variation (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η) (a : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ExpenseVariation A F (fun p => a - visits A F χ φ p) D := by
  obtain ⟨D,hD,ha⟩ := h.past_chart hχ A hh hF he
  refine ⟨D,hD,?_⟩
  intro b z r E hb N hd hs
  obtain ⟨L₁,h₁,hp⟩ := ha hb N
  obtain ⟨L₂,h₂,hq⟩ := h.plaque hχ hh hF he hb N
  obtain ⟨L₃,h₃,hc⟩ := loss_chart hF he hD hb N hd hs
  have hv := h.visit hχ A (hF.continuous he)
  refine ⟨exp (L₁+L₂+L₃),exp_pos _,?_⟩
  intro ρ hr t ht u hu V p ip fp q iq fq
  constructor
  · intro hy
    have h' := hp q (hd iq) (hs iq) p (hd ip) (hs ip) hy.symm fq fp t ht
    simp only [Visits.past,expense,hv.shifted]
    rw [← exp_sub,← mul_sub]
    apply exp_diff hr (by positivity)
    linarith only [h',h₂,h₃]
  intro hx
  have h' := (abs_le.mp (hq p (hd ip) (hs ip) q (hd iq) (hs iq) hx u hu)).1
  have h'' := hc p ip q iq hx fq
  unfold V
  simp only [expense,future,hv.shifted]
  rw [← exp_add,← mul_add,← exp_add (ρ * _) (ρ * _),← mul_add]
  apply exp_diff hr (by positivity)
  linarith only [h',h'',h₁]

end Flows.Anosov.Visits
