module

public import Flows.Anosov.Visits.VisitsStable

/-! # Visit integrals in box coordinates -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
open Flow Metric
variable [MeasurableSpace M] [BorelSpace M] {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ}
    {H η : ℝ} {b : Chart M} {z : ℝ × ℝ} {r : ℝ}

/-- Comparison at fixed first label.
Align the strong stable origins and account for both shifts of time. -/
theorem Cutoff.plaque (h : Cutoff K φ) (hχ : Visit χ)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (hb : A.Adapted b) (N : Heights.Neighborhood A b z r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ b.target, p.1 ∈ ball z N.ρ →
      ∀ q ∈ b.target, q.1 ∈ ball z N.ρ → q.1.1 = p.1.1 → ∀ t : ℝ, 0 ≤ t →
        |total A (visits A F χ φ) t (b.symm p) -
          total A (visits A F χ φ) t (b.symm q)| ≤ C := by
  obtain ⟨D,hD,hd⟩ := h.stable hχ A hh hF he
  obtain ⟨a,d,L,_,_,hL,hl⟩ := hb.1
  have hm (p : Coordinates) (hp : p ∈ b.target) : |p.2| ≤ L := by
    rw [hl] at hp
    exact (abs_lt.mpr hp.2).le
  have hn := N.height
  refine ⟨D + 4*L + 2*N.ε,by positivity,?_⟩
  intro p hp hp' q hq hq' hx t ht
  obtain ⟨hs,hτ⟩ := N.lifts _ hp' _ hq'
  let τ := A.advance b p.1 q.1 0
  have hq'' : |τ-q.2| ≤ N.ε+L :=
    (abs_sub _ _).trans (add_le_add hτ.le (hm q hq))
  have h₁ : A.act (-p.2) (b.symm p) = b.symm (p.1,0) := by
    rw [hb.2.2.2.1 p.1 p.2 hp,A.add,neg_add_cancel,A.zero]
  have h₂ : A.act (τ-q.2) (b.symm q) = b.symm (q.1,τ) := by
    rw [hb.2.2.2.1 q.1 q.2 hq,hb.2.2.2.1 q.1 τ (N.control _ hq' _ hq' _ hτ).1,
      A.add,sub_add_cancel]
  have hu := h.visit hχ A (hF.continuous he)
  have hv := hu.translate A t (-p.2) (b.symm p)
  have hw := hu.translate A t (τ-q.2) (b.symm q)
  have h₃ := hd b p.1 q.1 0 hb hs hx t ht
  rw [h₁,abs_neg] at hv
  rw [h₂] at hw
  change |total A _ t _ - total A _ t (b.symm (q.1,τ))| ≤ D at h₃
  apply abs_le.mpr
  constructor <;> linarith only [hm p hp,hq'',abs_le.mp hv,abs_le.mp hw,abs_le.mp h₃]


end Flows.Anosov.Visits
