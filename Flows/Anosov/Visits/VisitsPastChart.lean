module

public import Flows.Anosov.Visits.VisitsLossVariation

/-! # Past visits in local coordinates -/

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
    {H η : ℝ}

/-- Past comparison at varying heights.
Align the strong unstable origins and include the cost of the shift. -/
theorem Cutoff.past_chart (h : Cutoff K φ) (hχ : Visit χ) (A : Flow M)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {b : Chart M} {z : ℝ × ℝ} {r : ℝ},
      A.Adapted b → ∀ N : Heights.Neighborhood A b z r,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ b.target, p.1 ∈ ball z N.ρ →
      ∀ q ∈ b.target, q.1 ∈ ball z N.ρ → q.1.2 = p.1.2 →
      improper A F (b.symm p) ≠ ∞ → improper A F (b.symm q) ≠ ∞ →
      ∀ t : ℝ, 0 ≤ t →
        total A (visits A F χ φ) t (A.act (-t) (b.symm p)) -
        total A (visits A F χ φ) t (A.act (-t) (b.symm q)) ≤
          C + loss A F D (b.symm q) := by
  obtain ⟨D,hD,hs⟩ := h.unstable hχ A hh hF he
  refine ⟨D,hD,?_⟩
  intro b z r hb N
  obtain ⟨a,d,L,_,_,hL,hl⟩ := hb.1
  have hm (p : Coordinates) (hp : p ∈ b.target) : |p.2| ≤ L := by
    rw [hl] at hp
    exact (abs_lt.mpr hp.2).le
  have hn := N.height
  have hB := hF.nonneg
  refine ⟨4*(N.ε+L) + D*(2*B*(N.ε+L)),by positivity,?_⟩
  intro p hp hp' q hq hq' hy hf hg t ht
  obtain ⟨hlift,hτ⟩ := N.lifts _ hp' _ hq'
  let τ := A.advance b p.1 q.1 0
  have hq'' : |τ-q.2| ≤ N.ε+L :=
    (abs_sub _ _).trans (add_le_add hτ.le (hm q hq))
  have h₁ : A.act (-p.2) (b.symm p) = b.symm (p.1,0) := by
    rw [hb.2.2.2.1 p.1 p.2 hp,A.add,neg_add_cancel,A.zero]
  have h₂ : A.act (τ-q.2) (b.symm q) = b.symm (q.1,τ) := by
    rw [hb.2.2.2.1 q.1 q.2 hq,hb.2.2.2.1 q.1 τ (N.control _ hq' _ hq' _ hτ).1,
      A.add,sub_add_cancel]
  have hp'' : |-p.2| ≤ N.ε+L := by
    rw [abs_neg]
    exact (hm p hp).trans (le_add_of_nonneg_left hn.le)
  have hc := hF.continuous he
  have ha := hs b _ _ 0 hb hlift hy
  dsimp only at ha
  rw [← h₁,← h₂] at ha
  have ht' := ha ((finite_shift A hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) _ _).mpr hf)
    ((finite_shift A hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) _ _).mpr hg) t t ⟨ht,le_rfl⟩
  rw [A.add,A.add,add_comm (-t),add_comm (-t),← A.add,← A.add] at ht'
  have h₃ := (h.visit hχ A hc).translate A t (-p.2) (A.act (-t) (b.symm p))
  have h₄ := (h.visit hχ A hc).translate A t (τ-q.2) (A.act (-t) (b.symm q))
  have h₅ := loss_shift hc (fun x => (Real.norm_eq_abs _).symm.trans_le (hF.bound x)) hD hg hq''
  linarith only [ht',h₅,(abs_le.mp h₃).1,(abs_le.mp h₄).2,hp'',hq'']

end Flows.Anosov.Visits
