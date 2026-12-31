module

public import Flows.Anosov.Visits.VisitsReferencePullbacks

/-! # Normalized interval weights -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology NNReal
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {B H η a τ C : ℝ}
open Transverse Flow
variable {r k : ℝ} {P : Measure M → Prop}

/-- Expansion to a prescribed family.
Include expansion time zero and record the passage comparison. -/
def Expands (A : Flow M) (P : Measure M → Prop) (k r : ℝ) (ν : Measure ℝ)
    (γ : ℝ → M) (Q : Set ℝ) :=
  ∃ (t : ℝ) (ξ : Measure M), 0 ≤ t ∧ P ξ ∧ ξ univ = 1 ∧ TerminalArc A γ Q t r ∧
    ∀ E, MeasurableSet E → k*(arcMeasure ν Q γ).real (A.act t ⁻¹' E) ≤ ξ.real E

/-- Interval estimate for both visits.
Bound the normalized integral by the infimum over all initial labels. -/
theorem Cutoff.label_square (h : Cutoff K φ) (hχ : Visit χ)
    (hh : Framework.HolderControl χ η H) (hF : Framework.HolderControl F η B) (he : 0 < η)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1) (ha : 0 < a)
    (hp : PowerBound A F P) (hw : WeightBound A (visits A F χ φ) a P)
    (hk : 0 < k) (hr : 0 ≤ r) :
    ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧ ∀ ε ∈ Ioc (0:ℝ) ε₀,
    ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (γ : ℝ → M) (Q : Set ℝ),
      MeasurableSet Q → ν Q ≠ 0 → AEMeasurable γ (ν.restrict Q) → Expands A P k r ν γ Q →
      (∫⁻ x, weight A (visits A F χ φ) a ε (γ x) ^ 2 ∂((ν Q)⁻¹ • ν.restrict Q)) ≤
        (⨅ y : Q, weight A (visits A F χ φ) a ε (γ y) ^ 2) * ENNReal.ofReal L := by
  obtain ⟨B',c,hB,hc,hb⟩ := Plante.rates A
  obtain ⟨D,hD,hd⟩ := h.either_before hχ A hh hF he (mul_nonneg hB.le hr) hc h₀ ha
  obtain ⟨τ,ρ,C,hτ,hρ,hC,hρD,hb'⟩ := common_exponent hp hw hD
  let E := max C (exp τ * (1+C))
  have hE : 0 < E := hC.trans_le (le_max_left _ _)
  refine ⟨ρ/4,k⁻¹*(E+E),by positivity,by positivity,?_⟩
  intro ε hε ν _ γ Q hQ hq hγ hA
  obtain ⟨t,ξ,ht,hξ,hm,hg,hT⟩ := hA
  have : IsFiniteMeasure ξ := ⟨hm.trans_lt ENNReal.one_lt_top⟩
  have : IsFiniteMeasure (arcMeasure ν Q γ) :=
    ⟨(normalized_mass hq hγ).trans_lt ENNReal.one_lt_top⟩
  have hv := h.visit hχ A (hF.continuous he)
  obtain ⟨hi,hj⟩ := hb' ξ hξ
  apply on_labels hv hγ
  apply hv.interval_bound (hF.continuous he) ht hε.1.le (by linarith [hε.2])
    hD hτ hρD hk hC hm _ hT hi hj
  intro y hy hy'
  filter_upwards [hg.almost hr (fun s hs => (hb s hs).2) hQ hγ hy] with x hx
  exact fun hfin => hd x y hy' t hfin hx

end Flows.Anosov.Visits
