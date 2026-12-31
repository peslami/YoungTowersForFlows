module

public import Flows.Anosov.Visits.VisitsTerminalFamily

/-! # Fractional powers on compact families of terminal arcs -/

@[expose] public section
open Set Real Metric MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {b : Chart M} (R : Heights A b)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {ν σ : Measure ℝ}
    {m : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure m]
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] {H : ℝ × ℝ → ℝ}
    {F : M → ℝ} {B η c C : ℝ} {K : Set Coordinates}

/-- Uniform terminal power bound.
Take a common exponent for the finitely many local families. -/
theorem terminal_powers
    (hi : IsCompact R.I) (hj : IsCompact R.J) (hi' : (interior R.I).Nonempty)
    (hj' : (interior R.J).Nonempty) (hν : IntervalBounds ν R.I)
    (hσ : IntervalBounds σ R.J) (hk : IsCompact K)
    (ht : K ⊆ b.target) (hl : MapsTo Prod.fst K (R.I ×ˢ R.J))
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ)
    (he : Ergodic A μ) (hμ : μ univ = 1) (hw : ∀ p, Nonempty (ProductChart A μ p))
    (hb : InBox μ b m) (hd : Density m ν σ R.I R.J H c C)
    (hη : 0 < η) (hF : Framework.HolderControl F η B) (hn : (∫ p, F p ∂μ) < 0) :
    ∃ δ > 0, ∀ l > 0, PowerBound A F (TerminalFamily R ν K δ l) := by
  obtain ⟨s,δ,hδ,h⟩ := terminal_families R μ hi hj hi' hj' hν hσ hd.lower hk ht hl
  refine ⟨δ,hδ,?_⟩
  intro l hl'
  obtain ⟨L,hL,h'⟩ := h l hl'
  obtain ⟨ε,hε,hp'⟩ := finite_families
    (P := fun P : Patch R => Family μ R P.N ν σ c (L P)) s (fun τ p => (improper A F p)^τ)
    (fun P _ => family_power hp he hμ hw R hb hd P.N hη hF hn (hL P))
  refine ⟨ε,hε,?_⟩
  intro τ hτ
  obtain ⟨D,hD,H'⟩ := hp' τ hτ
  exact ⟨D,hD,fun ξ hξ => H' ξ (h' ξ hξ)⟩

end Flows.Anosov.Visits
