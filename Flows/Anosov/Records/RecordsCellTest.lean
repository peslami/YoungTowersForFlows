module

public import Flows.Anosov.Records.RecordsBlockWaiting
public import Flows.Anosov.Records.RecordsAtlasDecay
public import Flows.Anosov.Records.RecordsCellTransport

/-! # Terminal comparisons for paired cells -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Transverse Scales
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {α H δ : ℝ}
    {P : Parameters A} {V : Volume M}

/-- Cell comparison.
Collect the mass and power estimates at the terminal arc. -/
def CellTest (v : Reference A V) (δ ρ k C c E : ℝ)
    (ν : Measure ℝ) (γ : ℝ → M) (Q : ArcCell) (N : ℕ) :=
  ν Q.labels ≠ 0 ∧ ∃ ξ : Measure M, ξ univ = 1 ∧
    (∀ S, MeasurableSet S →
      k*(arcMeasure ν Q.labels γ).real (A.act N ⁻¹' S) ≤ ξ.real S) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫⁻ p, ENNReal.ofReal ((exp (-δ*t) * (v.jac t p)⁻¹)^ρ) ∂ξ) ≤
        ENNReal.ofReal (C * exp (-c*t))) ∧
    (∫⁻ p, (improper A (signed (divergence v) δ true) p)^ρ ∂ξ) ≤ ENNReal.ofReal E

variable [IsFiniteMeasure μ]

/-- Uniform comparison.
Choose constants common to shifted reference arcs. -/
theorem cell_tests (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (v : Reference A V) (hv : ∀ x, DifferentiableAt ℝ (fun t => log (v.jac t x)) 0)
    (ha : 0 < α) (hF : Framework.HolderControl (divergence v) α H)
    (hm : (∫ x, divergence v x ∂μ) = 0) (hδ : 0 < δ) (T : ℝ) :
    ∃ ε k : ℝ, 0 < ε ∧ 0 < k ∧ ∀ l > 0, ∃ ρ C c E : ℝ, ρ ∈ Ioo (0:ℝ) 1 ∧
      0 < C ∧ 0 < c ∧ 0 < E ∧
      ∀ U, ∀ hU : U ∈ P.s, ∀ (x y a b t : ℝ), x ∈ ball (0:ℝ) U.r → y ∈ Icc a b →
        |t| ≤ T → ∀ (n : ℕ) (Q : ArcCell) (R : Band P n l),
          OnCell U Q a b R → Margins R ε →
          CellTest v δ ρ k C c E (B U hU).ν (A.act t ∘ arc U x y) Q n := by
  obtain ⟨ε,hε,g⟩ := atlas_decay B hp he hμ ha
  obtain ⟨k,hk,r⟩ := atlas_ratio B
  refine ⟨ε,k,hε,hk,?_⟩
  intro l hl
  let G := Moved A (AtlasFamily B ε l) (T+1)
  obtain ⟨ρ,C,c,E,hr,hC,hc,hE,h⟩ := terminal_bounds (P := fun _ : Unit => G) hμ
    {()} (fun _ _ => g l hl (T+1)) v hv ha hF hm hδ
  refine ⟨ρ,C,c,E,hr,hC,hc,hE,?_⟩
  intro U hU x y a b t hx hy ht n Q R ho hw
  obtain ⟨rfl,hl',hr',rfl,rfl,hj⟩ := ho
  have h₁ : Ioo R.a R.b ⊆ Q.labels := by rw [hl',hr']; exact Ioo_subset_Ico_self
  have h₂ : Q.labels ⊆ Icc R.a R.b := by rw [hl',hr']; exact Ico_subset_Icc_self
  obtain ⟨hν,ξ,s,hξ,h₀,hs,hcomp⟩ := transport_cell B hp r R (hj.symm ▸ ordConnected_Icc)
    hw hx hy h₁ h₂ measurableSet_Ico t
  refine ⟨hν,ξ.map (A.act s),?_,hcomp,h _ ⟨(),Finset.mem_singleton_self _,
    ξ,s,hξ,hs.trans (by linarith),rfl⟩⟩
  rw [Measure.map_apply (A.spatial s).continuous.measurable MeasurableSet.univ,
    preimage_univ,h₀]

end Flows.Anosov.Records
