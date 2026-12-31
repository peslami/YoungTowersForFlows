module

public import Flows.Anosov.Scales.VisitsMeasuredReference
public import Flows.Anosov.Scales.ScalesOrdinaryAtlas

/-! # The visit and displacement estimates on the same arc -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Visits Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    [MeasurableSpace M] {μ : Measure M} {P : Parameters A} {U : Passage.Box A}

/-- One visit for the weight and displacement estimates.
The two interval measures are the unextended marginals. The same
stable reference label and time define the weight for both estimates. -/
structure BoxVisit (U : Passage.Box A) (I : ArcCell) (J Z : Set ℝ)
    (ν σ : Measure ℝ) (G : M → ℝ) (a : ℝ) (γ : ℝ → M) : Prop where
  visit : Visit G
  compact : IsCompact Z
  inside : Z ⊆ interior I.closed
  projects : (fun p => (U.b p).1.1) '' {p | 0 < G p} ⊆ Z
  displacements : Displacements (A.coefficients U.b).time I.closed J Z ν σ
    (referenceWeight A G a I.closed γ)
  controls : ∀ T : ℝ, 0 ≤ T →
    let w := referenceWeight A G a I.closed γ
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, Measurable (w ε) ∧ (∀ v, 1 ≤ w ε v) ∧
        Integrable (w ε) ν ∧ (∫ u, w ε u ∂ν) ≤ C ∧
        Integrable (fun u => w ε u ^ 2) ν ∧ (∫ u, w ε u ^ 2 ∂ν) ≤ C) ∧
      (∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ p, deficit A G a p ≠ ∞ → ∀ s : ℝ, 0 ≤ s →
        deficit A G a (A.act s p) ≠ ∞ ∧
        (weight A G a ε (A.act s p)).toReal / (weight A G a ε p).toReal ∈
          Icc (exp (-a*ε*s)) (exp (ε * total A (fun q => G q - a) s p))) ∧
      ∀ᵐ u ∂ν, u ∈ I.closed ∧ deficit A G a (γ u) ≠ ∞ ∧
        ∀ ε ∈ Ioc (0:ℝ) ε₀, ∀ v ∈ labels U, ∀ s : ℝ, |s| ≤ T →
          let p := strong (outer_origin U) ((u,v),s)
          deficit A G a p ≠ ∞ ∧
            (weight A G a ε p).toReal / w ε u ∈ Icc (exp (-C*ε)) (exp (C*ε))

variable [BorelSpace M] [IsFiniteMeasure μ]
    {I : ArcCell} {J Z : Set ℝ} {χ F : M → ℝ} {K : ℝ≥0} {φ : ℝ → ℝ} {H D a y p q : ℝ}

/-- Replace the real weight by its everywhere positive version.
The exceptional set for the two weight formulas is null for the
actual first marginal of the distinguished rectangle. -/
theorem measured_box_visit (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hU : U ∈ P.s) (ht : y ∈ ball (0:ℝ) U.r) (t : ℝ)
    (hpq : p < q) (hi : I.closed ⊆ ball (0:ℝ) U.r) (hj : Icc p q ⊆ ball (0:ℝ) U.r)
    {η : ℝ} (hη : 0 < η) (hF : Framework.HolderControl F η H) (hn : (∫ p, F p ∂μ) < 0) (hχ : Visit χ) (hh : Framework.HolderControl χ η D)
    (h : Cutoff K φ) (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (ha : 0 < a) (hm : a < (∫ x, visits A F χ φ x ∂μ)/3)
    (hk : IsCompact Z) (hz : Z ⊆ interior I.closed)
    (hX : (fun z => (U.b z).1.1) '' {z | 0 < visits A F χ φ z} ⊆ Z) :
    let G := visits A F χ φ
    let γ := fun r => strong (outer_origin U) ((r,y),t)
    let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
    let σ := secondMarginal (B U hU).m I.closed (Icc p q) (Icc p q)
    Displacements (A.coefficients U.b).time I.closed J Z ν σ
      (fun ε => realWeight A G a ε γ) → BoxVisit U I J Z ν σ G a γ := by
  intro G γ ν σ hd
  have hC := fun T hT => h.measured_reference hχ B hp he hμ hη hF hh hn ha hm
    h₀ hU ht t T hT I.lt hpq hi hj
  refine ⟨h.visit hχ A (hF.continuous hη),hk,hz,hX,?_,hC⟩
  obtain ⟨_,_,_,_,_,_,h'⟩ := hC 0 le_rfl
  exact hd.reference (h'.mono fun _ hx => hx.1) (h'.mono fun _ hx => hx.2.1)

end Flows.Anosov.Records
