module

public import Flows.Anosov.Visits.VisitsCompareSquare

/-! # Deficit in a measured atlas -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F χ : M → ℝ} {η H G a : ℝ} {K : ℝ≥0} {φ : ℝ → ℝ}

/-- Measured deficit estimates.
Control the global tail, stable differences and all reference intervals. -/
theorem Cutoff.measured_deficit (h : Cutoff K φ) (hχ : Visit χ)
    (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hh : Framework.HolderControl χ η G)
    (hn : (∫ p, F p ∂μ) < 0) (ha : 0 < a) (hm : a < (∫ p, visits A F χ φ p ∂μ)/3)
    (h₀ : φ 0 = 0 ∨ φ = fun _ => 1)
    (hU : U ∈ P.s) {y : ℝ} (hy : y ∈ labels U) (t : ℝ) :
    let G := visits A F χ φ
    let D := deficit A G a
    let γ := fun u => strong (outer_origin U) ((u,y),t)
    let ν := (B U hU).ν
    GlobalTail A μ G a ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (b : Chart M) (u v : ℝ × ℝ) (s : ℝ),
      A.Adapted b → Plante.ShortLift A b u v s → v.1 = u.1 →
        let p := b.symm (u,s)
        let q := b.symm (v,A.advance b u v s)
        (D p = ∞ ∧ D q = ∞) ∨
          (D p ≠ ∞ ∧ D q ≠ ∞ ∧ |(D p).toReal - (D q).toReal| ≤ C)) ∧
    ∃ ε₀ L : ℝ, 0 < ε₀ ∧ 0 < L ∧ ∀ ε ∈ Ioc (0:ℝ) ε₀,
      ∀ x b : ℝ, x < b → Icc x b ⊆ ball (0:ℝ) U.r →
      ∀ Q : Set ℝ, Ioo x b ⊆ Q → Q ⊆ Icc x b → MeasurableSet Q →
        (∫⁻ u, weight A G a ε (γ u) ^ 2 ∂((ν Q)⁻¹ • ν.restrict Q)) ≤
          (⨅ u : Q, weight A G a ε (γ u) ^ 2) * ENNReal.ofReal L := by
  intro G D γ ν
  obtain ⟨C,hC,hg⟩ := h.stable hχ A hh hF hη
  refine ⟨h.global_tail hχ hp he hμ (covered_product B) hη hh hF hn ha hm,
    ⟨C,hC,fun b u v s hb hu hv => alternatives (hg b u v s hb hu hv) a⟩,?_⟩
  have hy' : (0:ℝ) ∈ ball 0 U.r := mem_ball_self U.pos
  obtain ⟨ε₀,L,hε,hL,_,hs⟩ :=
    h.reference_square hχ B hp he hμ hη hF hh hn ha hm h₀ hU hy' 0
  obtain ⟨Z,hZ,hb⟩ := h.box_total hχ hη hF hh (inner_labels U hy') 0 |t| (abs_nonneg _)
  refine ⟨ε₀,(exp (Z*ε₀) ^ 2)^2 * L,hε,by positivity,?_⟩
  intro ε he' x b hxb hi Q h₁ h₂ hM
  exact compare_square hM he' hZ
    (fun u hu => hb u (inner_labels U (hi (h₂ hu))) y hy t le_rfl)
    (hs ε he' x b hxb hi Q h₁ h₂ hM)

end Flows.Anosov.Visits
