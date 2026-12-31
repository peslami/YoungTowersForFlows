module

public import Flows.Anosov.Records.ScalesLocalEstimates
public import Flows.Anosov.Scales.ScalesMaximumEnd

/-! # Uniform bounds on the measured atlas -/

@[expose] public section
open Set Real
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Passage Relative
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {P' : Parameters A.backward} {n : ℕ} {l l' r a b : ℝ}
    {Q : Band P n l} {R : Band P' n l'}
variable {V : Volume M} {h : Reference A V} {L δ B T C η : ℝ}

open Metric Visits Transverse Filter MeasureTheory
open scoped ENNReal NNReal Topology
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- Ordinary bounds.
State the estimates with the original visit function. -/
def OrdinaryBounds (P : Parameters A) (μ : Measure M) :=
  ∃ B : ∀ U ∈ P.s, MeasuredBox μ U,
    ∀ U, ∀ hU : U ∈ P.s, ∀ x z p q c d : ℝ, x < z → p < q →
    Icc x z ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r → Icc p q ⊆ Icc c d →
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ ∀ y ∈ Icc c d, ∀ t : ℝ,
      let X := fun w => (U.b w).1.1
      let γ := fun u => strong (outer_origin U) ((u,y),t)
      let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
      let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
      ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) → tsupport χ ⊆ U.core →
      let Z := X '' tsupport χ
      IsCompact Z ∧ X '' {p | 0 < χ p} ⊆ Z ∧ EndBounds U (Icc x z) Z c d p q θ ∧
        (Z ⊆ interior (Icc x z) → ∀ a > 0, a < (∫ p, χ p ∂μ)/3 →
        Shift.FixedFirst (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ
          (fun ε => realWeight A χ a ε γ))

/-- Corrected bounds.
State the estimates with the corrected visit function. -/
def CutoffBounds (P : Parameters A) (μ : Measure M) (h : Reference A V) :=
  ∃ B : ∀ U ∈ P.s, MeasuredBox μ U,
    ∀ U, ∀ hU : U ∈ P.s, ∀ x z p q c d : ℝ, x < z → p < q → c < d →
      Icc x z ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
      Icc p q ⊆ Icc c d → ∀ y ∈ Icc c d, ∀ t : ℝ,
      let F := Visits.signed (divergence h) 0 true
      let X := fun w => (U.b w).1.1
      let γ := fun u => strong (outer_origin U) ((u,y),t)
      let ν := firstMarginal (B U hU).m (Icc x z) (Icc p q) (Icc x z)
      let σ := secondMarginal (B U hU).m (Icc x z) (Icc p q) (Icc p q)
      ∀ K : ℝ≥0, ∀ φ : ℝ → ℝ, Cutoff K φ → (∀ᶠ u in 𝓝[≥] (0:ℝ), φ u = 0) →
      ∃ C₀ > 0, ∀ D ≥ C₀, ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) →
        tsupport χ ⊆ U.core →
        let Z := X '' (tsupport χ ∩ {w | improper A F w ≤ ENNReal.ofReal D})
        IsCompact Z ∧ X '' {p | 0 < visits A F χ φ p} ⊆ Z ∧
          EndBounds U (Icc x z) Z c d p q P.α ∧
          (Z ⊆ interior (Icc x z) → ∀ a > 0, a < (∫ w, visits A F χ φ w ∂μ)/3 →
          Shift.FixedFirst (A.coefficients U.b).time (Icc x z) (Icc c d) Z ν σ
            (fun ε => realWeight A (visits A F χ φ) a ε γ))

omit [BorelSpace M] in
/-- Ordinary application.
Choose the measures of the atlas boxes. -/
theorem OrdinaryFirst.applied (d : AtlasData P μ L) (ho : OrdinaryFirst P μ) :
    OrdinaryBounds P μ := by
  let B := fun U (hU : U ∈ P.s) => (d.measured U hU).some
  refine ⟨B,?_⟩
  intro U hU x z p q c d' hx hp hi hj hJ
  obtain ⟨θ,hθ,h₁,h₂,h₃⟩ := ho U hU x z p q c d' hx hp hi hj hJ
  refine ⟨θ,hθ,h₁,?_⟩
  intro y hy t X γ ν σ χ hχ hg hs Z
  obtain ⟨hc,hz,hf⟩ := h₃ B y hy t χ hχ hg hs
  exact ⟨hc,hz,(h₂ Z).maximum hi (hJ.trans hj),hf⟩

omit [BorelSpace M] in
/-- Corrected application.
Use the same choice in the presence of a cutoff. -/
theorem CutoffFirst.applied (d : AtlasData P μ L) (ho : CutoffFirst P μ h) :
    CutoffBounds P μ h := by
  let B := fun U (hU : U ∈ P.s) => (d.measured U hU).some
  refine ⟨B,?_⟩
  intro U hU x z p q c d' hx hp hcd hi hj hJ y hy t F X γ ν σ K φ hφ h₀
  obtain ⟨C,hC,hg⟩ := ho B U hU x z p q c d' hx hp hcd hi hj hJ y hy t K φ hφ h₀
  refine ⟨C,hC,?_⟩
  intro D hD χ hχ hG hs Z
  obtain ⟨hc,hz,he,hf⟩ := hg D hD χ hχ hG hs
  exact ⟨hc,hz,he.maximum hi (hJ.trans hj),hf⟩

end Flows.Anosov.Scales
