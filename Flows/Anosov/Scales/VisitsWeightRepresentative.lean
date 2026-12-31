module

public import Flows.Anosov.Scales.VisitsDisplacement

/-! # Changing representatives of the weight -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Visits
open Records
variable {τ : ℝ → ℝ → ℝ → ℝ → ℝ} {I J Z : Set ℝ}
    {ν σ : Measure ℝ} {w g : ℝ → ℝ → ℝ}
    {η κ ε₀ c C d : ℝ} {S : ℝ → Measure (ℝ × ℝ × ℝ)}

/-- Fixed scale.
Preserve the image estimate under almost everywhere equality of weights. -/
theorem AtScale.congr_weight (h : AtScale τ I J Z ν σ w η κ ε₀ c C d S)
    (he : ∀ ε ∈ Ioc 0 ε₀, w ε =ᵐ[ν] g ε) : AtScale τ I J Z ν σ g η κ ε₀ c C d S := by
  refine ⟨h.measurable,h.triples,h.circuit,h.movements,?_⟩
  intro ε hε E hE hm m h₁
  have hi : initialWeight ν (w ε) Z = initialWeight ν (g ε) Z :=
    withDensity_congr_ae (ae_restrict_of_ae ((he ε hε).mono
      (fun _ hx => congrArg ENNReal.ofReal hx)))
  have hh := h.images ε hε E hE hm m h₁
  unfold displacementJoint at hh ⊢
  rwa [hi,integral_congr_ae (ae_restrict_of_ae (he ε hε))] at hh

/-- All scales.
Keep the family of triples unchanged. -/
theorem Displacements.congr_weight (h : Displacements τ I J Z ν σ w)
    (he : ∀ ε > (0:ℝ), w ε =ᵐ[ν] g ε) : Displacements τ I J Z ν σ g := by
  obtain ⟨η,κ,ε₀,d₀,c,C,hη,hκ,hε,hd,hc,hC,h⟩ := h
  refine ⟨η,κ,ε₀,d₀,c,C,hη,hκ,hε,hd,hc,hC,?_⟩
  intro d hd' hdy
  obtain ⟨S,hS⟩ := h d hd' hdy
  exact ⟨S,hS.congr_weight fun ε he' => he ε he'.1⟩

end Flows.Anosov.Visits
