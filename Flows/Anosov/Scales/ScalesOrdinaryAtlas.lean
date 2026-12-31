module

public import Flows.Anosov.Scales.ScalesOrdinaryDisplacements
public import Flows.Anosov.Records.RecordsCuts

/-! # Ordinary visits on a measured atlas -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Scales
open Flows.Anosov.Flow Relative Passage Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} [MeasurableSpace M] {μ : Measure M}

/-- Ordinary displacements.
Specify uniformity across the choices of visits in one rectangle. -/
def OrdinaryDisplacements (P : Parameters A) (B : ∀ U ∈ P.s, MeasuredBox μ U) :=
  ∀ U, ∀ hU : U ∈ P.s, ∀ t : ℝ, ∀ (I : Records.ArcCell) (y c d p q : ℝ),
    p < q → Icc p q ⊆ Icc c d → y ∈ Icc c d →
    I.closed ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r →
    let γ := fun r => strong (outer_origin U) ((r,y),t)
    let ν := firstMarginal (B U hU).m I.closed (Icc p q) I.closed
    let σ := secondMarginal (B U hU).m I.closed (Icc p q) (Icc p q)
    ∀ χ : M → ℝ, Visit χ → (∃ G, Framework.HolderControl χ 1 G) → tsupport χ ⊆ U.core →
      let X := fun r => (U.b r).1.1
      let Z := X '' tsupport χ
      IsCompact Z ∧ X '' {p | 0 < χ p} ⊆ Z ∧
        (Z ⊆ interior I.closed → ∀ a > 0, a < (∫ w, χ w ∂μ)/3 →
        Displacements (A.coefficients U.b).time I.closed (Icc c d) Z ν σ
          (fun ε => realWeight A χ a ε γ))

variable [BorelSpace M] [IsFiniteMeasure μ]

/-- From one-sided estimates.
Use the ordinary visit on each projected support. -/
theorem ordinary_of_bounds (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ) (hμ : μ univ = 1)
    (h : ∀ U ∈ P.s, ∀ I : Set ℝ, ∀ c d p q : ℝ,
      I ⊆ ball (0:ℝ) U.r → Icc c d ⊆ ball (0:ℝ) U.r → Icc p q ⊆ Icc c d → p < q →
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ Z : Set ℝ, OneEnd U I Z c d p q η) :
    OrdinaryDisplacements P B := by
  intro U hU t I y c d p q hpq hJ hy hi hj γ ν σ
  rintro χ hχ ⟨G,hG⟩ hs X Z
  obtain ⟨hZ,_,hz⟩ := projected_support hs
  refine ⟨hZ,hz,?_⟩
  intro hsub a ha hm
  obtain ⟨η,hη,hη',ho⟩ := h U hU I.closed c d p q hi hj hJ hpq
  exact (ordinary_displacements hχ hs B hp he hμ zero_lt_one hG ha hm hU
    (hj hy) t I.lt hpq hi hj hJ hsub hη hη' ho).2.2

end Flows.Anosov.Scales
