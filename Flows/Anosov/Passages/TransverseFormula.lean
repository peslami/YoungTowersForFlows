module

public import Flows.Anosov.Passages.TransverseStrong
public import Flows.Anosov.Passages.TransverseMarginals

/-! # Density formulas in the two height coordinates -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Transverse
open Flow
variable {I J : Set ℝ} {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ}
    {H : ℝ × ℝ → ℝ} {c C : ℝ} {S : Set Coordinates}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ]

/-- Density after adjoining time.
Multiply the density formula by Lebesgue measure in the height variable. -/
theorem Density.time (h : Density m ν σ I J H c C)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hs : MeasurableSet S) (hl : MapsTo Prod.fst S (I ×ˢ J)) :
    (m.prod volume) S = ∫⁻ z in S, ENNReal.ofReal (H z.1) ∂(ν.prod σ).prod volume := by
  have hb : S ⊆ (I ×ˢ J) ×ˢ (univ : Set ℝ) := fun _ hz => ⟨hl hz,mem_univ _⟩
  have he := congrArg (fun ρ : Measure (ℝ × ℝ) => (ρ.prod (volume : Measure ℝ)) S)
    (h.restrict hi hj)
  rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply hs,
    inter_eq_self_of_subset_left hb,restrict_withDensity (hi.prod hj),
    prod_withDensity_left₀ h.integrable.aemeasurable.ennreal_ofReal,
    Measure.restrict_prod_eq_prod_univ,
    ← restrict_withDensity ((hi.prod hj).prod MeasurableSet.univ),
    Measure.restrict_apply hs,inter_eq_self_of_subset_left hb,withDensity_apply _ hs] at he
  exact he

variable {M : Type} [MetricSpace M] [ChartedSpace Space M] [MeasurableSpace M]
    {A : Flow M} {b : Chart M} {μ : Measure M}

/-- Density at both origins.
Use the same coordinate measures and density for the two choices of height. -/
theorem InBox.strong_density (h : InBox μ b m) (R : Heights A b)
    (hd : Density m ν σ R.I R.J H c C)
    (hs : MeasurableSet S) (hl : MapsTo Prod.fst S (R.I ×ˢ R.J)) :
    (MapsTo (shiftHeight (Function.uncurry R.u)) S b.target →
      μ ((fun z : Coordinates => A.act z.2 (R.oU z.1.1 z.1.2)) '' S) =
        ∫⁻ z in S, ENNReal.ofReal (H z.1) ∂(ν.prod σ).prod volume) ∧
    (MapsTo (shiftHeight (Function.uncurry R.s)) S b.target →
      μ ((fun z : Coordinates => A.act z.2 (R.oS z.1.1 z.1.2)) '' S) =
        ∫⁻ z in S, ENNReal.ofReal (H z.1) ∂(ν.prod σ).prod volume) := by
  rw [← hd.time R.first.measurableSet R.second.measurableSet hs hl]
  exact h.strong R hs hl

end Flows.Anosov.Transverse
