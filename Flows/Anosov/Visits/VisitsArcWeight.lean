module

public import Flows.Anosov.Visits.VisitsQuotient

/-! # Weight integrals on unstable arcs -/

@[expose] public section
open Set Filter MeasureTheory Real
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {F : M → ℝ} {B : ℝ}

open scoped NNReal
open Flow Transverse Metric
variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} {b : Chart M}
    {m : Measure (ℝ × ℝ)} {ν σ : Measure ℝ} {H : ℝ × ℝ → ℝ}
    {c C α : ℝ} {z : ℝ × ℝ} {r : ℝ}
    [IsFiniteMeasure m] [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure μ]


variable {K : ℝ≥0} {φ : ℝ → ℝ} {χ : M → ℝ} {L : ℝ}

omit [IsFiniteMeasure μ] in
/-- Transfer to an arc.
Thicken in the stable label and time at a fixed unstable label. -/
theorem Cutoff.arc (h : Cutoff K φ) (hχ : Visit χ)
    (hh : Framework.HolderControl χ α L) (hF : Framework.HolderControl F α B) (he : 0 < α)
    (R : Heights A b) (hi : InBox μ b m)
    (hd : Density m ν σ R.I R.J H c C) (N : Heights.Neighborhood A b z r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ a ρ : ℝ, 0 ≤ ρ →
    ∀ Q ⊆ R.I, ∀ V ⊆ R.J, ∀ T : Set ℝ, MeasurableSet Q → MeasurableSet V →
    MeasurableSet T → ν Q ≠ 0 → Q ×ˢ V ⊆ ball z N.ρ →
    MapsTo (shiftHeight (Function.uncurry R.u)) ((Q ×ˢ V) ×ˢ T) b.target →
    ∀ y ∈ V, ∀ s ∈ T,
      ENNReal.ofReal c * ν Q * σ V * volume T *
        (∫⁻ p, weight A (visits A F χ φ) a ρ p
           ∂arcMeasure ν Q (fun x => strong R ((x,y),s))) ≤
      ENNReal.ofReal (exp (D*ρ)) * ∫⁻ p, weight A (visits A F χ φ) a ρ p ∂μ := by
  obtain ⟨D,hD,hp'⟩ := h.plaque hχ hh hF he R.adapted N
  refine ⟨D,hD,?_⟩
  intro a ρ hr Q hQ V hV T hq hv hT hp hs hz y hy s hs'
  obtain ⟨g,hg,hg'⟩ := strong_extension R
  have hm : AEMeasurable (fun x => strong R ((x,y),s)) (ν.restrict Q) := by
    have hm' : Measurable (fun x => g ((x,y),s)) :=
      hg.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const)
    apply hm'.aemeasurable.congr
    filter_upwards [ae_restrict_mem hq] with x hx
    exact hg' ⟨⟨hQ hx,hV hy⟩,mem_univ _⟩
  have hf := (h.visit hχ A (hF.continuous he)).weight_measurable A a ρ
  refine le_trans (thicken R hi hd hQ hV hq hv hT hp hz hm hf
    (K := ENNReal.ofReal (exp (D*ρ))) ?_) ?_
  · intro w hw
    let p : Coordinates := ((w.1.1,y),s)
    have hp'' : p ∈ (Q ×ˢ V) ×ˢ T := ⟨⟨hw.1.1,hy⟩,hs'⟩
    have hu := hp' _ (hz hp'') (hs hp''.1) _ (hz hw) (hs hw.1) rfl
    rw [read_shift R (hz hp''),read_shift R (hz hw)] at hu
    exact weight_compare hu a hr
  exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _


end Flows.Anosov.Visits
