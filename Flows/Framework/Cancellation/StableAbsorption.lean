module

public import Flows.Framework.Cancellation.HeadIntegration

/-! # Absorption of a stable average by one return -/

@[expose] public section
open MeasureTheory Set Filter
namespace Flows.Framework.YoungStructure.Realization
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
open Past Tower
open scoped ENNReal
noncomputable section
open Function Recovery
open scoped Topology
variable {f : ℝ → ℝ} {F : (ℕ → ι) → ℝ → ℝ} {g : M → ℝ}
    {K L R : ℝ}
variable {U W : X × (ℕ → ι) → ℝ → ℝ} {a : ℝ}
variable {u w : Profile X Y} {v : X → ℝ → ℝ} {C c γ Q q D : ℝ}
open ProbabilityTheory

/-- Transport in stable heights.
Evaluate the profile at the inverse return and add the sum of
the preceding stable return times to the height. -/
def stablePull (T : YoungStructure ψ X Y ι) (n : ℕ) (U : X × (ℕ → ι) → ℝ → ℝ) :=
  Function.curry (uncurry U ∘ stableReturn T n)

/-- Conditional integrability for square integrable profiles.
For almost every future and height the conditional past measure
is finite and the section has integrable square. -/
theorem stable_sections (hm : Measurable (uncurry U))
    (hi : Integrable (fun z => uncurry U z ^ 2) (V.E.m.prod volume)) :
    ∀ᵐ p ∂T.ν.prod (volume : Measure ℝ), Integrable (fun y => U (p.1,y) p.2) (V.E.K p.1) := by
  filter_upwards [(V.integral_stableMean (U := fun p s => U p s ^ 2) hi).1] with p hp
  let _ : IsFiniteMeasure (V.E.K p.1) := ⟨by rw [V.E.normalized]; exact ENNReal.one_lt_top⟩
  have h : Measurable (fun y => U (p.1,y) p.2) :=
    hm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  exact ((memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr hp).integrable (by norm_num)

/-- One return followed by the full average.
The new future and the height translation depend only on the
first symbol at fixed future and height. Apply the first-symbol
identity at the common full set of integrable sections. -/
theorem stableMean_one (hm : Measurable (uncurry U))
    (hi : Integrable (fun z => uncurry U z ^ 2) (V.E.m.prod volume)) :
    uncurry (V.stableMean (stablePull T 1 U)) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer 1 (V.stableMean U)) := by
  have hp := V.stableReturn_preserves 1
  have hq := V.return_projection 1
  have hf := V.stable_sections (U := stablePull T 1 U) (hm.comp hp.measurable)
    (preserved_square hp hi).1
  have hg := V.stable_sections
    (U := stablePull T 1 (fun p => V.stableMean U p.1))
    ((V.measurable_stableMean hm).comp hq.measurable)
    (preserved_square hq (V.stableMean_square hm hi).1).1
  filter_upwards [hf,hg] with p h₁ h₂
  let F := fun (i : ι) (y : ℕ → ι) =>
    U (T.B.inverse i p.1,y) (p.2 + T.B.timeS (T.B.inverse i p.1))
  have hF (i) : Measurable (F i) :=
    hm.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  simp only [uncurry,stablePull,Function.curry,comp_apply,stableReturn,preceding,elapsed,
    iterate_one,add_zero,backward,stableMean,stableTransfer] at h₁ h₂ ⊢
  exact V.mean_after_head p.1 F hF h₁ h₂

/-- One return in unstable heights.
The endpoint shifts convert unstable transport into stable
transport before the full average is taken. -/
theorem fullAverage_one (hm : Measurable (uncurry U))
    (hi : Integrable (fun z => uncurry U z ^ 2) (V.E.m.prod volume)) :
    uncurry (V.fullAverage (V.transported U 1)) =ᵐ[T.ν.prod volume]
      uncurry (V.stableTransfer 1 (V.fullAverage U)) := by
  have hp := V.stable_coordinates_preserve
  have he := V.stableMean_one (U := V.stableCoordinates U) (hm.comp hp.measurable)
    (preserved_square hp hi).1
  exact (V.stableMean_congr (U := V.stableCoordinates (V.transported U 1))
    (W := stablePull T 1 (V.stableCoordinates U)) (V.coordinates_transport U 1)).trans he

end
end Flows.Framework.YoungStructure.Realization
