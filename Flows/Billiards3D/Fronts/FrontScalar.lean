import Flows.Billiards3D.Landing.FrontTower
import Flows.Framework.Mixing.ScalarPair

/-! # Real and complex estimates on individual fronts -/

open Billiard3D MeasureTheory Set Filter Real Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Front
open Motion
variable {T : Table} {h : T.FiniteHorizon} {P : Params} {ℓ : StdPair}
    {K A c α N L : ℝ}

/-- Single-front estimate.
Only the restriction of the initial weight to the front is controlled. -/
def FrontRate (h : T.FiniteHorizon) (P : Params) (𝕜 : Type) [RCLike 𝕜]
    (K α A c : ℝ) :=
  ∀ ℓ : StdPair, Starts T P ℓ → Lip K ℓ →
    ∀ (f : E3 × E3 → 𝕜) (N : ℝ), HolderControl (fun x : ℓ.leaf => f x) P.γ N →
    ∀ (g : Phase T → 𝕜) (L : ℝ), HolderControl g α L → ∀ t : ℝ, 0 ≤ t →
      ‖(∫ x, f x * g (observeAt h t x) ∂ℓ.meas) - (∫ x, f x ∂ℓ.meas)*(∫ p, g p ∂vol h)‖ ≤
        A*(1+ℓ.bdry)*exp (-c*t)*N*L

/-- Measurable extension of the weight. -/
theorem Starts.extend_weight (hs : Starts T P ℓ) {f : E3 × E3 → ℂ}
    (hf : HolderControl (fun x : ℓ.leaf => f x) P.γ N) :
    ∃ F : E3 × E3 → ℂ, Measurable F ∧ F =ᵐ[ℓ.meas] f ∧
      HolderControl (fun x : ℓ.leaf => F x) P.γ N ∧ Integrable F ℓ.meas := by
  classical
  have he := hs.pre.std.toIsGenStdPair
  have hm : MeasurableSet ℓ.leaf :=
    he.graph.isOpen.measurableSet.image_of_continuousOn_injOn
      (he.graph.continuousOn_phase.mono subset_closure) ℓ.phase_injective.injOn
  have hc : ContinuousOn f ℓ.leaf :=
    continuousOn_iff_continuous_domRestrict.mpr (hf.continuous P.γ_pos)
  let F := ℓ.leaf.piecewise f (fun _ => 0)
  have hu : Measurable F := hc.measurable_piecewise continuousOn_const hm
  have hx (x : ℓ.leaf) : F x = f x := piecewise_eq_of_mem _ _ _ x.property
  obtain ⟨hn,_,_⟩ := hs.weight (f := fun x => (f x).re) hf.components.1
  let _ : IsFiniteMeasure ℓ.meas := ⟨hn.trans_lt ENNReal.one_lt_top⟩
  refine ⟨F,hu,he.ae_leaf.mono (fun x h => hx ⟨x,h⟩),?_,?_⟩
  · simpa only [hx] using hf
  refine (integrable_const N).mono' hu.aestronglyMeasurable ?_
  filter_upwards [he.ae_leaf] with x h
  exact (congrArg norm (hx ⟨x,h⟩)).le.trans (hf.bound ⟨x,h⟩)

end Flows.Billiards3D.Front
