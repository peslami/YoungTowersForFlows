module

public import Flows.Framework.Mixing.ScalarThick

/-! # Uniform estimates for complex tests averaged in height -/

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Flows.Framework.YoungStructure.Realization
open Thickening
noncomputable section
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization) {Z : Set X} {C c γ D β α : ℝ} (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (ht : T.ExponentialTail)
include hD ht

/-- For Corollary 10.4. Complex observables on thickened plaques.
One pair of constants works for both normalized kernels and all initial pasts. -/
theorem thickened_complex {χ : ℝ → ℝ} {η ξ : ℝ} (hc : ContDiff ℝ 1 χ)
    (hn : ∀ s, 0 ≤ χ s) (hs : ∀ s, 1 < |s| → χ s = 0) (hm : (∫ s, χ s) = 1)
    (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (he : ξ ≤ η) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ (y : Y) (F : X → ℂ), (∀ x, ‖F x‖ ≤ 1) →
      (∀ x z, ‖F x-F z‖ ≤ dist x z ^ η) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ k, k = scaled χ δ ∨ k = interval δ → ∀ L (g : M → ℂ), HolderControl g 1 L → ∀ t : ℝ,
        ‖(∫ x, F x * complexAverage ψ k g t (T.u (x,y)) ∂T.ν) -
          (∫ x, F x ∂T.ν) * (∫ p, g p ∂V.phaseMeasure)‖ ≤
            A * δ^(-(1/2:ℝ)-ξ) * Real.exp (-d*t) * L := by
  let _ := T.future.1
  let _ := T.phase_borel
  let _ : IsFiniteMeasure T.ν := ⟨T.mass.trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure V.phaseMeasure := ⟨V.phase_invariant.1.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨A,d,hA,hd,h⟩ := V.thickened H hD ht hc hn hs hm hx hx' he
  refine ⟨4*A,d,by positivity,hd,?_⟩
  intro y F hf hv δ hδ hδ' k hker L g hg t
  have hu : HolderControl F η 1 := ⟨zero_le_one,hf,fun x z => by simpa using hv x z⟩
  have hi := hu.integrable (μ := T.ν) (hx.trans_le he)
  have hj := hg.integrable (μ := V.phaseMeasure) one_pos
  have hG := (hg.continuous one_pos).measurable
  obtain ⟨K,hκ⟩ : ∃ K, Kernel k δ ξ K := by
    rcases hker with rfl | rfl
    · obtain ⟨J,_,hJ⟩ := smooth_kernel hc hn hs hm
      exact ⟨_,hJ δ ξ hδ hδ' hx hx'⟩
    exact ⟨_,interval_kernel hδ hδ' hx hx'⟩
  have hv' : Measurable (fun x => complexAverage ψ k g t (T.u (x,y))) :=
    (hκ.complex_measurable hG t).comp
      (T.unstable_origin.comp (measurable_id.prodMk measurable_const))
  have hp : Integrable (fun x => ‖F x‖ * ‖complexAverage ψ k g t (T.u (x,y))‖) T.ν := by
    refine (hi.norm.mul_const L).mono' (hi.norm.aestronglyMeasurable.mul
      hv'.norm.aestronglyMeasurable) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hκ.complex_parts hG hg.bound t _).1 (norm_nonneg _)
  obtain ⟨hr,hs'⟩ := bilinear_parts (hu.continuous (hx.trans_le he)).measurable hv' hp
  simp only [(hκ.complex_parts hG hg.bound t _).2.1,(hκ.complex_parts hG hg.bound t _).2.2]
    at hr hs'
  have hh (u : X → ℝ) (v : M → ℝ) (ha : HolderControl u η 1) (hb : HolderControl v 1 L) :=
    h y u (fun x => by simpa using ha.bound x) (fun x z => by simpa using ha.variation x z)
      δ hδ hδ' k hker L v hb t
  refine (bilinear_bound (K := A * δ^(-(1/2:ℝ)-ξ) * Real.exp (-d*t) * L)
    hr hs' ?_ ?_ ?_ ?_).trans_eq (by ring)
  · rw [(integral_parts hi).1,(integral_parts hj).1]
    exact hh _ _ hu.components.1 hg.components.1
  · rw [(integral_parts hi).2,(integral_parts hj).2]
    exact hh _ _ hu.components.2 hg.components.2
  · rw [(integral_parts hi).1,(integral_parts hj).2]
    exact hh _ _ hu.components.1 hg.components.2
  · rw [(integral_parts hi).2,(integral_parts hj).1]
    exact hh _ _ hu.components.2 hg.components.1

end
end Flows.Framework.YoungStructure.Realization
