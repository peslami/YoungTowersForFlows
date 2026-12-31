module

public import Flows.Framework.Mixing.SmoothKernel

/-! # Thickened unstable plaques -/

@[expose] public section
open MeasureTheory Set
namespace Flows.Framework.YoungStructure.Realization
universe v
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y : Type*} {ι : Type v} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
    (V : T.Realization)
variable {Z : Set X} {C c γ D β α : ℝ} (H : Visits.Family T.F Z T.ν)
    (hD : Boxes.Conditions T.B T.F T.ν V.stableMeasure Z H C c γ D β α)
    (ht : T.ExponentialTail)
include hD ht

open Thickening

/-- Corollary 10.4 (Thickened plaques).
The same constants work for the normalized smooth kernel
and the normalized interval at every radius up to one. -/
theorem thickened {χ : ℝ → ℝ} {η ξ : ℝ} (hc : ContDiff ℝ 1 χ)
    (hn : ∀ s, 0 ≤ χ s) (hs : ∀ s, 1 < |s| → χ s = 0) (hm : (∫ s, χ s) = 1)
    (hx : 0 < ξ) (hx' : ξ ≤ 1/2) (he : ξ ≤ η) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ (y : Y) (F : X → ℝ), (∀ x, |F x| ≤ 1) →
      (∀ x z, |F x-F z| ≤ dist x z ^ η) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ k, k = scaled χ δ ∨ k = interval δ → ∀ L g, HolderControl g 1 L → ∀ t : ℝ,
        |(∫ x, F x * average ψ k g t (T.u (x,y)) ∂T.ν) -
          (∫ x, F x ∂T.ν) * (∫ p, g p ∂V.phaseMeasure)| ≤
            A * δ^(-(1/2:ℝ)-ξ) * Real.exp (-d*t) * L := by
  let _ := T.future.1
  have hξ : ξ ≤ 1 := by linarith
  obtain ⟨P,d,hP,hd,h⟩ := V.plaque_decay H hD ht hx hξ (show (1:ℝ) ≤ 2 by norm_num)
  obtain ⟨J,hJ,hk⟩ := smooth_kernel hc hn hs hm
  refine ⟨P*max J 1,d,by positivity,hd,?_⟩
  intro y F hf hu δ hδ hδ' k hker L g hg t
  have hv (x z) : |F x-F z| ≤ 1 * dist x z ^ η := by simpa using hu x z
  have hF := (continuous_density (hx.trans_le he) hv).measurable
  obtain ⟨B,hB,hB',hκ⟩ : ∃ B, 0 < B ∧ B ≤ max J 1 ∧
      Kernel k δ ξ (B * δ^(-(1/2:ℝ)-ξ)) := by
    rcases hker with rfl | rfl
    · exact ⟨J,hJ,le_max_left _ _,hk δ ξ hδ hδ' hx hx'⟩
    exact ⟨1,one_pos,le_max_right _ _,by simpa using interval_kernel hδ hδ' hx hx'⟩
  have hr := hκ.regular hδ' (by positivity) y hF one_pos hf T.future.2.2.2 hx hξ he hv
  have hi := h _ _ hr L g hg t
  rw [hκ.profile_mass] at hi
  simp only [Profile.observe,Kernel.profile,mul_assoc,integral_const_mul,one_mul] at hi
  have hL := hg.nonneg
  refine hi.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hB' hP.le) (show 0 ≤ δ^(-(1/2:ℝ)-ξ) by positivity)) (Real.exp_pos (-d*t)).le) hL))
  ring

end Flows.Framework.YoungStructure.Realization
