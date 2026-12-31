module

public import Flows.Anosov.Equilibrium.AppendixUnitLine
public import Flows.Anosov.Pressure.PlaqueSplit

/-! # Uniform finite bounds at a fixed duration -/

@[expose] public section
open Set Filter Real Metric MeasureTheory Flows.Framework
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {φ : M → ℝ} {α K a r P δ t s : ℝ} {C : Set (LeafDistance A ℝ a)}
    {D E : LeafDistance A ℝ a}

variable {B c ρ : ℝ}

open Normal

/-- Uniform finiteness.
Translate the terminal coordinates by the image of the center. Their range
then lies in one compact interval independent of the initial line. -/
theorem boundsSum_exists (hu : ∀ D ∈ C, D.UnitLine) (ha : 0 < a)
    (hf : Continuous φ) (P : ℝ) (hr : 0 < r) (ht : 0 ≤ t) :
    ∃ B > 0, BoundsSum C φ P r t B := by
  classical
  let _ := A.compact
  obtain ⟨L,hL⟩ := isCompact_univ.bddAbove_image (A.factor_continuous A.unstable_line t).continuousOn
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image
    (A.logCost_continuous hf continuous_id (continuous_const (y := t)) P).continuousOn
  obtain ⟨N,hN⟩ := packing_bound (isCompact_closedBall (0:ℝ) (L*r)) (half_pos hr)
  refine ⟨(N+1:ℝ)*exp K,by positivity,?_⟩
  intro D hD p F hF hsep
  have h := (hu D hD).arc ha
  obtain ⟨e,hd,_,_⟩ := h t ht
  let f := fun x => e x - e p
  have hi : Function.Injective f := fun _ _ he => e.injective (sub_left_inj.mp he)
  have hc : F.card ≤ N := by
    rw [← Finset.card_image_of_injective F hi]
    apply hN
    · intro u hu
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨z,_,hz⟩ := h.ratio ht p x
      have hp : 0 < A.un t (D.point z) := A.factor_pos A.unstable_line _ _
      rw [geometric_factor,inv_mul_eq_div,eq_div_iff hp.ne',mul_comm] at hz
      rw [mem_closedBall,show f x = e x - e p from rfl,dist_zero_right,← dist_eq_norm,
        dist_comm,← hd,← hz]
      exact mul_le_mul (hL (mem_image_of_mem _ (mem_univ _))) (hF x hx) dist_nonneg
        (hp.le.trans (hL (mem_image_of_mem _ (mem_univ _))))
    intro u hu v hv huv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hv
    unfold f
    rw [dist_sub_right,← hd]
    exact hsep x hx y hy (fun he => huv (congrArg f he))
  calc
    _ ≤ ∑ _x ∈ F, exp K := Finset.sum_le_sum fun x _ =>
      exp_le_exp.mpr (hK (mem_image_of_mem _ (mem_univ (D.point x))))
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans
        (le_add_of_nonneg_right zero_le_one)) (exp_pos _).le


end Flows.Anosov.Flow.LeafDistance
