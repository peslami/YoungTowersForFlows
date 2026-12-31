module

public import Flows.Anosov.Equilibrium.AppendixArclength

/-! # Arclength change at arbitrary real times -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Flow.LeafDistance
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {a : ℝ} {D : LeafDistance A ℝ a}

/-- Range at a fixed real time.
Use the positive minimum of the multiplier at this time. -/
theorem UnitLine.range_all (h : D.UnitLine) (t : ℝ) :
    Function.Surjective (A.arcCoord (A.act t ∘ D.point) 0) := by
  let := A.compact
  let := A.connected
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (A.factor_continuous A.unstable_line t).continuousOn
  let c := A.un t p
  have hc : 0 < c := A.factor_pos A.unstable_line _ _
  let f := A.arcCoord (A.act t ∘ D.point) 0
  have hf : Differentiable ℝ f := fun x => (h.deriv_at t x).differentiableAt
  have he (x : ℝ) : c ≤ deriv f x := by
    rw [show deriv f x = A.un t (D.point x) from (h.deriv_at t x).deriv]
    exact hp (mem_univ _)
  have hz : f 0 = 0 := by simp [f,arcCoord]
  intro y
  let r := |y| / c
  have hr : 0 ≤ r := div_nonneg (abs_nonneg _) hc.le
  have hmul : c * r = |y| := mul_div_cancel₀ _ hc.ne'
  have hl := mul_sub_le_image_sub_of_le_deriv hf he (neg_nonpos.mpr hr)
  have hu := mul_sub_le_image_sub_of_le_deriv hf he hr
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self hr) hf.continuous.continuousOn
    (show y ∈ Icc (f (-r)) (f r) from ⟨by linarith [neg_abs_le y],by linarith [le_abs_self y]⟩)
  exact ⟨x,hx⟩

/-- Inverse arclength coordinate.
The new parameter has reciprocal velocity and preserves the orientation. -/
theorem UnitLine.change (h : D.UnitLine) (t : ℝ) :
    ∃ e : ℝ ≃ₜ ℝ, StrictMono e.symm ∧ ContDiff ℝ 1 e.symm ∧
      (∀ x, e x = A.arcCoord (A.act t ∘ D.point) 0 x) ∧
      ∀ y, HasDerivAt e.symm (A.un t (D.point (e.symm y)))⁻¹ y := by
  let f := A.arcCoord (A.act t ∘ D.point) 0
  have hd (x : ℝ) : deriv f x = A.un t (D.point x) := (h.deriv_at t x).deriv
  have hs : StrictMono f := strictMono_of_deriv_pos fun x => by
    rw [hd]
    exact A.factor_pos A.unstable_line _ _
  let u := StrictMono.orderIsoOfSurjective f hs (h.range_all t)
  let e := u.toHomeomorph
  have hpos (x : ℝ) : A.un t (D.point x) ≠ 0 := (A.factor_pos A.unstable_line _ _).ne'
  have hi (y : ℝ) : HasDerivAt e.symm (A.un t (D.point (e.symm y)))⁻¹ y :=
    e.toOpenPartialHomeomorph.hasDerivAt_symm (mem_univ _) (hpos _) (h.deriv_at t _)
  refine ⟨e,u.symm.strictMono,?_,fun x => rfl,hi⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y => (hi y).differentiableAt,?_⟩
  rw [funext (fun y => (hi y).deriv)]
  exact ((A.factor_continuous A.unstable_line t).comp (D.continuous.comp e.symm.continuous)).inv₀
    (fun y => hpos _)

end Flows.Anosov.Flow.LeafDistance
