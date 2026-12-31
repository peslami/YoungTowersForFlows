import Flows.Billiards3D.Transport.PartsReadout

/-! # Coordinates of a tangential variation at the initial plane -/

open Billiard3D MeasureTheory Set Metric
open scoped RealInnerProductSpace
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transverse
open Angular

/-- Recovery at common time.
The plane displacement includes the change in arrival time. -/
theorem along_displacement (F : Plane) {s : E2} (hs : s ∈ region) {y : E3}
    (hy : ⟪y,lift F s⟫ = 0) :
    F.E (along F s y) - ⟪s,along F s y⟫ • lift F s = y := by
  have he := split F hs y
  have h : ⟪F.E (along F s y), lift F s⟫ = ⟪s,along F s y⟫ := by
    rw [lift,inner_add_right,real_inner_smul_right,F.perp,F.E.inner_map_map,
      real_inner_comm,mul_zero,add_zero]
  have hz := congrArg (fun w => ⟪w,lift F s⟫) he
  rw [hy,inner_add_left,h,real_inner_smul_left,real_inner_self_eq_norm_sq,
    (unit F hs).1,one_pow,mul_one] at hz
  rw [sub_eq_add_neg,← neg_smul,show -⟪s,along F s y⟫ = ⟪F.N,y⟫*(altitude s)⁻¹ by linarith]
  exact he.symm

/-- Uniform oblique projection on the initial plane. -/
theorem along_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Plane) (g : E2 → E2) (a u : E2) (L : ℝ),
      slope g a u ∈ region → DifferentiableAt ℝ g u → ‖fderiv ℝ g u‖ ≤ L →
      let R := fun v => along F (slope g a v)
      DifferentiableAt ℝ R u ∧ ‖R u‖ ≤ C ∧ ‖fderiv ℝ R u‖ ≤ C*L := by
  let S := closedBall (0:E3 →L[ℝ] E2) 1 ×ˢ closedBall (0:E3) 1 ×ˢ region
  let f := fun x : (E3 →L[ℝ] E2) × E3 × E2 =>
    x.1 - (innerSL ℝ x.2.1).smulRight ((altitude x.2.2)⁻¹ • x.2.2)
  have hs : IsCompact S := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hd : ∀ x ∈ S, ContDiffAt ℝ 1 f x := by
    intro x hx
    have hv : ContDiffAt ℝ 1 (fun y : (E3 →L[ℝ] E2) × E3 × E2 => altitude y.2.2) x :=
      (smooth_altitude hx.2.2).of_le (by simp) |>.comp x
        (f := fun y : (E3 →L[ℝ] E2) × E3 × E2 => y.2.2) contDiffAt_snd.snd
    have hn : ContDiffAt ℝ 1 (fun y : (E3 →L[ℝ] E2) × E3 × E2 => innerSL ℝ y.2.1) x :=
      (innerSL ℝ).contDiff.contDiffAt.comp x contDiffAt_snd.fst
    exact contDiffAt_fst.sub
      (hn.smulRight ((hv.inv (alt_pos hx.2.2).ne').smul contDiffAt_snd.snd))
  obtain ⟨C,hc,h⟩ := Reflection.compact_bound hs hd
  refine ⟨C,hc,?_⟩
  intro F g a u L hu hg hL
  let X := fun v => (dir F,F.N,slope g a v)
  have hx : X u ∈ S := by
    refine ⟨?_,?_,hu⟩
    · change dir F ∈ closedBall _ _
      rw [mem_closedBall,dist_zero_right,dir,ContinuousLinearMap.adjoint.norm_map]
      exact F.E.norm_toContinuousLinearMap_le
    · simpa [X] using F.unit.le
  have h₁ := (same_hessian hg a).differentiableAt
  have h₂ : ‖fderiv ℝ (slope g a) u‖ ≤ L := by rw [(same_hessian hg a).fderiv]; exact hL
  have hX : DifferentiableAt ℝ X u :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk h₁)
  have hX' : ‖fderiv ℝ X u‖ ≤ L := by
    have h₀ := (norm_nonneg _).trans hL
    exact Chart.pair_bound (f := fun _ => dir F) (differentiableAt_const _)
      ((differentiableAt_const _).prodMk h₁) (by simpa using h₀)
      (Chart.pair_bound (f := fun _ => F.N) (differentiableAt_const _) h₁ (by simpa using h₀) h₂)
  have hd' := (hd _ hx).differentiableAt one_ne_zero
  refine ⟨hd'.comp u hX,(h _ hx).1,?_⟩
  change ‖fderiv ℝ (f ∘ X) u‖ ≤ _
  rw [fderiv_comp _ hd' hX]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (h _ hx).2 hX' (norm_nonneg _) hc)

end Flows.Billiards3D.Front.Rotation.Transverse
