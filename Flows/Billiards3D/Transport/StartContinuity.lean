import Flows.Billiards3D.Transport.StartExchange

/-! # The angular and time terms on the initial disk -/

open Billiard3D MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}




local notation "I" => Icc (0:ℝ) 1
variable {D : Set E2} {R : Set ℝ} {m : E2 → ℝ} {f b : E2 → ℝ → ℝ → ℝ}


local notation "Y" => (E2 × ℝ) × ℝ

/-- Continuity of the initial state on the supported variables. -/
theorem start_cont (hg : ContinuousOn g D) (ht : ContinuousOn τ D) :
    ContinuousOn (fun x : Y => start F τ g z a x.1.1 x.1.2 x.2) ((D ×ˢ I) ×ˢ R) := by
  have hm : MapsTo (fun x : Y => x.1.1) ((D ×ˢ I) ×ˢ R) D := fun _ hx => hx.1.1
  have h₁ := hg.comp (continuous_fst.comp continuous_fst).continuousOn hm
  have h₂ := ht.comp (continuous_fst.comp continuous_fst).continuousOn hm
  simp only [Function.comp_def] at h₁ h₂
  unfold start Plane.Q velocity time lift altitude slope
  fun_prop

/-- Continuity of the velocity variation. -/
theorem vertical_cont (hg : ContinuousOn g D) (hb : ∀ u ∈ D, ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) :
    ContinuousOn (fun x : Y => vertical F g a x.1.2 x.1.1) ((D ×ˢ I) ×ˢ R) := by
  have hm : MapsTo (fun x : Y => x.1.1) ((D ×ˢ I) ×ˢ R) D := fun _ hx => hx.1.1
  have h₁ := hg.comp (continuous_fst.comp continuous_fst).continuousOn hm
  simp only [Function.comp_def] at h₁
  have h₂ : ContinuousOn (fun x : Y => slope g (x.1.2 • a) x.1.1) ((D ×ˢ I) ×ˢ R) := by
    unfold slope
    fun_prop
  have h₃ : ContinuousOn (fderiv ℝ altitude) region := fun _ h =>
    ((smooth_altitude h).fderiv_right (show (0:WithTop ℕ∞)+1 ≤ (∞ : WithTop ℕ∞) by simp)).continuousAt.continuousWithinAt
  have h₄ := h₃.comp h₂ (fun _ hx => tilt_inside (hb _ hx.1.1) ha hx.1.2)
  exact continuousOn_const.add ((h₄.clm_apply continuousOn_const).smul continuousOn_const)

/-- Continuity of both integrands. -/
theorem start_box (hg : ContinuousOn g D) (ht : ContinuousOn τ D)
    (hb : ∀ u ∈ D, ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) (hh : ContDiff ℝ 1 H) (hk : ContDiff ℝ 1 κ) :
    OnBox D R (fun u l s => κ s * angularTest H (start F τ g z a u l s) (vertical F g a l u)) ∧
    OnBox D R (fun u l s => (-⟪a,u-z⟫ * deriv κ s) * H (start F τ g z a u l s)) := by
  have h := start_cont (F := F) (a := a) (z := z) (R := R) hg ht
  have hv := vertical_cont (F := F) (R := R) hg hb ha
  exact ⟨(hk.continuous.comp continuous_snd).continuousOn.mul
    (((hh.continuous_fderiv one_ne_zero).comp_continuousOn h).clm_apply
      ((continuousOn_const.prodMk hv).prodMk continuousOn_const)),
    ((show Continuous (fun x : Y => -⟪a,x.1.1-z⟫) by fun_prop).continuousOn.mul
      ((hk.continuous_deriv le_rfl).comp continuous_snd).continuousOn).mul
      (hh.continuous.comp_continuousOn h)⟩

end Flows.Billiards3D.Front.Rotation
