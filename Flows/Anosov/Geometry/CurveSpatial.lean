module

public import Flows.Anosov.Geometry.CurveBounds
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Variation of integral curves with their initial point -/

@[expose] public section
noncomputable section
open Set Filter Metric
open scoped Topology
namespace Flows.Anosov.Charts.LocalFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T K η t s : ℝ} {U V : Set E} {f : E → E} {g : E → ℝ → E}
    {W : E → ℝ → E →L[ℝ] E} {x y : E}

/-- Family of short trajectories.
Use one convex region to control the vector field and its derivative along all curves. -/
structure Tube (f : E → E) (g : E → ℝ → E) (U V : Set E) (T K η : ℝ) : Prop where
  openU : IsOpen U
  convex : Convex ℝ V
  time : 0 < T
  bound : 0 ≤ K
  small : K*T ≤ 1/2
  exponent : 0 < η
  smooth : ∀ x ∈ V, ContDiffAt ℝ 1 f x
  speed : ∀ x ∈ V, ‖f x‖ ≤ K
  norm : ∀ x ∈ V, ‖fderiv ℝ f x‖ ≤ K
  holder : ∀ x ∈ V, ∀ y ∈ V, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ K * ‖x-y‖^η
  start : ∀ x ∈ U, g x 0 = x
  mem : ∀ x ∈ U, ∀ t ∈ Icc (-T) T, g x t ∈ V
  curve : ∀ x ∈ U, ∀ t ∈ Icc (-T) T,
    HasDerivWithinAt (g x) (f (g x t)) (Icc (-T) T) t

/-- Linearized family.
Solve the variational equation along each trajectory. -/
def Linearized (f : E → E) (g : E → ℝ → E) (U : Set E) (T : ℝ)
    (W : E → ℝ → E →L[ℝ] E) : Prop :=
  ∀ x ∈ U, W x 0 = ContinuousLinearMap.id ℝ E ∧ ∀ t ∈ Icc (-T) T,
    HasDerivWithinAt (W x) ((fderiv ℝ f (g x t)).comp (W x t)) (Icc (-T) T) t ∧
      ‖W x t‖ ≤ 2

/-- Lipschitz bound for the vector field.
Apply the mean value inequality on the common convex region. -/
theorem Tube.field (h : Tube f g U V T K η) (hx : x ∈ V) (hy : y ∈ V) :
    ‖f y-f x‖ ≤ K * ‖y-x‖ :=
  h.convex.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hz => (h.smooth _ hz).differentiableAt one_ne_zero) h.norm hx hy

/-- Existence of a linearized family.
Use continuity of the derivative along each trajectory. -/
theorem Tube.linearize [CompleteSpace E] (h : Tube f g U V T K η) :
    ∃ W, Linearized f g U T W := by
  classical
  have he (x) (hx : x ∈ U) := variational (A := fun t => fderiv ℝ f (g x t))
    h.time.le h.bound h.small
    (show ContinuousOn _ (Icc (-T) T) from fun t ht =>
      ((h.smooth _ (h.mem x hx t ht)).fderiv_right
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt.comp_continuousWithinAt
        (h.curve x hx t ht).continuousWithinAt)
    (fun t ht => h.norm _ (h.mem x hx t ht))
  choose W hw using he
  exact ⟨fun x => if hx : x ∈ U then W x hx else 0,fun x hx => by simpa [hx] using hw x hx⟩

/-- Separation of nearby trajectories.
Apply the short interval estimate to their difference. -/
theorem Tube.gap (h : Tube f g U V T K η) (hx : x ∈ U) (hy : y ∈ U)
    (ht : t ∈ Icc (-T) T) : ‖g y t-g x t‖ ≤ 2*‖y-x‖ := by
  have hh := short h.time.le h.bound (le_refl 0) h.small
    (fun s hs => (h.curve y hy s hs).sub (h.curve x hx s hs))
    (fun s hs => by rw [add_zero]; exact h.field (h.mem x hx s hs) (h.mem y hy s hs)) ht
  simpa [h.start x hx,h.start y hy] using hh

/-- Error in the linear approximation.
Control the remainder by the Hölder variation of the derivative of the field. -/
theorem Tube.error (h : Tube f g U V T K η) (hw : Linearized f g U T W)
    (hx : x ∈ U) (hy : y ∈ U) (ht : t ∈ Icc (-T) T) :
    ‖g y t-g x t-W x t (y-x)‖ ≤ (4*T*K*2^η)*‖y-x‖^η*‖y-x‖ := by
  let e (s : ℝ) := g y s-g x s-W x s (y-x)
  let d (s : ℝ) := f (g y s)-f (g x s)-fderiv ℝ f (g x s) (W x s (y-x))
  have he (s) (hs : s ∈ Icc (-T) T) : HasDerivWithinAt e (d s) (Icc (-T) T) s := by
    apply ((h.curve y hy s hs).sub (h.curve x hx s hs)).sub
    simpa only [map_zero,add_zero,ContinuousLinearMap.comp_apply] using ((hw x hx).2 s hs).1.clm_apply
      (hasDerivWithinAt_const s (Icc (-T) T) (y-x))
  have hK := h.bound
  have hd (s) (hs : s ∈ Icc (-T) T) :
      ‖d s‖ ≤ K * ‖e s‖ + K * (2*‖y-x‖)^η * (2*‖y-x‖) := by
    let D := fderiv ℝ f (g x s)
    have heq : d s = D (e s) + (f (g y s)-f (g x s)-D (g y s-g x s)) := by
      unfold d e
      simp only [map_sub]
      unfold D
      abel
    have hl := h.gap hx hy hs
    have h₀ := h.mem x hx s hs
    have h₁ := h.mem y hy s hs
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ((D.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.norm _ h₀) (norm_nonneg _))) ?_)
    exact (remainder h.convex hK h.exponent.le
      (fun z hz => (h.smooth z hz).differentiableAt one_ne_zero)
      (fun z hz => h.holder z hz _ h₀) h₀ h₁).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (norm_nonneg _) hl h.exponent.le) hK) hl (norm_nonneg _) (by positivity))
  have hz : e 0 = 0 := by simp [e,h.start x hx,h.start y hy,(hw x hx).1]
  apply (short h.time.le hK (by positivity :
    0 ≤ K * (2*‖y-x‖)^η * (2*‖y-x‖)) h.small he hd ht).trans
  rw [hz,norm_zero,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)]
  exact le_of_eq (by ring)

/-- Variation of the linearized family.
Subtract two variational equations at the same time. -/
theorem Tube.spatial (h : Tube f g U V T K η) (hw : Linearized f g U T W)
    (hx : x ∈ U) (hy : y ∈ U) (ht : t ∈ Icc (-T) T) :
    ‖W y t-W x t‖ ≤ (4*T*K*2^η)*‖y-x‖^η := by
  let D (x : E) (s : ℝ) := fderiv ℝ f (g x s)
  let d (s : ℝ) := (D y s).comp (W y s) - (D x s).comp (W x s)
  have hK := h.bound
  have hd (s) (hs : s ∈ Icc (-T) T) :
      ‖d s‖ ≤ K * ‖W y s-W x s‖ + K * (2*‖y-x‖)^η * 2 := by
    have e : d s = (D y s).comp (W y s - W x s) + (D y s-D x s).comp (W x s) := by
      ext v
      simp only [d,ContinuousLinearMap.comp_apply,sub_apply,add_apply,map_sub]
      abel
    have h₀ := h.mem y hy s hs
    have h₁ := h.mem x hx s hs
    have h₂ := (h.holder _ h₀ _ h₁).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (h.gap hx hy hs) h.exponent.le) hK)
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (((D y s).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (h.norm _ h₀) (norm_nonneg _)))
      (((D y s-D x s).opNorm_comp_le _).trans
        (mul_le_mul h₂ ((hw x hx).2 _ hs).2 (norm_nonneg _) (by positivity))))
  apply (short h.time.le hK (by positivity : 0 ≤ K * (2*‖y-x‖)^η * 2) h.small
    (fun s hs => ((hw y hy).2 s hs).1.sub ((hw x hx).2 s hs).1) hd ht).trans
  simp only [Pi.sub_apply,(hw x hx).1,(hw y hy).1,sub_self,norm_zero,
    Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg _)]
  exact le_of_eq (by ring)

end Flows.Anosov.Charts.LocalFlow
