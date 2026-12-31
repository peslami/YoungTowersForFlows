import Flows.Billiards3D.FluxCharts.PencilCoordinates

/-! # C¹ extension along the incident branch, in either time direction -/
open Billiard3D Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Polygon.Pencil
local notation "X" => E3 × E3
variable {x v : X} {n p q y : E3} {r t l : ℝ}

variable {c : E3} {w : Walls}

/-- The algebraic extension from the positive-discriminant region uses
the same formulas as shot_smooth, with an arbitrary strict incident Hit. -/
theorem advance_smooth (h : Hit c r x) (hr : 0 < r) (hs : ⟪x.2,h.normal⟫ < 0) :
    ContDiffAt ℝ 1 (advance (c,r)) x := by
  obtain ⟨hD,hp⟩ := h.colDisc_pos hr hs
  have h₁ : ContDiffAt ℝ 1 (fun y : E3 × E3 => y.1-c) x := contDiffAt_fst.sub contDiffAt_const
  have h₂ : ContDiffAt ℝ 1 (fun y : E3 × E3 => y.2) x := contDiffAt_snd
  have h₃ : ContDiffAt ℝ 1 (colDisc c r) x :=
    ((h₁.inner ℝ h₂).pow 2).sub ((h₂.norm_sq ℝ).mul ((h₁.norm_sq ℝ).sub contDiffAt_const))
  have h₄ : ContDiffAt ℝ 1 (colTime c r) x :=
    ((h₁.inner ℝ h₂).neg.sub (h₃.sqrt hD.ne')).div (h₂.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  have hq : ContDiffAt ℝ 1 (colPoint c r) x := contDiffAt_fst.add (h₄.smul h₂)
  have hn : ContDiffAt ℝ 1 (colNormal c r) x :=
    (contDiffAt_const (c := r⁻¹)).smul (hq.sub (contDiffAt_const (c := c)))
  have hv : ContDiffAt ℝ 1 (colVel c r) x :=
    h₂.sub ((contDiffAt_const.mul (h₂.inner ℝ hn)).smul hn)
  exact hq.prodMk hv

theorem Regular.smooth (h : Regular l w x) : ContDiffAt ℝ 1 (route w) x := by
  induction h with
  | nil => exact contDiffAt_id
  | step h hr hi _ _ ih => exact ih.comp _ (advance_smooth h hr hi)

theorem Regular.smooth_test (h : Regular l w x) (c : E3) (r : ℝ) :
    ContDiffAt ℝ 1 (tanH c r ∘ route w) x := by
  have h₁ := h.smooth.fst.sub (contDiffAt_const (c := c))
  have h₂ := h.smooth.snd
  exact ((h₁.sub ((h₁.inner ℝ h₂).smul h₂)).norm_sq ℝ).sub contDiffAt_const

def initial (a : E3) (ρ : ℝ) (b : Bool) (x : X) := (a+ρ • x.1,sign b x.1 x.2)

theorem initial_smooth (a : E3) (ρ : ℝ) (b : Bool) : ContDiff ℝ 1 (initial a ρ b) := by
  have h : ContDiff ℝ 1 (fun x : X => a+ρ • x.1) := by fun_prop
  cases b
  · exact h.prodMk contDiff_snd
  · have hv : ContDiff ℝ 1 (fun x : X => x.2) := contDiff_snd
    exact h.prodMk (hv.sub ((contDiff_const.mul (hv.inner ℝ contDiff_fst)).smul contDiff_fst)).neg

theorem initial_deriv (a : E3) (ρ : ℝ) (b : Bool) (n p y : E3) :
    fderiv ℝ (initial a ρ b) (n,p) (0,y) = (0,sign b n y) := by
  let g (z : E3) := (n,z)
  have hg : HasFDerivAt g ((0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3)) p :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hh : HasFDerivAt (initial a ρ b ∘ g)
      ((0 : E3 →L[ℝ] E3).prod (sign b n).toContinuousLinearMap) p :=
    (hasFDerivAt_const (𝕜 := ℝ) (a+ρ • n) p).prodMk (sign b n).toContinuousLinearMap.hasFDerivAt
  have hd := (initial_smooth a ρ b).differentiable one_ne_zero (g p)
  exact DFunLike.congr_fun ((hd.hasFDerivAt.comp p hg).unique hh) y

end Flows.Billiards3D.Section.Polygon.Pencil
end
