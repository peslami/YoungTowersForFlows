import Flows.Billiards3D.Transport.StartParts

/-! # Integrating the tilt derivative at a fixed plane foot -/

open Billiard3D MeasureTheory Set Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation

local notation "J" => (E3 × E3) × ℝ
variable {F : Plane} {a z u : E2} {l s : ℝ} {τ : E2 → ℝ} {g : E2 → E2}
  {H : J → ℝ} {κ : ℝ → ℝ}



/-- Full tilt derivative. -/
def tiltTest (F : Plane) (τ : E2 → ℝ) (g : E2 → E2) (z a u : E2) (H : J → ℝ)
    (l s : ℝ) :=
  angularTest H (start F τ g z a u l s) (vertical F g a l u) +
    ⟪a,u-z⟫ * clockTest H (start F τ g z a u l s)

/-- The full tilt path stays in the regular disk. -/
theorem tilt_inside (hg : ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) (hl : l ∈ Icc (0:ℝ) 1) :
    slope g (l • a) u ∈ region := by
  apply inside hg
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hl.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hl.2).trans ha

/-- Continuity in tilt and offset. -/
theorem tilt_cont (hg : ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) (hh : ContDiff ℝ 1 H) :
    ContinuousOn (Function.uncurry (tiltTest F τ g z a u H)) (Icc (0:ℝ) 1 ×ˢ univ) := by
  have hs : Continuous (Function.uncurry (start F τ g z a u)) := by
    unfold Function.uncurry start velocity lift altitude slope time
    fun_prop
  intro x hx
  have hv : ContinuousAt (fun y : ℝ × ℝ => vertical F g a y.1 u) x := by
    have hd := ((smooth_altitude (tilt_inside hg ha hx.1)).fderiv_right
      (show (0:WithTop ℕ∞)+1 ≤ ∞ by simp)).continuousAt
    have he : Continuous (fun y : ℝ × ℝ => slope g (y.1 • a) u) := by unfold slope; fun_prop
    have hn := hd.comp_of_eq (he.continuousAt (x := x)) rfl
    have hp := hn.clm_apply (continuousAt_const (y := a))
    exact (continuousAt_const (y := F.E a)).add (hp.smul (continuousAt_const (y := F.N)))
  have hd := ((hh.continuous_fderiv one_ne_zero).comp hs).continuousAt (x := x)
  exact ((hd.clm_apply ((continuousAt_const.prodMk_nhds hv).prodMk_nhds continuousAt_const)).add
    (continuousAt_const.mul (hd.clm_apply continuousAt_const))).continuousWithinAt

/-- Endpoint difference at fixed offset. -/
theorem tilt_difference (hg : ‖g u‖ ≤ 1/2) (ha : ‖a‖ ≤ 1/4) (hh : ContDiff ℝ 1 H) (s : ℝ) :
    (∫ l in Icc (0:ℝ) 1, tiltTest F τ g z a u H l s) =
      H (start F τ g z a u 1 s) - H (start F τ g z a u 0 s) := by
  have h : ContinuousOn (fun l => tiltTest F τ g z a u H l s) (Icc (0:ℝ) 1) :=
    by
      have hm : MapsTo (fun l : ℝ => (l,s)) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1 ×ˢ univ) := fun _ hx => ⟨hx,mem_univ _⟩
      have H := (tilt_cont (F := F) (τ := τ) (z := z) hg ha hh).comp
        (show Continuous (fun l : ℝ => (l,s)) by fun_prop).continuousOn hm
      exact H
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun l => H (start F τ g z a u l s))
    (fun _ h => test_deriv (tilt_inside hg ha (by rwa [uIcc_of_le zero_le_one] at h)) hh)
    (h.intervalIntegrable_of_Icc zero_le_one)

end Flows.Billiards3D.Front.Rotation
