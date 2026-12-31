import Flows.Billiards3D.Transport.TransportAngle
import Flows.Billiards3D.Transport.SmoothExact

/-! # Realization of the section cutoff and its derivatives -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric Flows.Framework
open scoped RealInnerProductSpace ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport
open Guard
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {T : Table} {P : Params} {x : X} {σ r t : ℝ} {initial : Bool}
    {K : Set J} {a : J} {n : E3}

/-- Derivative over an incoming plane or a shifted section. -/
def cutJet (T : Table) (P : Params) (initial : Bool) (σ : ℝ) (x : X) (w : E3) :=
  if initial then verticalTest (globalCut T P σ) x w
  else cutAngle T P σ P.sf (T.nrm (previous P x).1) x w

namespace Wall

/-- Local continuation of the cutoff. -/
def guardTest (W : Wall) (T : Table) (P : Params) (σ r : ℝ) : J → ℝ :=
  globalCut T P σ ∘ W.shift r ∘ Prod.fst

variable {W : Wall}

/-- Local continuation near a transverse point. -/
theorem guard_smooth (ha : T.Adm P) (hs : σ ∈ Ioc (0:ℝ) (1/2)) (hp : ‖a.1.2‖ = 1)
    (h : W.D (foot r a.1) = 0) (hn : ⟪a.1.2,W.N (foot r a.1)⟫ ≠ 0) :
    ContDiffAt ℝ 1 (W.guardTest T P σ r) a := by
  have hc : ContDiffAt ℝ 1 (globalCut T P σ) (W.shift r a.1) := by
    rw [shift_eq h]
    exact (global_smooth ha hp hs).of_le (by simp)
  exact hc.comp a ((shift_smooth hn).comp a contDiffAt_fst)

/-- The derivative of the local continuation. -/
theorem guard_matches (ha : T.Adm P) (hs : σ ∈ Ioc (0:ℝ) (1/2)) (hp : ‖a.1.2‖ = 1)
    (h : W.D (foot r a.1) = 0) (hn : ⟪a.1.2,W.N (foot r a.1)⟫ ≠ 0) :
    Smoothing.Matches (fun y => globalCut T P σ y.1)
      (fun y => cutAngle T P σ r (W.N (foot r y.1)) y.1) (W.guardTest T P σ r) a := by
  have hc : DifferentiableAt ℝ (globalCut T P σ) (W.shift r a.1) := by
    rw [shift_eq h]
    exact (global_smooth ha hp hs).differentiableAt (by simp)
  have hd := (shift_smooth hn).differentiableAt (by simp)
  have hv (v : J) : fderiv ℝ (W.guardTest T P σ r) a v =
      fderiv ℝ (globalCut T P σ) a.1 (fderiv ℝ (W.shift r) a.1 v.1) := by
    rw [guardTest,fderiv_comp a hc (hd.comp a differentiableAt_fst),
      fderiv_comp a hd differentiableAt_fst]
    simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,shift_eq h]
    rw [fderiv_fst]
    rfl
  refine ⟨by simp [guardTest,shift_eq h],?_,fun w _ => ?_⟩
  · rw [Smoothing.FlatAt,hv,shift_flat h hn,map_zero]
  rw [angularTest,hv,shift_deriv h hn]
  simp [cutAngle,advance,foot,inner_neg_left,real_inner_smul_left]

end Wall
end Flows.Billiards3D.Front.Rotation.Transport
