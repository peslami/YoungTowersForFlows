import Flows.Billiards3D.Transport.GuardShift
import Flows.Billiards3D.Transport.PartsImpact

/-! # Velocity derivatives at a fixed section point -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

variable {R d e θ C : ℝ} {q p : ℝ → E3} {v : ℝ → ℝ} {dq dp : E3} {dv u M L : ℝ}

open Rotation

/-- A unit-speed velocity field with prescribed transverse derivative. -/
theorem unit_curve {p w : E3} (hp : ‖p‖ = 1) (hw : ⟪w,p⟫ = 0) :
    ∃ V : ℝ → E3, V 0 = p ∧ (∀ t, ‖V t‖ = 1) ∧ HasDerivAt V w 0 := by
  let f := fun t : ℝ => 1+t^2*‖w‖^2
  have hf (t) : 0 < f t := by unfold f; positivity
  refine ⟨fun t => (Real.sqrt (f t))⁻¹ • (p+t • w),by simp [f],fun t => ?_,?_⟩
  · have he : ‖p+t • w‖^2 = f t := by
      rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm,hw,hp,norm_smul,
        Real.norm_eq_abs,mul_pow,sq_abs]
      unfold f
      ring
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (Real.sqrt_pos_of_pos (hf t))),
      ← Real.sqrt_sq (norm_nonneg (p+t • w)),he,inv_mul_cancel₀ (Real.sqrt_pos_of_pos (hf t)).ne']
  have h : HasDerivAt f 0 0 := by
    simpa [f] using ((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖w‖^2)).const_add 1)
  have h₁ := (h.sqrt (hf 0).ne').inv (Real.sqrt_pos_of_pos (hf 0)).ne'
  have h₂ := ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p
  simpa [f,-smul_add] using! h₁.smul h₂

/-- Uniform vertical derivative of the cutoff at fixed position. -/
theorem vertical (hT : T.Adm P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {x : Phase} {w : E3} {σ : ℝ}, ‖x.2‖ = 1 → ⟪w,x.2⟫ = 0 →
      σ ∈ Ioc (0:ℝ) (1/2) → |verticalTest (globalCut T P σ) x w| ≤ C*‖w‖/σ := by
  obtain ⟨C,hc,h⟩ := global_deriv hT (le_refl (0:ℝ))
  refine ⟨C,hc,?_⟩
  intro x w σ hp hw hs
  obtain ⟨V,hv,hn,hd⟩ := unit_curve hp hw
  have hq := hasDerivAt_const (0:ℝ) x.1
  have ht := hasDerivAt_const (0:ℝ) (0:ℝ)
  have hb := (h hs hn hq hd ht (by simp) (le_refl ‖w‖)
    (by simp [div_nonneg (norm_nonneg w) hs.1.le]) (by simp)).2
  simp only [flow0,zero_smul,add_zero] at hb
  have hg := (global_smooth hT hp hs).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ (globalCut T P σ) (x.1,V 0) := by rw [hv]; exact hg
  have he := (hh.hasFDerivAt.comp_hasDerivAt 0 (hq.prodMk hd)).deriv
  rw [hv] at he
  unfold verticalTest
  rw [← he]
  exact hb

end Flows.Billiards3D.Front.Guard
