import Flows.Billiards3D.Transport.EndLocalOrbitFrames
import Flows.Billiards3D.Transport.EndLocalAngular

/-! # Regularity of the transported test on the support of the tangent flux -/

open Billiard3D Billiard3D.Table MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Transport.Disk
open Guard Angular Smoothing
local notation "Label" => E2 × ℝ
local notation "J" => (E3 × E3) × ℝ
local notation "X" => E3 × E3
variable {D : Disk} {k : ℕ} {p : Label} {s ε : ℝ} {H G : J → ℝ}

open History
variable {b L : ℝ} {u : E2}

/-- Horizontal closure on a fixed slice. -/
theorem slice_closure {f : E2 → E2} {m : E2 → ℝ} {S : Set E2} {U : Set Label}
    (hm : tsupport m ⊆ S) (hu : u ∈ tsupport f)
    (h : ∀ v, f v ≠ 0 → m v ≠ 0 ∧ (v,b) ∈ U) : u ∈ S ∧ (u,b) ∈ closure U := by
  refine ⟨hm (closure_mono (show Function.support f ⊆ Function.support m from
    fun v hv => (h v hv).1) hu),?_⟩
  have hc : Continuous (fun v : E2 => (v,b)) := continuous_id.prodMk continuous_const
  exact hc.continuousAt.continuousWithinAt.mem_closure hu (fun v hv => (h v hv).2)

/-- Nonzero tangent flux. -/
theorem active_flux (hm : tsupport D.m ⊆ ball D.z D.δ)
    (hl : b ∈ Ioo (0:ℝ) 1) (htilt : ‖b • D.a‖ < D.e)
    (v : E2) (hv : D.Y k (v,b) ≠ 0) :
    D.m v ≠ 0 ∧ (v,b) ∈ retained D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ (k+1) := by
  have hn : D.weight (k+1) (v,b) ≠ 0 := by
    intro h
    apply hv
    rw [Y,ite_eq_left hl,h,zero_smul]
  have hvm : D.m v ≠ 0 := by
    intro hz
    apply hn
    unfold weight
    rw [hz,mul_zero,zero_mul]
  refine ⟨hvm,hm (subset_closure (show v ∈ Function.support D.m from hvm)),htilt,?_⟩
  intro i hi
  exact weight_prefix hn i hi

/-- Support at an interior tilt. -/
theorem active_support (he : 0 < D.e) (hb : ‖D.a‖ ≤ D.e)
    (hm : tsupport D.m ⊆ ball D.z D.δ)
    (hl : b ∈ Ioo (0:ℝ) 1) (hu : u ∈ tsupport (fun v => D.Y k (v,b))) :
    u ∈ ball D.z D.δ ∧ ‖b • D.a‖ < D.e ∧
      (u,b) ∈ closure (retained D.T D.P D.F D.τ D.g D.z D.a D.δ D.e D.θ (k+1)) := by
  have htilt : ‖b • D.a‖ < D.e := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl.1]
    exact (mul_le_mul_of_nonneg_left hb hl.1.le).trans_lt (mul_lt_of_lt_one_left he hl.2)
  obtain ⟨h₁,h₂⟩ := slice_closure hm hu (active_flux hm hl htilt)
  exact ⟨h₁,htilt,h₂⟩

/-- A test at the next section.
At a fixed tilt we differentiate on the support of the tangent flux,
including limit points where a cutoff vanishes. -/
theorem smooth_label_test (ha : D.T.Adm D.P) (hd : 0 < D.δ) (he : 0 < D.e)
    (hw : D.θ ∈ Ioo (0:ℝ) 1) (h₀ : width D.δ D.e D.θ 0 ≤ min (1/2) (D.P.κ^2))
    (hε : 0 < ε) (hgeo : OrbitMargin D.T D.P D.F D.τ D.g D.z D.δ D.e ε)
    (hb : ‖D.a‖ ≤ D.e)
    (hs : Regular (ball D.z D.δ) D.τ D.g L) (hm : tsupport D.m ⊆ ball D.z D.δ)
    (hh : ContDiff ℝ 1 H) (s : ℝ) {b : ℝ} (hl : b ∈ Ioo (0:ℝ) 1) {u : E2}
    (hu : u ∈ tsupport (fun v => D.Y k (v,b))) :
    ContDiffAt ℝ 1 (fun v => H (D.label (k+1) (v,b) s)) u := by
  obtain ⟨hx,hy,hz⟩ := active_support he hb hm hl hu
  have h := (History.smooth ha hd he hw h₀ hε hgeo hs hz hx hy).1
  have hc : ContDiffAt ℝ 1 (fun v : E2 => (v,b)) u := by fun_prop
  have hv := (h.comp u hc).add (contDiffAt_const (c := (((0,0),s) : J)))
  refine (hh.contDiffAt.comp u hv).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with v hmem
  exact congrArg H (label_eq (p := (v,b)) hmem hl (k+1) s)

end Flows.Billiards3D.Front.Rotation.Transport.Disk
