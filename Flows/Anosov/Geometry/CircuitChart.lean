module

public import Flows.Anosov.Geometry.Annihilator
public import Flows.Anosov.Geometry.CircuitSides
public import Flows.Anosov.Geometry.StrongSide

/-! # Differential of the inverse flow box -/

@[expose] public section
noncomputable section
open Manifold Bundle Set Filter
open scoped ContDiff Topology
namespace Flows.Anosov.Flow.Adapted
open Circulation
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M} {b : Chart M}
  {u : ℝ × ℝ} {t : ℝ}

/-- Disk point in the target.
Replace the time coordinate by zero in the rectangular target. -/
theorem base (hb : A.Adapted b) (h : (u,t) ∈ b.target) : (u,0) ∈ b.target := by
  obtain ⟨_,_,_,_,_,hh,he⟩ := hb.1
  rw [he] at h ⊢
  exact ⟨h.1,neg_neg_of_pos hh,hh⟩

/-- Inverse chart differentiability.
Work in the open target of the chart. -/
theorem back (hb : A.Adapted b) {p : Coordinates} (h : p ∈ b.target) :
    MDifferentiableAt Iᶜ I₃ b.symm p :=
  (hb.2.2.1.mdifferentiableOn one_ne_zero).mdifferentiableAt (b.open_target.mem_nhds h)

/-- Differential at fixed height.
Differentiate the inverse chart on a horizontal slice. -/
theorem face (hb : A.Adapted b) (h : (u,t) ∈ b.target) (v : ℝ × ℝ) :
    mfderiv I₂ I₃ (fun a => b.symm (a,t)) u v =
      mfderiv Iᶜ I₃ b.symm (u,t) (v,0) := by
  have hf := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) t u)
  have e := mfderiv_comp_apply u (hb.back h)
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt) v
  rw [mfderiv_eq_fderiv,hf.fderiv] at e
  exact e

/-- Differentiability of the disk.
Set the time coordinate to zero. -/
theorem zero_diff (hb : A.Adapted b) (h : (u,(0:ℝ)) ∈ b.target) :
    MDifferentiableAt I₂ I₃ (disk b) u := by
  have hf := (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) u)
  exact (hb.back h).comp u (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt)

/-- Transport of horizontal vectors.
At fixed time differentiate the flow applied to the disk. -/
theorem horizontal (hb : A.Adapted b) (h : (u,t) ∈ b.target) (v : ℝ × ℝ) :
    mfderiv Iᶜ I₃ b.symm (u,t) (v,0) =
      mfderiv I₃ I₃ (A.act t) (disk b u) (mfderiv I₂ I₃ (disk b) u v) := by
  have he : (fun a => b.symm (a,t)) =ᶠ[𝓝 u] A.act t ∘ disk b := by
    filter_upwards [(continuous_id.prodMk (continuous_const (y := t))).continuousAt
      (b.open_target.mem_nhds h)] with a ha
    exact hb.2.2.2.1 a t ha
  refine (hb.face h v).symm.trans (Eq.trans ?_ (mfderiv_comp_apply u
    ((A.spatial t).mdifferentiable (by decide) _) (hb.zero_diff (hb.base h)) v))
  rw [he.mfderiv_eq]
  rfl

/-- Transport of a vertical vector.
Use the integral curve equation to identify the generator. -/
theorem vertical (hb : A.Adapted b) (h : (u,t) ∈ b.target) :
    mfderiv Iᶜ I₃ b.symm (u,t) (0,1) = A.X (b.symm (u,t)) := by
  have he : b.symm ∘ (fun s => (u,s)) =ᶠ[𝓝 t] fun s => A.act s (disk b u) := by
    filter_upwards [((continuous_const (y := u)).prodMk continuous_id).continuousAt
      (b.open_target.mem_nhds h)] with s hs
    exact hb.2.2.2.1 u s hs
  have hf := (hasFDerivAt_const (𝕜 := ℝ) u t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
  change HasFDerivAt (Prod.mk u) _ t at hf
  have e := mfderiv_comp_apply t (hb.back h)
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt) 1
  rw [mfderiv_eq_fderiv,hf.fderiv] at e
  refine e.symm.trans ?_
  change b.symm ∘ Prod.mk u =ᶠ[𝓝 t] _ at he
  rw [he.mfderiv_eq,(A.trajectories (disk b u) t).mfderiv]
  change (1:ℝ) • A.X (A.act t (disk b u)) = A.X (b.symm (u,t))
  rw [one_smul,← show b.symm (u,t) = A.act t (disk b u) from hb.2.2.2.1 u t h]

/-- Total differential of the inverse chart.
Split the input into the disk and time components. -/
theorem differential (hb : A.Adapted b) (h : (u,t) ∈ b.target) (v : ℝ × ℝ) (r : ℝ) :
    mfderiv Iᶜ I₃ b.symm (u,t) (v,r) =
      tangentSpaceCast I₃ (A.act t (disk b u)) (b.symm (u,t))
        (mfderiv I₃ I₃ (A.act t) (disk b u) (mfderiv I₂ I₃ (disk b) u v)) +
        r • A.X (b.symm (u,t)) := by
  rw [← hb.horizontal h v,← hb.vertical h]
  let F : Coordinates →L[ℝ] TangentSpace I₃ (b.symm (u,t)) := mfderiv Iᶜ I₃ b.symm (u,t)
  change F (v,r) = F (v,0) + r • F (0,1)
  rw [← map_smul,← map_add]
  simp


end Flows.Anosov.Flow.Adapted
