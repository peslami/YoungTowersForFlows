module

public import Flows.Anosov.Visits.PassageSmoothVolume

/-! # Reference volume on an oriented manifold -/

@[expose] public section
open Set Filter Manifold Bundle
open scoped Topology ContDiff BigOperators
noncomputable section
namespace Flows.Anosov.Passage
open Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

open SmoothVolume
/-- Smooth reference form.
Construct one form with twice differentiable densities and Lipschitz divergence. -/
theorem preferred_reference (ho : A.Oriented) :
    ∃ (V : Volume M) (h : Reference A V), SmoothVolume.Smooth V ∧
      (∀ b : Chart M, Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target) ∧
      (∀ p, DifferentiableAt ℝ (fun t => Real.log (h.jac t p)) 0) ∧
      ∃ B : ℝ, Framework.HolderControl (Visits.divergence h) 1 B := by
  let := A.smooth
  let := A.compact
  obtain ⟨U,s,hU,h⟩ := ho
  obtain ⟨w,F,hw,hc⟩ := bumps U (fun p => (hU p).1.mem_nhds (hU p).2.1)
  have hj (p z) (hz : z ∈ U p) : 0 < s z * s p * Orientation.jac z p z := by
    rw [Orientation.jac_formula]
    exact h z p z (hU z).2.1 hz
  have hr : Reference A (form F s w) := by
    refine ⟨form_ne (fun p => (hU p).2.2.1) hj hw hc,?_⟩
    intro g v x hg hv
    simp only [form_eval]
    unfold ContinuousAt
    exact tendsto_finsetSum F (fun p _ => (summand_continuous p (s p) (w p) g v x hg hv).tendsto)
  have hd : ∀ b : Chart M, Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity (form F s w) b) b.target :=
    fun _ hb => density_regular hr hb
  exact ⟨_,hr,form_smooth F s w,hd,Visits.divergence_holder hr hd⟩

/-- Existence of the reference volume.
Keep the density bounds in every smooth chart. -/
theorem smooth_reference (ho : A.Oriented) :
    ∃ V : Volume M, Reference A V ∧ ∀ b : Chart M, Normal.Smooth b →
      ContDiffOn ℝ 2 (chartDensity V b) b.target := by
  obtain ⟨V,h,_,hd,_⟩ := preferred_reference ho
  exact ⟨V,h,hd⟩

/-- Regular reference volume.
Retain the Jacobian derivative and the uniform divergence estimate. -/
theorem regular_reference (ho : A.Oriented) :
    ∃ (V : Volume M) (h : Reference A V),
      (∀ b : Chart M, Normal.Smooth b → ContDiffOn ℝ 2 (chartDensity V b) b.target) ∧
      (∀ p, DifferentiableAt ℝ (fun t => Real.log (h.jac t p)) 0) ∧
      ∃ B : ℝ, Framework.HolderControl (Visits.divergence h) 1 B := by
  obtain ⟨V,h,hd⟩ := smooth_reference ho
  exact ⟨V,h,hd,Visits.divergence_holder h hd⟩

end Flows.Anosov.Passage
