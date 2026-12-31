module

public import Flows.Anosov.Equilibrium.AppendixCenterLines
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # Local comparison of curves tangent to the unstable line -/

@[expose] public section
open Set Manifold Filter Metric
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ σ : ℝ → M} {x : ℝ} {b : Chart M}

omit [MetricSpace M] [ChartedSpace Space M] in
/-- Matching scalar velocities.
Equality of derivatives on a neighborhood gives equality of germs at a common point. -/
theorem same_derivatives {f g : ℝ → ℝ} (he : f x = g x)
    (h : ∀ᶠ z in 𝓝 x, ∃ d, HasDerivAt f d z ∧ HasDerivAt g d z) :
    f =ᶠ[𝓝 x] g := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  have hd (z) (hz : z ∈ ball x r) : HasDerivAt (f-g) 0 z := by
    obtain ⟨d,hf,hg⟩ := hb hz
    simpa only [sub_self] using hf.sub hg
  filter_upwards [ball_mem_nhds x hr] with z hz
  have hf := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball x r).isPreconnected
    (fun _ h' => (hd _ h').differentiableAt.differentiableWithinAt)
    (fun _ h' => (hd _ h').deriv) hz (mem_ball_self hr)
  simpa only [Pi.sub_apply,he,sub_self,sub_eq_zero] using hf

/-- Unstable curve germ.
No orientation or speed is imposed on this local parametrization. -/
def UnstableGerm (A : Flow M) (γ : ℝ → M) (x : ℝ) :=
  ∀ᶠ z in 𝓝 x, ContMDiffAt I₁ I₃ 1 γ z ∧ curveVelocity γ z ∈ A.unstable (γ z)

/-- Germ determined by the horizontal label.
The second label is constant. The adapted one-form then determines the derivative
of the height from the horizontal label and its derivative. -/
theorem Adapted.same_label (hb : A.Adapted b) (hp : γ x ∈ b.source)
    (h : A.UnstableGerm γ x) (g : A.UnstableGerm σ x) (he : γ x = σ x)
    (hl : (fun z => (b (γ z)).1.1) =ᶠ[𝓝 x] (fun z => (b (σ z)).1.1)) :
    γ =ᶠ[𝓝 x] σ := by
  have hi := h.self_of_nhds.1.continuousAt (b.open_source.mem_nhds hp)
  have hj := g.self_of_nhds.1.continuousAt (b.open_source.mem_nhds (show σ x ∈ b.source by rwa [← he]))
  have hy : (fun z => (b (γ z)).1.2) =ᶠ[𝓝 x] (fun z => (b (σ z)).1.2) := by
    apply same_derivatives (by simp [he])
    filter_upwards [h,g,hi,hj] with z hz hw hi' hj'
    have ha : HasDerivAt (fun t => (b (γ t)).1.2) (chartVector b (γ z) (curveVelocity γ z)).1.2 z := (hb.curve_deriv hi' hz.1).fst.snd
    have hc : HasDerivAt (fun t => (b (σ t)).1.2) (chartVector b (σ z) (curveVelocity σ z)).1.2 z := (hb.curve_deriv hj' hw.1).fst.snd
    rw [((hb.unstable hi').mp hz.2).2] at ha
    rw [((hb.unstable hj').mp hw.2).2] at hc
    exact ⟨0,ha,hc⟩
  have hs : (fun z => (b (γ z)).1) =ᶠ[𝓝 x] (fun z => (b (σ z)).1) := by
    filter_upwards [hl,hy] with _ h₁ h₂
    exact Prod.ext h₁ h₂
  have ht : (fun z => (b (γ z)).2) =ᶠ[𝓝 x] (fun z => (b (σ z)).2) := by
    apply same_derivatives (by simp [he])
    filter_upwards [h,g,hi,hj,hs.eventuallyEq_nhds] with z hz hw hi' hj' hs'
    have ha := hb.curve_deriv hi' hz.1
    have hc := hb.curve_deriv hj' hw.1
    have ha₁ : HasDerivAt (fun t => (b (γ t)).1) (chartVector b (γ z) (curveVelocity γ z)).1 z := ha.fst
    have hc₁ : HasDerivAt (fun t => (b (σ t)).1) (chartVector b (σ z) (curveVelocity σ z)).1 z := hc.fst
    have hv := (ha₁.congr_of_eventuallyEq hs'.symm).unique hc₁
    have hu := ((hb.unstable hi').mp hz.2).1
    have hw' := ((hb.unstable hj').mp hw.2).1
    erw [hb.coordinates hi',hv,hs'.eq_of_nhds] at hu
    erw [hb.coordinates hj'] at hw'
    have he' := add_left_cancel (hu.trans hw'.symm)
    have hd : HasDerivAt (fun t => (b (γ t)).2) (chartVector b (γ z) (curveVelocity γ z)).2 z := ha.snd
    rw [he'] at hd
    exact ⟨_,hd,hc.snd⟩
  filter_upwards [hs,ht,hi,hj] with _ h₁ h₂ h₃ h₄
  exact b.injOn h₃ h₄ (Prod.ext h₁ h₂)

end Flows.Anosov.Flow
