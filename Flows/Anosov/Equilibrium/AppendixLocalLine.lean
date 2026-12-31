module

public import Flows.Anosov.Equilibrium.AppendixCurveInverse

/-! # Uniqueness of unit speed unstable germs -/

@[expose] public section
open Set Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ σ : ℝ → M} {x : ℝ} {u : ℝ → ℝ}

/-- Derivative of a unit change of parameters.
Both velocities have length one. -/
theorem unit_deriv (h : A.UnitAt γ (u x)) (g : A.UnitAt (γ ∘ u) x)
    (hu : ContDiffAt ℝ 1 u x) : |deriv u x| = 1 := by
  have hd := (hu.differentiableAt one_ne_zero).hasDerivAt
  have hv : curveVelocity (γ ∘ u) x =
      deriv u x • (curveVelocity γ (u x) : TangentSpace I₃ (γ (u x))) := by
    unfold curveVelocity
    erw [mfderiv_comp_apply x (h.smooth.mdifferentiableAt one_ne_zero)
      (hu.contMDiffAt.mdifferentiableAt one_ne_zero),mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv,
      ← map_smul]
    congr 1
    change (1:ℝ) * _ = _ * (1:ℝ)
    rw [one_mul,mul_one]
  have he := g.unit
  erw [hv,Function.comp_apply,A.len_smul,h.unit,mul_one] at he
  exact he

/-- Identity of the parameter germ.
The parameter change has positive derivative near the common oriented tangent. -/
theorem unit_identity (h : ∀ᶠ z in 𝓝 x, A.UnitAt γ (u z))
    (g : ∀ᶠ z in 𝓝 x, A.UnitAt (γ ∘ u) z) (hu : ContDiffAt ℝ 1 u x)
    (he : u x = x) (hd : HasDerivAt u 1 x) : u =ᶠ[𝓝 x] id := by
  have hc : ContinuousAt (deriv u) x := by
    exact (hu.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  apply same_derivatives he
  filter_upwards [h,g,hu.eventually (by decide),
    hc.eventually (lt_mem_nhds (show 0 < deriv u x by rw [hd.deriv]; exact one_pos))]
    with z hz hg hv hp
  have hm := unit_deriv hz hg hv
  rw [abs_of_pos hp] at hm
  have hh := (hv.differentiableAt one_ne_zero).hasDerivAt
  rw [hm] at hh
  exact ⟨1,hh,hasDerivAt_id z⟩

/-- Local uniqueness.
Matching velocities determine the same unit speed germ through the common point. -/
theorem local_line (h : ∀ᶠ z in 𝓝 x, A.UnitAt γ z) (g : ∀ᶠ z in 𝓝 x, A.UnitAt σ z)
    (he : γ x = σ x) (hv : curveVelocity γ x = curveVelocity σ x) :
    γ =ᶠ[𝓝 x] σ := by
  obtain ⟨_,_,_,_,_,_,_,hc,_⟩ := Passage.disk_atlas A
  obtain ⟨U,_,hp⟩ := hc (γ x)
  have hb := U.adapted
  obtain ⟨hf,hd,hn⟩ := hb.first_parameter hp.1 h.self_of_nhds
  obtain ⟨hf',hd',_⟩ := hb.first_parameter (show σ x ∈ U.b.source by rw [← he]; exact hp.1)
    g.self_of_nhds
  rw [← hv,← he] at hd'
  obtain ⟨u,hu,hx,h₁,hl⟩ := scalar_change hf hf' (by simp [he]) hn hd hd'
  have hi : ∀ᶠ z in 𝓝 (u x), A.UnitAt γ z := by rwa [hx]
  have hg : A.UnstableGerm γ (u x) := hi.mono fun _ hz => ⟨hz.smooth,hz.tangent⟩
  have hs : A.UnstableGerm σ x := g.mono fun _ hz => ⟨hz.smooth,hz.tangent⟩
  have he' : (γ ∘ u) x = σ x := by rw [Function.comp_apply,hx,he]
  have hk := hb.same_label (show (γ ∘ u) x ∈ U.b.source by
    rw [he',← he]; exact hp.1) (hg.comp hu) hs he' hl
  have ht := unit_identity (hu.continuousAt.eventually hi)
    ((g.and hk.eventuallyEq_nhds).mono fun _ hz => hz.1.congr hz.2) hu hx h₁
  exact (ht.symm.fun_comp γ).trans hk

end Flows.Anosov.Flow
