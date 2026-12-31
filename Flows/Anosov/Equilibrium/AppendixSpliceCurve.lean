module

public import Flows.Anosov.Equilibrium.AppendixSplice

/-! # Joining curves in an adapted chart -/

@[expose] public section
open Set Manifold Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ σ : ℝ → M} {x : ℝ} {b : Chart M}

/-- Velocity in the model vector space.
Compare velocities at the common endpoint before applying the chart differential. -/
def curveVelocity (γ : ℝ → M) (x : ℝ) : Space := mfderiv I₁ I₃ γ x 1

/-- Curve velocity under a chart.
Differentiate the coordinate curve in the real parameter. -/
theorem Adapted.curve_deriv (hb : A.Adapted b) (hp : γ x ∈ b.source)
    (h : ContMDiffAt I₁ I₃ 1 γ x) :
    HasDerivAt (b ∘ γ) (chartVector b (γ x) (curveVelocity γ x)) x := by
  have hd := h.mdifferentiableAt one_ne_zero
  have hh := (mdifferentiableAt_iff_differentiableAt.mp
    ((hb.forward hp).comp x hd)).hasFDerivAt.hasDerivAt
  have he := mfderiv_comp_apply x (hb.forward hp) hd 1
  rw [mfderiv_eq_fderiv] at he
  change fderiv ℝ (b ∘ γ) x 1 = chartVector b (γ x) (curveVelocity γ x) at he
  rw [he] at hh
  exact hh

/-- Joining in the manifold.
Pull the joined coordinate curve back by the chart inverse. -/
theorem Adapted.splice_curve (hb : A.Adapted b) (hp : γ x ∈ b.source)
    (h : ContMDiffAt I₁ I₃ 1 γ x) (g : ContMDiffAt I₁ I₃ 1 σ x)
    (he : γ x = σ x) (hv : curveVelocity γ x = curveVelocity σ x) :
    ContMDiffAt I₁ I₃ 1 (splice x γ σ) x ∧ curveVelocity (splice x γ σ) x = curveVelocity γ x := by
  have hp' : σ x ∈ b.source := he ▸ hp
  have hd := hb.curve_deriv hp h
  have hd' := hb.curve_deriv hp' g
  have hq : HasDerivAt (b ∘ σ) (chartVector b (γ x) (curveVelocity γ x)) x := by
    rw [he,hv]
    exact hd'
  have hc := contMDiffAt_iff_contDiffAt.mp
    ((hb.2.1.contMDiffAt (b.open_source.mem_nhds hp)).comp x h)
  have hc' := contMDiffAt_iff_contDiffAt.mp
    ((hb.2.1.contMDiffAt (b.open_source.mem_nhds hp')).comp x g)
  have hu := splice_smooth hc hc' (congrArg b he) (hd.deriv.trans hq.deriv.symm)
  have hs : b ∘ splice x γ σ = splice x (b ∘ γ) (b ∘ σ) := by
    funext t
    simp only [Function.comp_apply,splice]
    split <;> rfl
  have hj : splice x γ σ x = γ x := ite_eq_left le_rfl
  have hk : ContMDiffAt I₁ I₃ 1 (splice x γ σ) x := by
    rw [← hs] at hu
    have ht : (b ∘ splice x γ σ) x ∈ b.target := b.map_source (hj ▸ hp)
    apply ((hb.2.2.1.contMDiffAt (b.open_target.mem_nhds ht)).comp x
      hu.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [h.continuousAt (b.open_source.mem_nhds hp),
      g.continuousAt (b.open_source.mem_nhds hp')] with z hz hz'
    exact (b.left_inv (show splice x γ σ z ∈ b.source by unfold splice; split <;> assumption)).symm
  refine ⟨hk,?_⟩
  have hm := hb.curve_deriv (show splice x γ σ x ∈ b.source by rwa [hj]) hk
  rw [hs,hj] at hm
  have hl := hm.unique (splice_deriv hd hq (congrArg b he))
  exact (hb.left hp _).symm.trans ((congrArg (mfderiv Iᶜ I₃ b.symm (b (γ x))) hl).trans
    (hb.left hp _))

end Flows.Anosov.Flow
