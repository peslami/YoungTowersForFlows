module

public import Flows.Anosov.Equilibrium.AppendixCurveLabels

/-! # Local reparametrization at a common unstable velocity -/

@[expose] public section
open Set Manifold Filter
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
open Adapted
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ σ : ℝ → M} {x : ℝ} {b : Chart M}

/-- Parametrization by a scalar coordinate.
Invert the first scalar function near the common value. -/
theorem scalar_change {f g : ℝ → ℝ} {d : ℝ} (hf : ContDiffAt ℝ 1 f x)
    (hg : ContDiffAt ℝ 1 g x) (he : f x = g x) (hd : d ≠ 0)
    (h : HasDerivAt f d x) (k : HasDerivAt g d x) :
    ∃ u : ℝ → ℝ, ContDiffAt ℝ 1 u x ∧ u x = x ∧ HasDerivAt u 1 x ∧
      (f ∘ u) =ᶠ[𝓝 x] g := by
  let l := hf.localInverse (h.hasFDerivAt_equiv hd) one_ne_zero
  have hh := hf.to_localInverse (h.hasFDerivAt_equiv hd) one_ne_zero
  have ht := hf.hasStrictFDerivAt (h.hasFDerivAt_equiv hd) one_ne_zero
  have hz : ContDiffAt ℝ 1 l (g x) := by rw [← he]; exact hh
  have hl : l (g x) = x := by
    rw [← he]
    exact hf.localInverse_apply_image (h.hasFDerivAt_equiv hd) one_ne_zero
  have hv : HasDerivAt l d⁻¹ (g x) := by
    rw [← he]
    exact HasDerivAt.of_local_left_inverse hh.continuousAt
      (by rw [show l (f x) = x by rwa [he]]; exact h) hd ht.eventually_right_inverse
  refine ⟨l ∘ g,hz.comp x hg,hl,?_,?_⟩
  · simpa only [inv_mul_cancel₀ hd] using hv.comp x k
  have hi : Tendsto g (𝓝 x) (𝓝 (f x)) := he.symm ▸ hg.continuousAt
  exact hi.eventually ht.eventually_right_inverse

/-- First label as a local parameter.
The chart differential does not vanish on the unit unstable tangent. -/
theorem Adapted.first_parameter (hb : A.Adapted b) (hp : γ x ∈ b.source)
    (h : A.UnitAt γ x) :
    let f := fun z => (b (γ z)).1.1
    let d := (chartVector b (γ x) (curveVelocity γ x)).1.1
    ContDiffAt ℝ 1 f x ∧ HasDerivAt f d x ∧ d ≠ 0 := by
  have hf : ContDiffAt ℝ 1 (b ∘ γ) x := contMDiffAt_iff_contDiffAt.mp
    ((hb.2.1.contMDiffAt (b.open_source.mem_nhds hp)).comp x h.smooth)
  have hn : curveVelocity γ x ≠ 0 := by
    intro hz
    have hu := h.unit
    rw [hz] at hu
    have hh : A.len (γ x) 0 = 0 := by
      simpa using A.len_smul (γ x) 0 0
    exact zero_ne_one (hh.symm.trans hu)
  exact ⟨hf.fst.fst,(hb.curve_deriv hp h.smooth).fst.fst,
    (hb.unstable_slope hp hn h.tangent).1⟩

/-- Unstable germs under a smooth parameter change.
The velocity is multiplied by a scalar. -/
theorem UnstableGerm.comp {u : ℝ → ℝ} (h : A.UnstableGerm γ (u x))
    (hu : ContDiffAt ℝ 1 u x) : A.UnstableGerm (γ ∘ u) x := by
  filter_upwards [hu.eventually (by decide),hu.continuousAt.eventually h] with z hz hg
  refine ⟨hg.1.comp z hz.contMDiffAt,?_⟩
  unfold curveVelocity
  rw [mfderiv_comp_apply z (hg.1.mdifferentiableAt one_ne_zero)
    (hz.contMDiffAt.mdifferentiableAt one_ne_zero)]
  let v : ℝ := mfderiv I₁ I₁ u z 1
  have he : mfderiv I₁ I₁ u z 1 = v • (1 : TangentSpace I₁ (u z)) := (mul_one v).symm
  rw [he,map_smul]
  exact (A.unstable _).smul_mem _ hg.2

end Flows.Anosov.Flow
