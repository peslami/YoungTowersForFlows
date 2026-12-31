module

public import Flows.Anosov.Equilibrium.AppendixSegmentInverse

/-! # Unit parametrizations and orientation of regular unstable segments -/

@[expose] public section
open Set Manifold Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {γ : ℝ → M} {u : ℝ → ℝ} {a b t d : ℝ}

/-- Signed change of parameter.
Retain the sign of the derivative when reading the new velocity. -/
theorem unit_change (hs : ContMDiffAt I₁ I₃ 1 γ (u t))
    (ht : curveVelocity γ (u t) ∈ A.unstable (γ (u t)))
    (hu : ContDiffAt ℝ 1 u t) (hd : HasDerivAt u d t)
    (he : |d| * A.arcSpeed γ (u t) = 1) :
    A.UnitAt (γ ∘ u) t ∧ curveVelocity (γ ∘ u) t = d • (curveVelocity γ (u t) : TangentSpace I₃ (γ (u t))) := by
  have hv : curveVelocity (γ ∘ u) t = d • (curveVelocity γ (u t) : TangentSpace I₃ (γ (u t))) := by
    unfold curveVelocity
    erw [mfderiv_comp_apply t (hs.mdifferentiableAt one_ne_zero)
      (hu.contMDiffAt.mdifferentiableAt one_ne_zero),mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv,
      ← map_smul]
    congr 1
    change (1:ℝ) * d = d * (1:ℝ)
    rw [one_mul,mul_one]
  refine ⟨⟨hs.comp t hu.contMDiffAt,?_,?_⟩,hv⟩
  · rw [hv]
    exact (A.unstable _).smul_mem _ ht
  erw [hv,Function.comp_apply,A.len_smul]
  exact he

/-- Arclength parametrization of a compact segment.
The velocity has length one at every interior length parameter. -/
theorem UnstableSegment.normalized (h : A.UnstableSegment γ a b) :
    ∃ σ : ℝ → M, (∀ x ∈ Icc a b, σ (A.arcCoord γ a x) = γ x) ∧
      ∀ t ∈ Ioo 0 (A.arcCoord γ a b), A.UnitAt σ t := by
  obtain ⟨u,he,g⟩ := h.inverse_regular
  refine ⟨γ ∘ u,fun x hx => congrArg γ (he x hx),?_⟩
  intro t ht
  obtain ⟨hi,hc,hd⟩ := g t ht
  have hs := Ioo_subset_Icc_self hi
  have hp := h.positive _ hs
  exact (unit_change (h.smooth _ hs) (h.tangent _ hs) hc hd
    (by rw [abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])).1

/-- Choice of sign.
Every prescribed unit tangent is one of the two unit vectors on that line. -/
theorem unit_sign {p : M} (u v : TangentSpace I₃ p) (ht : u ∈ A.unstable p)
    (hu₀ : A.len p u = 1) (hv : v ∈ A.unstable p) (hu : A.len p v = 1) :
    ∃ d : ℝ, |d| = 1 ∧ d • u = v := by
  obtain ⟨_,w,_,hs,_,hg⟩ := A.unstable_line p
  obtain ⟨_,he⟩ := hg _ hs
  rw [he] at ht hv
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp ht
  obtain ⟨y,rfl⟩ := Submodule.mem_span_singleton.mp hv
  have hn : z ≠ 0 := by
    intro h₀
    have hh := hu₀
    rw [← hz,h₀,A.len_smul,abs_zero,zero_mul] at hh
    exact zero_ne_one hh
  have hh : (y/z) • u = y • w p := by
    rw [← hz,smul_smul,div_mul_cancel₀ _ hn]
  refine ⟨y/z,?_,hh⟩
  erw [← hh,A.len_smul,hu₀,mul_one] at hu
  exact hu

end Flows.Anosov.Flow
