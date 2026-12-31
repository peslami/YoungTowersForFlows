module

public import Flows.Anosov.Equilibrium.AppendixFiberScale
public import Flows.Anosov.Sections.SectionHorizontal

/-! # A scalar coordinate adapted to one tangent vector -/

@[expose] public section
open Set Manifold Real Metric Filter Bundle
open scoped Topology
noncomputable section
namespace Flows.Anosov.Flow
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₁" => 𝓘(ℝ, ℝ)
local notation "Iᶜ" => 𝓘(ℝ, Coordinates)
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}

set_option backward.isDefEq.respectTransparency false in
/-- A scalar coordinate of unit differential.
Pull a supporting functional on the tangent space back through the chart. -/
theorem Adapted.scalar_at {b : Chart M} (hb : A.Adapted b) {p : M} (hp : p ∈ b.source)
    {v : TangentSpace I₃ p} (hv : v ≠ 0) :
    ∃ f : M → ℝ, (∀ᶠ q in 𝓝 p, ContMDiffAt I₃ I₁ 1 f q) ∧
      (∀ w, @abs ℝ _ _ (mfderiv I₃ I₁ f p w) ≤ A.len p w) ∧ mfderiv I₃ I₁ f p v = A.len p v := by
  let := A.metric
  obtain ⟨g,hg,h⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  let L : Coordinates →L[ℝ] ℝ := g.comp ((mfderiv Iᶜ I₃ b.symm (b p)).comp
    (NormedSpace.fromTangentSpace (b p)).symm.toContinuousLinearMap)
  have he (w : TangentSpace I₃ p) : mfderiv I₃ I₁ (L ∘ b) p w = g w := by
    rw [mfderiv_comp_apply p (L.contDiff.contMDiff.mdifferentiable
      (by decide : (1 : WithTop ℕ∞) ≠ 0) _) (hb.forward hp),mfderiv_eq_fderiv,
      L.hasFDerivAt.fderiv]
    exact congrArg g (hb.left hp w)
  refine ⟨L ∘ b,?_,?_,(he v).trans h⟩
  · filter_upwards [b.open_source.mem_nhds hp] with q hq
    exact (L.contDiff.contMDiff _).comp _ (hb.2.1.contMDiffAt (b.open_source.mem_nhds hq))
  intro w
  rw [he]
  change |g w| ≤ ‖w‖
  simpa only [hg,one_mul,Real.norm_eq_abs] using g.le_opNorm w

end Flows.Anosov.Flow
