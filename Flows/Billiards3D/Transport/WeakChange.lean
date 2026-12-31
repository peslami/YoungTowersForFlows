import Flows.Billiards3D.Transport.WeakTransport
import Flows.Billiards3D.Transport.WeakParts

/-! # Divergence under a planar coordinate change -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {U : Set E2} {ψ : E2 → E2} {x : E2} {f : E2 → ℝ}
variable {Y W : E2 → E2}

/-- Divergence in descendant coordinates.
The chart is only continuously differentiable. Its second derivatives
are unnecessary because the test derivative transforms directly. -/
theorem Change.divergence_eq (h : Change U ψ)
    (hy : LocallyLipschitzOn (ψ '' U) Y)
    (hz : LocallyLipschitzOn U (fun x => jac ψ x • W x))
    (hw : ∀ x ∈ U, Y (ψ x) = fderiv ℝ ψ x (W x)) :
    ∀ᵐ x ∂volume, x ∈ U →
      divergence Y (ψ x) * jac ψ x = divergence (fun u => jac ψ u • W u) x := by
  refine test_unique h.domain
    (h.pull_integrable (divergence_integrable h.image_open hy))
    (divergence_integrable h.domain hz) ?_
  intro α ha hc hs
  obtain ⟨g,hg,hk,hu,he⟩ := h.push_test ha hc hs
  exact (h.test_pull hw hg he (divergence_parts h.image_open hy hg hk hu)).trans
    (divergence_parts h.domain hz ha hc hs).symm

end Flows.Billiards3D.Front.Rotation
