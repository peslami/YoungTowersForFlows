import Flows.Billiards3D.Transport.WeakChart
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Identification by compactly supported tests -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation
variable {U : Set E2} {ψ : E2 → E2} {x : E2} {f : E2 → ℝ}

/-- Local integrability of the transformed density. -/
theorem Change.pull_integrable (h : Change U ψ)
    (hf : LocallyIntegrableOn f (ψ '' U) volume) :
    LocallyIntegrableOn (fun x => f (ψ x) * jac ψ x) U volume := by
  intro x hx
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (h.domain.mem_nhds hx)
  have hc := (isCompact_closedBall x r).image_of_continuousOn
    (show ContinuousOn ψ (closedBall x r) from fun y hy =>
      (h.smooth y (hs hy)).continuousAt.continuousWithinAt)
  refine ⟨closedBall x r,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hr),?_⟩
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    measurableSet_closedBall (fun y hy =>
      (h.smooth y (hs hy)).differentiableAt one_ne_zero |>.hasFDerivAt.hasFDerivWithinAt)
    (h.injective.mono hs) f).mp (hf.integrableOn_compact_subset (image_mono hs) hc)
  simpa only [jac,smul_eq_mul,mul_comm] using hi

/-- Subtracting the two test integrals.
The support of the test stays in the chart even if the individual
densities are not integrable up to the chart boundary. -/
theorem test_difference {a b : E2 → ℝ} (ha : LocallyIntegrableOn a U volume)
    (hb : LocallyIntegrableOn b U volume) (hf : Continuous f) (hc : HasCompactSupport f)
    (hu : tsupport f ⊆ U) :
    (∫ x, f x • (a-b) x) = (∫ x in U, f x * a x) - ∫ x in U, f x * b x := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  have hi {g : E2 → ℝ} (hg : LocallyIntegrableOn g U volume) :
      Integrable (fun x => f x * g x) (volume.restrict (tsupport f)) :=
    (hg.integrableOn_compact_subset hu hc).bdd_mul hf.aestronglyMeasurable (.of_forall hC)
  have he (g : E2 → ℝ) :
      (∫ x in U, f x * g x) = ∫ x in tsupport f, f x * g x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
          mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (mt (@hu x) hx)) _),
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
          mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _)]
  rw [he a,he b,← integral_sub (hi ha) (hi hb),
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro x hx; simp [image_eq_zero_of_notMem_tsupport hx])]
  simp only [Pi.sub_apply,smul_eq_mul,mul_sub]

/-- Identification on an open chart. -/
theorem test_unique {a b : E2 → ℝ} (ho : IsOpen U)
    (ha : LocallyIntegrableOn a U volume) (hb : LocallyIntegrableOn b U volume)
    (he : ∀ α : E2 → ℝ, ContDiff ℝ 1 α → HasCompactSupport α → tsupport α ⊆ U →
      (∫ x in U, α x * a x) = ∫ x in U, α x * b x) :
    ∀ᵐ x ∂volume, x ∈ U → a x = b x := by
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (ha.sub hb)
    (fun g hg hc hu => (test_difference ha hb hg.continuous hc hu).trans
      (sub_eq_zero.mpr (he g (hg.of_le (by simp)) hc hu)))
  exact hz.mono fun _ h hx => sub_eq_zero.mp (h hx)

end Flows.Billiards3D.Front.Rotation
