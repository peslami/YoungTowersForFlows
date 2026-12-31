import Flows.Billiards3D.Landing.HeirPartitionMass

/-! # Changing from the chart to the front -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

open Angular
open scoped RealInnerProductSpace
variable {P : Params} {ℓ : StdPair} {F : Plane} {u v : E2} {h K : ℝ}

variable {δ R B N : ℝ} {f g : E3 × E3 → ℝ} {z x : E2}
  {s : Finset E2} {m : E2 → E2 → ℝ}

namespace Prepared
variable (a : Prepared P ℓ F h δ R B N f s m)
include a

/-- Integrability of the weight on the chart. -/
theorem weight_integrable : Integrable (fun x => f (ℓ.phase x)) ℓ.chartMeas := by
  let _ := a.finite
  have hf : ContinuousOn f ℓ.leaf :=
    continuousOn_iff_continuous_domRestrict.mpr (a.weight.continuous P.γ_pos)
  have hm : ContinuousOn (fun x => f (ℓ.phase x)) ℓ.D :=
    hf.comp (a.plane.graph.continuousOn_phase.mono subset_closure)
      (fun _ hx => mem_image_of_mem ℓ.phase hx)
  have ht := hm.aestronglyMeasurable (μ := ℓ.chartMeas) a.plane.graph.isOpen.measurableSet
  rw [Measure.restrict_eq_self_of_ae_mem a.std.toIsGenStdPair.ae_chartMeas] at ht
  exact (integrable_const N).mono' ht
    (a.std.toIsGenStdPair.ae_chartMeas.mono fun _ hx => by simpa using a.bound_on hx)

/-- Integration against the graph measure.
No global regularity is needed for an extension of the weight off the graph. -/
theorem graph (hg : Measurable g) :
    (∫ x, f x * g x ∂ℓ.meas) = ∫ x, f (ℓ.phase x)*g (ℓ.phase x) ∂ℓ.chartMeas := by
  have he := a.std.toIsGenStdPair
  have hm : MeasurableSet ℓ.leaf :=
    he.graph.isOpen.measurableSet.image_of_continuousOn_injOn
      (he.graph.continuousOn_phase.mono subset_closure) ℓ.phase_injective.injOn
  have hf : ContinuousOn f ℓ.leaf :=
    continuousOn_iff_continuous_domRestrict.mpr (a.weight.continuous P.γ_pos)
  have ht := hf.aestronglyMeasurable (μ := ℓ.meas) hm
  rw [Measure.restrict_eq_self_of_ae_mem he.ae_leaf] at ht
  exact integral_map he.aemeasurable_phase (ht.mul hg.aestronglyMeasurable)

/-- One integral for the disk sum. -/
theorem sum_integral (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    let q := fun x => (∑ z ∈ s, coeff F ℓ f δ z * pull F ℓ (m z) x) * g (ℓ.phase x)
    Integrable q ℓ.chartMeas ∧ (∫ x, q x ∂ℓ.chartMeas) =
      ∑ z ∈ s, coeff F ℓ f δ z * ∫ u, m z u * g (ℓ.phase (inv F ℓ u)) := by
  have hm := hg.comp_aemeasurable a.std.toIsGenStdPair.aemeasurable_phase
  have hi (z) (hz : z ∈ s) := ((a.disk_integrable hz).mul_bdd hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa using hb (ℓ.phase x) :
      ∀ x, ‖(g ∘ ℓ.phase) x‖ ≤ 1))).const_mul (coeff F ℓ f δ z)
  dsimp only
  simp_rw [Finset.sum_mul,mul_assoc]
  refine ⟨integrable_finsetSum s hi,?_⟩
  erw [integral_finsetSum s hi]
  apply Finset.sum_congr rfl
  intro z hz
  erw [integral_const_mul,transfer a.plane a.std ((a.disk z hz).trans (a.sub hz)) (g ∘ ℓ.phase)]
  rfl

end Prepared

end Flows.Billiards3D.Front.Rotation.Partition
