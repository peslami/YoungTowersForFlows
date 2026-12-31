import Flows.Billiards3D.Landing.HeirPartitionTest

/-! # Integrated error from freezing a weighted front -/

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

/-- Approximation by disks.
The estimates use the normalized density on the original chart.
The observation may be any bounded measurable function. -/
theorem approximation (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1) :
    |(∫ x, f x * g x ∂ℓ.meas) -
      ∑ z ∈ s, coeff F ℓ f δ z * ∫ u, m z u * g (ℓ.phase (inv F ℓ u))| ≤
      cost P B N * δ^P.γ + N*layerCost P*(R+1)*(δ*ℓ.bdry) := by
  let _ := a.finite
  have he := a.std.toIsGenStdPair
  have hm := hg.comp_aemeasurable he.aemeasurable_phase
  have hg' := a.weight_integrable.mul_bdd hm.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by simpa using hb (ℓ.phase x) :
      ∀ x, ‖(g ∘ ℓ.phase) x‖ ≤ 1))
  obtain ⟨hi,hq⟩ := a.sum_integral hg hb
  have hs := he.measurableSet_layer ((R+1)*δ)
  have ht := (integrable_const (μ := ℓ.chartMeas) N).indicator hs
  have hc := integrable_const (μ := ℓ.chartMeas) (cost P B N * δ^P.γ)
  rw [a.graph hg,← hq,← Real.norm_eq_abs]
  erw [← integral_sub hg' hi]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hg'.sub hi).norm (hc.add ht) ?_).trans ?_)
  · filter_upwards [he.ae_chartMeas] with x hx
    simp only [Pi.sub_apply,Function.comp_apply,← sub_mul,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb _)).trans (a.error_point hx)
  simp only [Pi.add_apply]
  rw [integral_add hc ht,integral_const,Measure.real,he.chartMeas_univ,ENNReal.toReal_one,
    one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul,Measure.real]
  have hR : 0 < R+1 := by linarith [a.scale]
  have hL := layerCost_pos P
  have hδ := a.width
  have hb' := he.bdry_nonneg
  have hh := boundary a.std (mul_pos hR hδ)
  have hu := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hu
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hu a.weight.nonneg).trans_eq (by ring))

end Prepared

end Flows.Billiards3D.Front.Rotation.Partition
