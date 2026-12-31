import Flows.Billiards3D.Landing.HeirPartition

/-! # Unit mass on the orthonormal plane -/

open Billiard3D MeasureTheory Set Metric Real Flows.Framework
open scoped Topology ENNReal ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Rotation.Partition

/-- Planar translate.
Use the same transition along each orthonormal coordinate. -/
def tile (x : E2) := hat (x 0) * hat (x 1)

/-- Support and regularity of the plane kernel. -/
theorem tile_bounds :
    ContDiff ℝ ∞ tile ∧ (∀ x, 0 ≤ tile x) ∧ ∀ x, tile x ≠ 0 → ‖x‖ < 2 := by
  have h (i : Fin 2) : ContDiff ℝ ∞ (fun x : E2 => hat (x i)) :=
    hat_bounds.1.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  refine ⟨(h 0).mul (h 1),fun x => mul_nonneg (hat_bounds.2.1 _) (hat_bounds.2.1 _),?_⟩
  intro x hx
  obtain ⟨h₀,h₁⟩ := mul_ne_zero_iff.mp hx
  have h₂ := hat_bounds.2.2 _ h₀
  have h₃ := hat_bounds.2.2 _ h₁
  have he := EuclideanSpace.norm_sq_eq x
  rw [Fin.sum_univ_two,Real.norm_eq_abs,Real.norm_eq_abs] at he
  nlinarith [abs_nonneg (x 0),abs_nonneg (x 1)]

/-- Unit area of a planar translate. -/
theorem tile_mass : (∫ x, tile x) = 1 := by
  have h := integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin 2 => ℝ) (fun _ => hat)
  simp only [Fin.prod_univ_two,hat_mass,one_mul] at h
  rw [← (PiLp.volume_preserving_ofLp (Fin 2)).integral_comp
    (Measurable.measurableEmbedding (PiLp.volume_preserving_ofLp (Fin 2)).measurable
      (WithLp.ofLp_injective 2))] at h
  exact h

end Flows.Billiards3D.Front.Rotation.Partition
