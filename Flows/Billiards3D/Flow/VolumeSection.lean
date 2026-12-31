import Flows.Billiards3D.Flow.VolumeFlux

/-! # VolumeSection -/

open Set MeasureTheory Billiard3D Billiard3D.Table
open scoped ENNReal RealInnerProductSpace

noncomputable section
namespace Flows.Billiards3D.Volume

local notation "Ω" => E3 × E3
variable {T : Table} {i : Fin T.k} {f : Ω → ℝ}

/-- Integrate an arbitrary signed section test on the
outgoing hemispheres. The normal measure includes the area factor for
each obstacle and the reciprocal mass of the collision cell. -/
theorem integral_section (hT : T.FiniteHorizon) (hf : Integrable f T.mu) :
    (∫ x, f x ∂T.mu) = ((T.cellMeasure univ)⁻¹).toReal *
      ∑ i, T.radius i ^ 2 *
        ∫ n, ∫ p, (cosine (n,p)).toReal * f (entry T i (n,p)) ∂area ∂area := by
  rw [mu] at hf ⊢
  have hs := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr cell_lt_top.ne)
    (ENNReal.inv_ne_top.mpr (cell_ne_zero hT))).mp hf
  rw [cellMeasure] at hs
  rw [integral_smul_measure,smul_eq_mul,cellMeasure,integral_sum_measure hs,tsum_fintype]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    integral_outgoing ((integrable_sum_measure_iff.mp hs).1 i)

/-- At each obstacle and almost every normal, an exceptional
set of outgoing velocities is null against area on the open hemisphere. -/
theorem section_ae {p : Ω → Prop} (h : ∀ᵐ x ∂T.mu, p x)
    (i : Fin T.k) :
    ∀ᵐ n ∂area, ∀ᵐ v ∂area, 0 < ⟪n,v⟫ → p (entry T i (n,v)) := by
  rw [mu,Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr cell_lt_top.ne),
    cellMeasure,Measure.ae_sum_iff] at h
  have hi := h i
  rw [outgoing,Measure.ae_ennreal_smul_measure_iff
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (T.radius_pos i))).ne'] at hi
  have hj := ae_of_ae_map (entry_measurable T i).aemeasurable hi
  rw [flux,ae_withDensity_iff cosine_measurable] at hj
  filter_upwards [Measure.ae_ae_of_ae_prod hj] with n hn
  filter_upwards [hn] with v hv
  intro hpos
  exact hv (ENNReal.ofReal_pos.mpr (by simpa [real_inner_comm v n] using hpos)).ne'

end Flows.Billiards3D.Volume
