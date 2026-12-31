import Flows.Billiards3D.FluxCharts.ChartFluxSection

/-! # Normalized shifted measure of a gnomonic chart -/
open Billiard3D Real MeasureTheory Set Metric
open scoped Topology ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace Flows.Billiards3D.Section.Polygon
namespace ChartFlux
variable (F G : Frame) {c : E3} {r : ℝ} {y : Plane}
variable {T : Table} {V : Set (Plane × Plane)} {e : ℝ}
local notation "X" => E3 × E3
open Table

def low (T : Table) (i : Fin T.k) (e : ℝ) :=
  ((T.cellMeasure univ)⁻¹).toReal * e * T.radius i ^ 2 * (3/64)^2

def high (T : Table) (i : Fin T.k) :=
  ((T.cellMeasure univ)⁻¹).toReal * T.radius i ^ 2 * 9

theorem low_pos (hT : T.FiniteHorizon) (i : Fin T.k) (he : 0 < e) :
    0 < low T i e := by
  have hk := ENNReal.toReal_pos (cell_ne_zero hT) cell_lt_top.ne
  rw [low,ENNReal.toReal_inv]
  have hi := T.radius_pos i
  positivity

theorem high_pos (hT : T.FiniteHorizon) (i : Fin T.k) : 0 < high T i := by
  have hk := ENNReal.toReal_pos (cell_ne_zero hT) cell_lt_top.ne
  rw [high,ENNReal.toReal_inv]
  have hi := T.radius_pos i
  positivity

theorem box_mass (hT : T.FiniteHorizon) (i : Fin T.k) (hv : MeasurableSet V) :
    T.muFlat (offset T) (box T i F G V) =
      (T.cellMeasure univ)⁻¹ * T.outO (i,0) (pair F G (T.ctr i 0) (T.radius i) '' V) := by
  have hm := box_meas T i F G hv
  rw [muFlat_apply (offset_separation hT) (offset_lt hT) hm,Table.mu,smul_apply,smul_eq_mul,
    cellMeasure,Measure.sum_apply _ (hm.preimage (continuous_flow0 _).measurable),tsum_eq_single i]
  · congr 1
    apply measure_congr
    filter_upwards [ae_outO (T := T) (i,0)] with x hx
    exact ((box_iff (V := V) F G i i hx.2).trans (and_iff_right rfl))
  intro j hj
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [ae_outO (T := T) (j,0)] with x hx
  exact fun h => hj ((box_iff (V := V) F G i j hx.2).mp h).1

theorem disk_finite (hV : V ⊆ disk ×ˢ disk) : volume V ≠ ∞ := by
  have hm : (volume : Measure Plane) disk < ∞ := measure_closedBall_lt_top
  apply ne_top_of_le_ne_top _ (measure_mono hV)
  rw [Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top hm.ne hm.ne

/-- Both coefficients are independent of the frames and the measurable
subset, and depend on the label only through the radius. -/
theorem box_bounds (hT : T.FiniteHorizon) (i : Fin T.k) (hv : MeasurableSet V)
    (hV : V ⊆ disk ×ˢ disk) (he : ∀ u ∈ V, e ≤ ⟪cap G u.2,cap F u.1⟫) :
    low T i e * volume.real V ≤ (T.muFlat (offset T)).real (box T i F G V) ∧
    (T.muFlat (offset T)).real (box T i F G V) ≤ high T i * volume.real V := by
  obtain ⟨ha,hb⟩ := out_bounds F G (c := T.ctr i 0) (T.radius_pos i) hv hV he
  have ht : T.outO (i,0) (pair F G (T.ctr i 0) (T.radius i) '' V) ≠ ∞ :=
    ne_top_of_le_ne_top (outO_lt_top _).ne (measure_mono (subset_univ _))
  have h₁ := ENNReal.toReal_mono ht ha
  have hk : (3:ℝ≥0∞) ≠ ∞ := by norm_num
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top hk (ENNReal.mul_ne_top hk (disk_finite hV)))) hb
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 3/64 by norm_num)] at h₁ h₂
  simp only [measureReal_def,box_mass F G hT i hv,ENNReal.toReal_mul]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ ENNReal.toReal_nonneg)
    unfold low
    rw [show ∀ a b c d : ℝ, a*b*c*(3/64)^2*d = a * (b * (c * (3/64 * (3/64 * d)))) by
      intros; ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (show e ≤ (ENNReal.ofReal e).toReal by rw [ENNReal.toReal_ofReal']; exact le_max_left _ _)
      (by positivity)) ENNReal.toReal_nonneg
  refine le_trans (mul_le_mul_of_nonneg_left h₂ ENNReal.toReal_nonneg) ?_
  unfold high
  norm_num
  exact le_of_eq (by ring)

end ChartFlux

end Flows.Billiards3D.Section.Polygon
end
