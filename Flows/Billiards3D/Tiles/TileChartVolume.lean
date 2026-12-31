import Flows.Billiards3D.Tiles.TileMargin

/-! # TileChartVolume -/

open Billiard3D Billiard3D.Table Real MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace Flows.Billiards3D.Section.Window.Data
open Motion
variable {T : Table} (W : Data T) (hT : T.FiniteHorizon) {z : Orbit T}
    {s : Set (Phase T)} {x : E3 × E3}




/-- The normalized flat measure in the periodic
chart is comparable to volume. Both constants are fixed before
choosing a measurable part of the smaller neighborhood. -/
theorem chart_volume (hF : W.F = frames z) :
    ∃ R : ℝ, 0 < R ∧ R ≤ W.radius ∧
      ∃ l u : ℝ≥0∞, 0 < l ∧ l < ∞ ∧ 0 < u ∧ u < ∞ ∧
        ∀ s ⊆ ball ((periodic hT).project W.center) R, MeasurableSet s →
          let V := volume (W.localCoord (periodic hT) '' (s ∩ surface (periodic hT)))
          flat (periodic hT) s ∈ Icc (l*V) (u*V) := by
  obtain ⟨R,δ,hR,hr,hδ,hd⟩ := W.positive_incidence hT
  obtain ⟨c,hc,hc',h⟩ := W.F.outgoing
  let n := (T.cellMeasure univ)⁻¹
  have hn : 0 < n := ENNReal.inv_pos.mpr cell_lt_top.ne
  have hn' : n < ∞ := ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr (cell_ne_zero hT))
  have hp := pos_iff_ne_zero.mpr hc
  have he := ENNReal.ofReal_pos.mpr hδ
  refine ⟨R,hR,hr,n*(ENNReal.ofReal δ*c),n*(4*c),by positivity,?_,by positivity,?_,?_⟩
  · exact ENNReal.mul_lt_top hn' (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hc'))
  · exact ENNReal.mul_lt_top hn' (ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr hc'))
  intro s hs hm V
  have hu : s ⊆ W.source (periodic hT) := hs.trans (ball_subset_ball hr)
  have hf := h _ (W.contact_meas hT hm) (W.contact_cap hT) δ (hd s hs)
  rw [W.contact_image hT hu] at hf
  rw [W.contact_mass hT hF hu hm]
  simp only [mul_assoc]
  exact ⟨mul_le_mul_right hf.1 n,mul_le_mul_right hf.2 n⟩

end Flows.Billiards3D.Section.Window.Data
