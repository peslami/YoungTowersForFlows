module

public import Flows.Anosov.RelativeMotion.VisitsBandPower
public import Flows.Anosov.RelativeMotion.RelativeArcBand
public import Flows.Anosov.RelativeMotion.RelativeArcSeries
public import Flows.Anosov.RelativeMotion.RelativeMomentPoint

/-! # A point on a terminal band -/

@[expose] public section
open Set Real Metric MeasureTheory
open scoped ENNReal
noncomputable section
namespace Flows.Anosov.Relative
open Passage Scales Visits
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {n : ℕ} {l : ℝ}

/-- Terminal distance.
Use monotonicity of the unstable coordinate. -/
theorem terminal_distance (Q : Band P n l) {u : ℝ} (hu : u ∈ Icc Q.a Q.b) :
    dist (coord Q.S.f n u) (coord Q.S.f n Q.a) ≤ |coord Q.S.f n Q.b - coord Q.S.f n Q.a| := by
  have ho : OrdConnected Q.R.I := Q.first.symm ▸ ordConnected_Icc
  obtain ⟨hc,hj⟩ := Transverse.one_to_one (P.regular Q.track).1 ho le_rfl
  rw [Q.first] at hc hj
  have ha := left_mem_Icc.mpr Q.hor.le
  have hb := right_mem_Icc.mpr Q.hor.le
  rw [Real.dist_eq]
  rcases hc.strictMonoOn_of_injOn_Icc' Q.hor.le hj with h|h
  · have hm := h.monotoneOn
    rw [abs_of_nonneg (sub_nonneg.mpr (hm ha hu hu.1))]
    exact (sub_le_sub_right (hm hu hb hu.2) _).trans (le_abs_self _)
  have hm := h.antitoneOn
  rw [abs_of_nonpos (sub_nonpos.mpr (hm ha hu hu.1)),neg_sub,abs_sub_comm]
  exact (sub_le_sub_left (hm hu hb hu.2) _).trans (le_abs_self _)

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F : M → ℝ} {η H : ℝ}

/-- Selection on a terminal band.
Trim to the admissible scale before applying the fractional integral bound. -/
theorem terminal_point (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Visits.Ergodic A μ)
    (hμ : μ univ = 1) (hη : 0 < η) (hF : Framework.HolderControl F η H)
    (hn : (∫ p, F p ∂μ) < 0) (hl : 0 < l) (T : ℝ) :
    ∃ K > 0, ∀ n (Q : Band P n l), OrdConnected Q.R.J →
      ∀ y ∈ Icc Q.c Q.d, ∃ u ∈ Icc Q.a Q.b, ∀ s : ℝ, |s| ≤ T →
        improper A F (A.act n (A.act s (Q.U.toWindow.heights.oU u y))) ≤ ENNReal.ofReal K := by
  obtain ⟨δ,hδ,hm⟩ := band_power B hp he hμ hη hF hn
  let r := min l (δ/2)
  have hr : 0 < r := lt_min hl (half_pos hδ)
  obtain ⟨ρ,C,hρ,hC,ha⟩ := hm r hr
  obtain ⟨K,hK,hk⟩ := moment_point A (hF.continuous hη) hρ hC (T+2)
  refine ⟨K,hK,?_⟩
  intro n Q ho y hy
  obtain ⟨D,hU,_,hJ,hI,hc,hd,hw⟩ := trim_band Q hr (min_le_left _ _)
  have hy' : y ∈ Icc D.c D.d := by rw [hc,hd]; exact hy
  have ht : r < δ := (min_le_right l _).trans_lt (half_lt_self hδ)
  obtain ⟨ν,hν,hb⟩ := ha n D (by rw [hJ]; exact ho)
    (fun u hu => (terminal_distance D hu).trans_lt (hw.trans_lt ht)) y hy'
  let d := D.U.toWindow.heights.u D.a y
  have hh : |d| < 2 := arc_height (U := D.U)
    (D.inner (left_mem_Icc.mpr D.hor.le)) (D.stable hy')
  obtain ⟨u,hu,hu'⟩ := hk _ measurableSet_Icc ν hν
    (fun v => A.act (-d) (D.U.toWindow.heights.oU v y)) n hb
  refine ⟨u,hI hu,?_⟩
  intro s hs
  have h := hu' (s+d) ((abs_add_le _ _).trans (add_le_add hs hh.le))
  rw [A.add (s+d),add_neg_cancel_right] at h
  rw [← hU]
  exact h

end Flows.Anosov.Relative
