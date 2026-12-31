module

public import Flows.Anosov.Records.RecordsTerminalLabels
public import Flows.Anosov.Visits.VisitsAtlasTransfer

/-! # Fractional integrals in a band -/

@[expose] public section
open Set Real Metric Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
namespace Flows.Anosov.Visits
open Flow Relative Passage Scales Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {F : M → ℝ} {η H : ℝ}

/-- Normalized marginal bound.
Compare to terminal arcs in the measured atlas. -/
theorem band_power_marginal (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hn : (∫ p, F p ∂μ) < 0) :
    ∃ δ > 0, ∀ l > 0, ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ n (Q : Band P n l), OrdConnected Q.R.J →
      (∀ u ∈ Icc Q.a Q.b, dist (coord Q.S.f n u) (coord Q.S.f n Q.a) < δ) →
      ∀ y ∈ Icc Q.c Q.d, let m := (B Q.U Q.member).ν
        let ν := (m (Icc Q.a Q.b))⁻¹ • m.restrict (Icc Q.a Q.b)
        ν (Icc Q.a Q.b) = 1 ∧
        (∫⁻ u in Icc Q.a Q.b, (improper A F (A.act n
          (A.act (-(Q.U.toWindow.heights.u Q.a y)) (Q.U.toWindow.heights.oU u y))))^ρ ∂ν) ≤
          ENNReal.ofReal C := by
  obtain ⟨δ,hδ,h⟩ := atlas_powers B hp he hμ hη hF hn
  obtain ⟨k,hk,hk'⟩ := atlas_ratio B
  refine ⟨δ,hδ,?_⟩
  intro l hl
  obtain ⟨ρ,hρ,g⟩ := h l hl
  obtain ⟨C,hC,hg⟩ := g ρ ⟨hρ,le_rfl⟩
  refine ⟨ρ,k⁻¹*C,hρ,by positivity,?_⟩
  intro n Q ho hw y hy
  let ν := (B Q.U Q.member).ν
  let := (B Q.U Q.member).first
  let R := outer_origin Q.U
  let t := -R.u Q.a y
  have ht : t + R.u Q.a y = 0 := neg_add_cancel _
  obtain ⟨hq,ξ,hξ,h₁,h₂⟩ := atlas_transfer B hp hk' Q R rfl rfl ho
    (left_mem_Icc.mpr Q.hor.le) hy ht Ioo_subset_Icc_self Subset.rfl measurableSet_Icc hw
  let := show IsFiniteMeasure ξ from ⟨h₁.trans_lt ENNReal.one_lt_top⟩
  have hc := continuous_strong R isCompact_Icc (Q.inner.trans (inner_labels Q.U))
    (inner_labels Q.U (Q.stable hy)) t
  have ha := Records.terminal_labels hq (hc.aemeasurable measurableSet_Icc) hk
    (fun E hE => (h₂ E hE).2) ((improper_measurable A (hF.continuous hη)).pow_const ρ)
      (hg ξ hξ)
  constructor
  · rw [smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Icc,inter_self]
    exact ENNReal.inv_mul_cancel hq (measure_ne_top ν _)
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans ha

/-- Band estimate.
Normalize the complete interval of initial labels. -/
theorem band_power (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ t, MeasurePreserving (A.act t) μ μ) (he : Ergodic A μ) (hμ : μ univ = 1)
    (hη : 0 < η) (hF : Framework.HolderControl F η H) (hn : (∫ p, F p ∂μ) < 0) :
    ∃ δ > 0, ∀ l > 0, ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ n (Q : Band P n l), OrdConnected Q.R.J →
      (∀ u ∈ Icc Q.a Q.b, dist (coord Q.S.f n u) (coord Q.S.f n Q.a) < δ) →
      ∀ y ∈ Icc Q.c Q.d, ∃ ν : Measure ℝ, ν (Icc Q.a Q.b) = 1 ∧
        (∫⁻ u in Icc Q.a Q.b, (improper A F (A.act n
          (A.act (-(Q.U.toWindow.heights.u Q.a y)) (Q.U.toWindow.heights.oU u y))))^ρ ∂ν) ≤
          ENNReal.ofReal C := by
  obtain ⟨δ,hδ,h⟩ := band_power_marginal B hp he hμ hη hF hn
  refine ⟨δ,hδ,?_⟩
  intro l hl
  obtain ⟨ρ,C,hρ,hC,g⟩ := h l hl
  refine ⟨ρ,C,hρ,hC,?_⟩
  intro n Q ho hw y hy
  let m := (B Q.U Q.member).ν
  exact ⟨(m (Icc Q.a Q.b))⁻¹ • m.restrict (Icc Q.a Q.b),g n Q ho hw y hy⟩

end Flows.Anosov.Visits
