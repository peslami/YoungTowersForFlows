module

public import Flows.Anosov.Records.RecordsActualEnds
public import Flows.Anosov.Visits.VisitsAtlasTransfer

/-! # Transport on an individual partition interval -/

@[expose] public section
open Set Real Metric MeasureTheory
noncomputable section
namespace Flows.Anosov.Records
open Flows.Anosov.Flow Passage Relative Scales Visits Transverse
variable {M : Type} [MetricSpace M] [ChartedSpace Space M] {A : Flow M}
    {P : Parameters A} {U : Passage.Box A} {x y z : ℝ}

/-- Unstable origin.
Identify the time correction at the anchored origin. -/
theorem anchored_u (hx : x ∈ labels U) (hy : y ∈ labels U) (z : ℝ) :
    (disk_origin U hx hy).u z y = arcTime U x y z := by
  simp only [Heights.u,disk_origin,Circulation.Form.unstableOrigin,
    arcTime,advance,Flow.height,integral_x,intervalIntegral.integral_same,sub_zero]

variable [MeasurableSpace M] [BorelSpace M] {D : Set ℝ} {ν : Measure ℝ}
    {γ γ₀ : ℝ → M} {t s : ℝ}

/-- Shifted arc measure.
Translate the entire arc by a fixed time. -/
theorem moved_arc (hD : MeasurableSet D) (hc : ContinuousOn γ₀ D)
    (he : ∀ x ∈ D, γ x = A.act s (γ₀ x)) :
    arcMeasure ν D γ = (arcMeasure ν D γ₀).map (A.act s) := by
  have ha := (A.spatial s).continuous.measurable
  rw [arcMeasure,arcMeasure,Measure.map_smul _ ha.aemeasurable,AEMeasurable.map_map_of_aemeasurable
    ha.aemeasurable (hc.aemeasurable hD)]
  exact congrArg ((ν D)⁻¹ • ·) (Measure.map_congr
    ((ae_restrict_mem hD).mono fun x hx => he x hx))

/-- Shifted comparison.
Preserve domination under translation. -/
theorem moved_estimate {ξ : Measure M} {k : ℝ}
    (hD : MeasurableSet D) (hc : ContinuousOn γ₀ D)
    (he : ∀ x ∈ D, γ x = A.act s (γ₀ x))
    (hb : ∀ E, MeasurableSet E → k*(arcMeasure ν D γ₀).real (A.act t ⁻¹' E) ≤ ξ.real E)
    (E : Set M) (hm : MeasurableSet E) :
    k*(arcMeasure ν D γ).real (A.act t ⁻¹' E) ≤ (ξ.map (A.act s)).real E := by
  have ha := (A.spatial s).continuous.measurable
  have hh := (A.spatial t).continuous.measurable
  have hcomm : A.act s ⁻¹' (A.act t ⁻¹' E) = A.act t ⁻¹' (A.act s ⁻¹' E) := by
    ext p
    simp only [mem_preimage,A.add,add_comm s]
  rw [moved_arc hD hc he,Measure.real_def,Measure.map_apply ha (hh hm),hcomm,
    Measure.real_def,Measure.map_apply ha hm]
  exact hb _ (ha hm)

variable {μ : Measure M} {l η k : ℝ} {n : ℕ}

/-- Cell transport.
Compare the normalized initial interval and the terminal arc. -/
theorem transport_cell (B : ∀ U ∈ P.s, MeasuredBox μ U)
    (hp : ∀ s, MeasurePreserving (A.act s) μ μ)
    (hk : ∀ U, ∀ hU : U ∈ P.s, ∀ W, ∀ hW : W ∈ P.s,
      k ≤ ((B W hW).c/(B W hW).C)*((B U hU).c/(B U hU).C))
    (Q : Band P n l) (ho : OrdConnected Q.R.J) (hw : Margins Q η)
    (hx : x ∈ ball (0:ℝ) Q.U.r) (hy : y ∈ Icc Q.c Q.d)
    (h₁ : Ioo Q.a Q.b ⊆ D) (h₂ : D ⊆ Icc Q.a Q.b) (hm : MeasurableSet D) (t : ℝ) :
    let ν := (B Q.U Q.member).ν
    ν D ≠ 0 ∧ ∃ ξ s, AtlasFamily B η l ξ ∧ ξ univ = 1 ∧ |s| ≤ |t| + 1 ∧
      ∀ E, MeasurableSet E →
        k*(arcMeasure ν D (A.act t ∘ arc Q.U x y)).real (A.act n ⁻¹' E) ≤
          (ξ.map (A.act s)).real E := by
  have h₀ := left_mem_Icc.mpr Q.hor.le
  have hx' := inner_labels Q.U hx
  have hy' := inner_labels Q.U (Q.stable hy)
  let R := disk_origin Q.U hx' hy'
  let u := -(R.u Q.a y)
  let s := t + R.u Q.a y
  obtain ⟨hD,ξ,hξ,h₁ξ,hc⟩ := atlas_transfer B hp hk Q R rfl rfl ho h₀ hy
    (show u + R.u Q.a y = 0 from neg_add_cancel _) h₁ h₂ hm
    (fun z hz => hw.narrow z hz _ h₀)
  refine ⟨hD,ξ,s,hξ,h₁ξ,?_,?_⟩
  · apply (abs_add_le _ _).trans
    exact add_le_add_right ((anchored_u hx' hy' Q.a).symm ▸
      (lift_phase hx (Q.stable hy) (Q.inner h₀) t).2.le) _
  · apply moved_estimate hm ((continuous_strong R isCompact_Icc
      (Q.inner.trans (inner_labels Q.U)) hy' u).mono h₂) _
      (fun E hE => (hc E hE).2)
    intro z hz
    rw [(lift_phase hx (Q.stable hy) (Q.inner (h₂ hz)) t).1]
    simp only [strong,Heights.oU,A.add,s,u]
    rw [show R.u z y = arcTime Q.U x y z from anchored_u hx' hy' z]
    congr 1
    ring

end Flows.Anosov.Records
