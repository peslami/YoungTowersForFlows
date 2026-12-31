module

public import Flows.Framework.Plaques.LevelSeries

/-! # The two orders of integration over labels -/

@[expose] public section
open MeasureTheory Set Function Filter
namespace Flows.Framework
variable {M : Type*} [MetricSpace M] [MeasurableSpace M] {ψ : BorelFlow M}
variable {X Y ι : Type*} [MetricSpace X] [MetricSpace Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace ι] {T : YoungStructure ψ X Y ι}
namespace YoungStructure
namespace Realization
open Past Tower
variable (V : T.Realization)
open scoped ENNReal
noncomputable section
local notation "Z" => (X × (ℕ → ι)) × ℝ
open NaturalExtension
variable {f : M → ℝ} {K α L A : ℝ}
local notation "B" => ℕ × (ℕ → ι)

/-- Counting integral. The integral is the sum
of an absolutely convergent series. -/
theorem count_series {u : ℕ → ℝ} (hu : Integrable u Measure.count) :
    HasSum u (∫ i, u i ∂Measure.count) := by
  rw [integral_countable hu]
  simpa only [Measure.real,Measure.count_singleton,ENNReal.toReal_one,one_smul] using
    (integrable_count_iff.mp hu).of_norm.hasSum

/-- Removing the restriction. A function that
vanishes off active labels can be integrated over the full product. -/
theorem label_integral {u : B → ℝ} (hu : Integrable u V.labels)
    (hz : ∀ b ∉ V.active, u b = 0) :
    Integrable u (Measure.count.prod V.E.m.snd) ∧
    (∫ b, u b ∂V.labels) = (∫ x, T.B.timeS x ∂T.ν)⁻¹ *
      ∫ b, u b ∂Measure.count.prod V.E.m.snd := by
  obtain ⟨h0,hf,he⟩ := V.E.mean T.timeS T.integrable T.positive T.lower_ae
  rw [he] at h0 hf
  have hp := ENNReal.ofReal_pos.mp (pos_of_ne_zero h0)
  have hi : IntegrableOn u V.active (Measure.count.prod V.E.m.snd) :=
    (integrable_smul_measure (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr h0)).mp hu
  have hw : V.active.indicator u = u := by
    ext b
    by_cases hb : b ∈ V.active <;> simp [hb,hz]
  refine ⟨hw ▸ hi.integrable_indicator V.measurable_active,?_⟩
  rw [labels,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hp.le,
    smul_eq_mul,← integral_indicator V.measurable_active,hw]

/-- Two orders of integration.
The past marginal of each level is restricted by its delay. -/
theorem label_orders {u : B → ℝ} (hu : Integrable u (Measure.count.prod V.E.m.snd))
    (hz : ∀ b ∉ V.active, u b = 0) :
    HasSum (fun i : ℕ => ∫ y in {y | (i:ℝ) < V.previousTime y}, u (i,y) ∂V.E.m.snd)
      (∫ b, u b ∂Measure.count.prod V.E.m.snd) ∧
    (∫ b, u b ∂Measure.count.prod V.E.m.snd) =
      ∫ y, ∑' i : ℕ, u (i,y) ∂V.E.m.snd := by
  let _ : IsFiniteMeasure V.E.m.snd := ⟨by rw [V.E.mass]; exact ENNReal.one_lt_top⟩
  constructor
  · rw [integral_prod u hu]
    refine (count_series hu.integral_prod_left).congr_fun fun i => ?_
    rw [← integral_indicator (measurableSet_lt measurable_const V.measurable_previousTime)]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases h : (i:ℝ) < V.previousTime y
    · exact indicator_of_mem h _
    rw [indicator_of_notMem (show y ∉ {y | (i:ℝ) < V.previousTime y} from h)]
    exact (hz (i,y) h).symm
  rw [integral_prod_symm u hu]
  exact integral_congr_ae (hu.prod_left_ae.mono fun y hy => (count_series hy).tsum_eq.symm)

end
end Realization
end YoungStructure
end Flows.Framework
