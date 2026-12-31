import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # The support of the first marginal -/

open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
namespace Flows.Billiards3D.Section.Support

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

/-- A map onto the support and its measure.
Outside the support use the chosen reference point. -/
def cut (u : μ.support) (x : X) : μ.support :=
  ⟨if x ∈ μ.support then x else (u:X),by split <;> first | assumption | exact u.property⟩

/-- Core. -/
def core : Measure μ.support := μ.comap Subtype.val

/-- Embedded. -/
theorem embedded : MeasurableEmbedding (Subtype.val : μ.support → X) :=
  MeasurableEmbedding.subtype_coe Measure.isClosed_support.measurableSet

/-- Cut meas. -/
theorem cut_meas (u : μ.support) : Measurable (cut μ u) :=
  (Measurable.ite Measure.isClosed_support.measurableSet measurable_id measurable_const).subtype_mk

omit [BorelSpace X] in
/-- Cut val. -/
theorem cut_val (u x : μ.support) : cut μ u x = x :=
  Subtype.ext (ite_eq_left x.property)

variable [SecondCountableTopology X]

/-- Inclusion and restriction preserve the respective measures. -/
theorem inclusion : MeasurePreserving Subtype.val (core μ) μ := by
  refine ⟨measurable_subtype_coe,?_⟩
  rw [core,(embedded μ).map_comap,Subtype.range_coe]
  exact Measure.restrict_eq_self_of_ae_mem Measure.support_mem_ae

/-- Cut mass. -/
theorem cut_mass (u : μ.support) : MeasurePreserving (cut μ u) μ (core μ) := by
  refine ⟨cut_meas μ u,?_⟩
  have hp := (inclusion μ).map_eq
  calc
    μ.map (cut μ u) = ((core μ).map Subtype.val).map (cut μ u) := by rw [hp]
    _ = core μ := by
      rw [Measure.map_map (cut_meas μ u) measurable_subtype_coe,
        show cut μ u ∘ Subtype.val = id from funext (cut_val μ u),Measure.map_id]

/-- Core univ. -/
theorem core_univ : core μ univ = μ univ := by
  exact (inclusion μ).measure_preimage MeasurableSet.univ.nullMeasurableSet

/-- Every ball about a retained coordinate has positive measure. -/
theorem positive (x : μ.support) (r : ℝ) (hr : 0 < r) :
    0 < core μ (Metric.ball x r) := by
  have h : 0 < μ (Metric.ball (x:X) r) :=
    (Measure.mem_support_iff_forall _).mp x.property _ (Metric.ball_mem_nhds _ hr)
  exact h.trans_eq ((inclusion μ).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet).symm

/-- Transporting a density by a measurable map. -/
theorem density {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {m : Measure U} {n : Measure V} {f : U → V} (h : MeasurePreserving f m n)
    {g : V → ℝ≥0∞} (hg : Measurable g) :
    MeasurePreserving f (m.withDensity (g ∘ f)) (n.withDensity g) := by
  refine ⟨h.measurable,Measure.ext (fun s hs => ?_)⟩
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),
    withDensity_apply _ hs,← h.map_eq,setLIntegral_map hs hg h.measurable]
  rfl

end Flows.Billiards3D.Section.Support
