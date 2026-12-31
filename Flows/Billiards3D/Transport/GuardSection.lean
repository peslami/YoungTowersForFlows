import Flows.Billiards3D.Transport.GuardLoss
import Flows.Billiards3D.Fronts.FrontGrowth

/-! # Transfer of grazing loss to the starting front -/

open Billiard3D MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Flows.Billiards3D.Front.Guard
open Billiard3D.Table
local notation "Phase" => E3 × E3
variable {T : Table} {P : Params} {ℓ : StdPair} {x : Phase} {σ : ℝ}

open Motion
variable {G : Coll} {s : G.ι → ℝ} {n : ℕ}

/-- The shifted section after a fixed number of collisions. -/
def sectionAt (T : Table) (P : Params) (n : ℕ) := (T.Fb P.sf)^[n] ∘ T.piFlat P.sf

/-- Measurability before restriction to a chart. -/
theorem section_meas (T : Table) (P : Params) (n : ℕ) :
    Measurable (sectionAt T P n) := by
  have hf : Measurable (T.Fb P.sf) :=
    ((flow_meas T).comp (measurable_const.prodMk measurable_id)).comp measurable_F
  exact (hf.iterate n).comp (measurable_piFlat _)

/-- Transport to the actual shifted sections.
The duration may vary with the descendant. -/
theorem section_mass (hT : T.Adm P) (hp : T.IsPre P ℓ) (hg : P.IsGenFamily G)
    (ha : ∀ i, T.IsPair P (G.pair i)) (hs : Spread T ℓ G s)
    (hm : ∀ i, ∃ K, Move T P ℓ (G.pair i) n (s i) K) {A : Set (Phase)}
    (hA : MeasurableSet A) :
    ℓ.meas (sectionAt T P n ⁻¹' A) = T.flatMeasColl P.sf G A := by
  let D := sectionAt T P n ⁻¹' A
  have hd : MeasurableSet D := hA.preimage (section_meas T P n)
  have hf : Measurable (D.indicator (1 : (Phase) → ℝ≥0∞)) := measurable_const.indicator hd
  rw [← lintegral_indicator_one hd,← hs _ hf,
    ← total_timed T hg _ hf,flatMeasColl,Measure.sum_apply _ hA]
  apply tsum_congr
  intro i
  rw [smul_apply,smul_eq_mul,← lintegral_indicator_one hA,
    ((ha i).flatMeas_map hT).2,
    lintegral_map' (show Measurable (A.indicator (1 : (Phase) → ℝ≥0∞)) from measurable_const.indicator hA).aemeasurable
      ((ha i).flatMeas_map hT).1]
  obtain ⟨K,hk⟩ := hm i
  obtain ⟨Y,hy⟩ := hk.inverse
  let m := G.pair i
  have e : ∀ᵐ v ∂m.chartMeas, act T (-s i) (m.phase v) ∈ D ↔ T.xf P.sf m.toStdGraph v ∈ A := by
    filter_upwards [(hg.pair i).ae_chartMeas] with v hv
    obtain ⟨hx,he,hu,_⟩ := hy v hv
    have hh : m.phase v = act T (s i) (ℓ.phase (Y v)) :=
      he.trans (positive T hk.descent.time_nonneg _).symm
    rw [hh,Motion.add hT.const.finiteHorizon (hp.mem_Omega hT hx),neg_add_cancel,
      positive T le_rfl,flow_zero,hu]
    rfl
  congr 1
  apply lintegral_congr_ae
  filter_upwards [e] with v hv
  by_cases hh : T.xf P.sf m.toStdGraph v ∈ A
  · rw [indicator_of_mem (hv.mpr hh),indicator_of_mem hh]
    rfl
  rw [indicator_of_notMem (mt hv.mp hh),indicator_of_notMem hh]

end Flows.Billiards3D.Front.Guard
