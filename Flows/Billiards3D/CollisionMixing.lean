import Flows.Billiards3D.Coding.WeakLimits
/-! # Qualitative mixing of the collision map and the shifted section -/
open Flows.Billiards3D.Section
open Set Billiard3D MeasureTheory Filter
open scoped Topology ENNReal
open Flows.Billiards3D.Section.Polygon
open Flows.Billiards3D.Section.Polygon.Coding

/-- Qualitative mixing for the normalized collision measure on periodic sets. -/
theorem mixing_of_finiteHorizon {T : Billiard3D.Table}
    (hT : T.FiniteHorizon) : T.Mixing :=
  mixing_of_weak_limits hT

/-- Qualitative mixing on the shifted section. -/
theorem shifted_mixing_of_finiteHorizon {T : Billiard3D.Table}
    (hT : T.FiniteHorizon) {A B : Set (E3 × E3)}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hap : IsPeriodic A) (hbp : IsPeriodic B) :
    Tendsto (fun n : ℕ => T.muFlat (offset T) (A ∩ (T.Fbs (offset T))^[n] ⁻¹' B))
      atTop (𝓝 (T.muFlat (offset T) A * T.muFlat (offset T) B)) :=
  shifted hT (mixing_of_finiteHorizon hT) ha hb hap hbp
