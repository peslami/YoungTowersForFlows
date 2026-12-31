import Flows.Billiards3D.Tiles.TileFiniteCells
import Flows.Billiards3D.Tiles.TileDiscard

/-! # TileDiscardCells -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}
variable {F : Set (Index × Index)}
variable {a β t D ε : ℝ}

/-- Estimate the discarded region on the
section. The threshold tests the closed cubes and the sum
uses their disjoint half-open parts. -/
theorem discard_cells [IsFiniteMeasure (flat S)]
    (hk : 0 < K) (ht : 0 < t) (hl : 0 < l) (hu : r ≠ ∞) (hε : 0 < ε)
    (hv : ∀ s ⊆ G, MeasurableSet s →
      let V := volume (U.coord '' (s ∩ surface S))
      flat S s ∈ Icc (l*V) (r*V))
    (hE : MeasurableSet E) (hm : (flat S).real E ≤ D * t^(a/4))
    (hs : ∀ i ∈ F, let B := cube (base (side β t) i) (side β t)
      B ⊆ U.target ∧ onSection U B ⊆ G ∧
      ε*(lower β t ^ 2 * width β t ^ 2) ≤ (flat S).real (onSection U B ∩ E)) :
    F.Finite ∧ (flat S).real (⋃ i : F, onSection U (cell (side β t) i)) ≤
      (r.toReal/ε)*D*t^(a/4-9*β) := by
  have he : 0 < side β t := Real.rpow_pos_of_pos ht _
  have hf := finite_cells hk he hl hv (F := F) (fun i hi => ⟨(hs i hi).1,(hs i hi).2.1⟩)
  refine ⟨hf,?_⟩
  let := hf.fintype
  have h (i : F) := flat_cell hk i.val hv (hs i i.property).1 (hs i i.property).2.1
  refine discarded ENNReal.toReal_nonneg hε ht hE (fun i => (h i).1)
    (disjoint_cells U he F) ?_ ?_ hm
  · intro i
    have hh := ENNReal.toReal_mono (by finiteness) (h i).2.1.2
    rwa [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal he.le] at hh
  intro i
  have hh := (hs i i.property).2.2
  rw [measureReal_def,(h i).2.2 E] at hh
  exact hh

end Flows.Billiards3D.Section.Tiles
