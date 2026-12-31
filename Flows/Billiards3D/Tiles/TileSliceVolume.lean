import Flows.Billiards3D.Tiles.TilePull
import Flows.Billiards3D.Tiles.TileBoxVolume

/-! # TileSliceVolume -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}

/-- A product of middle halves lies in the
corresponding doubled squares. Both products are Borel. -/
theorem square_ranges (u : Plane) (b : ℝ) :
    core u b ⊆ wide u b ∧ MeasurableSet (core u b) ∧ MeasurableSet (wide u b) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx i
    constructor <;> linarith only [(hx i).1,(hx i).2]
  · rw [core,ofPred_forall]
    exact MeasurableSet.iInter (fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ioo)
  · rw [wide,ofPred_forall]
    exact MeasurableSet.iInter (fun i => (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ioo)

/-- On a single cube in the smaller neighborhood,
the flat measure of the pullback of an affine region satisfies
the same uniform comparison with its chart volume. -/
theorem section_bounds (hk : 0 < K) (f : Local K)
    (hv : ∀ s ⊆ G, MeasurableSet s →
      let V := volume (U.coord '' (s ∩ surface S))
      flat S s ∈ Icc (l*V) (r*V))
    (ht : cube p e ⊆ U.target)
    (hs : (U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e ⊆ G)
    {D : Set Coordinates} (hm : MeasurableSet D) (hi : f.coord ⁻¹' D ⊆ cube p e) :
    let V := volume (f.coord ⁻¹' D)
    flat S ((U.domain ∩ surface S) ∩ (f.coord ∘ U.coord) ⁻¹' D) ∈ Icc (l*V) (r*V) := by
  have hc : Continuous f.coord :=
    f.linear.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  obtain ⟨hm',he⟩ := chart_pull hk (hm.preimage hc.measurable) (hi.trans ht)
  have h := hv ((U.domain ∩ surface S) ∩ U.coord ⁻¹' (f.coord ⁻¹' D))
    (fun _ hx => hs ⟨hx.1,hi hx.2⟩) hm'
  dsimp only at h
  rw [he] at h
  exact h

end Flows.Billiards3D.Section.Tiles
