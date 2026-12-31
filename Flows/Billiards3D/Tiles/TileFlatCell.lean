import Flows.Billiards3D.Tiles.TileCellVolume
import Flows.Billiards3D.Tiles.TileProjections
import Flows.Billiards3D.Tiles.TilePull

/-! # TileFlatCell -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}

/-- A grid cell on the section includes just
the points in the domain of the fixed chart. -/
def onSection (U : Chart S K) (D : Set Coordinates) :=
  (U.domain ∩ surface S) ∩ U.coord ⁻¹' D

/-- Pulling a grid cell back through the chart
keeps the fourth power bound. Passing to the closed cube
does not change the flat mass, even on an exceptional set. -/
theorem flat_cell (hk : 0 < K) (i : Index × Index)
    (hv : ∀ s ⊆ G, MeasurableSet s →
      let V := volume (U.coord '' (s ∩ surface S))
      flat S s ∈ Icc (l*V) (r*V))
    (ht : cube (base e i) e ⊆ U.target)
    (hs : onSection U (cube (base e i) e) ⊆ G) :
    MeasurableSet (onSection U (cell e i)) ∧
    flat S (onSection U (cell e i)) ∈
      Icc (l*ENNReal.ofReal e ^ 4) (r*ENNReal.ofReal e ^ 4) ∧
    ∀ E : Set M, flat S (onSection U (cube (base e i) e) ∩ E) =
      flat S (onSection U (cell e i) ∩ E) := by
  let B := cube (base e i) e
  let D := cell e i
  obtain ⟨hm,he,hz⟩ := cell_volume i e
  have hi : D ⊆ B := cell_subset e i
  obtain ⟨h₁,h₂⟩ := chart_pull hk hm (hi.trans ht)
  have hsub : onSection U D ⊆ onSection U B := fun _ hx => ⟨hx.1,hi hx.2⟩
  have h := hv _ (hsub.trans hs) h₁
  dsimp only [onSection,D] at h
  rw [h₂,he] at h
  refine ⟨h₁,h,?_⟩
  obtain ⟨hm',he'⟩ := chart_pull hk ((closed_cube (base e i) e).measurableSet.diff hm)
    (sdiff_subset.trans ht)
  have hs' : onSection U (B \ D) ⊆ G := fun _ hx => hs ⟨hx.1,hx.2.1⟩
  have hh := (hv _ hs' hm').2
  dsimp only [onSection,B,D] at hh
  rw [he',hz,mul_zero] at hh
  intro E
  refine le_antisymm ?_ (measure_mono (fun _ hx => ⟨hsub hx.1,hx.2⟩))
  have ht' : onSection U B ∩ E ⊆ onSection U D ∩ E ∪ onSection U (B \ D) := by
    intro x hx
    by_cases hx' : U.coord x ∈ D
    · exact .inl ⟨⟨hx.1.1,hx'⟩,hx.2⟩
    exact .inr ⟨hx.1.1,hx.1.2,hx'⟩
  exact (measure_mono ht').trans ((measure_union_le _ _).trans
    ((add_le_add le_rfl hh).trans_eq (add_zero _)))

end Flows.Billiards3D.Section.Tiles
