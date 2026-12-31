import Flows.Billiards3D.Tiles.TileRegion
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # TilePull -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}


/-- Pulling a Borel subset of the chart target back
to the section gives a measurable set with exactly that image. -/
theorem chart_pull [OpensMeasurableSpace M] (hk : 0 < K)
    {D : Set Coordinates} (hm : MeasurableSet D) (ht : D ⊆ U.target) :
    let s := (U.domain ∩ surface S) ∩ U.coord ⁻¹' D
    MeasurableSet s ∧ U.coord '' (s ∩ surface S) = D := by
  intro s
  have he : U.coord '' s = D := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy.2
    intro hx
    obtain ⟨y,hy,rfl⟩ := U.bijection.surjOn (ht hx)
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  have hs : s ⊆ U.domain ∩ surface S := inter_subset_left
  refine ⟨?_,by rwa [inter_eq_self_of_subset_left (hs.trans inter_subset_right)]⟩
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [eq_empty_of_isEmpty s]
    exact MeasurableSet.empty
  let g := Function.invFunOn U.coord (U.domain ∩ surface S)
  have hg (x) (hx : x ∈ D) : g x ∈ U.domain ∩ surface S ∧ U.coord (g x) = x :=
    Function.invFunOn_pos (U.bijection.surjOn (ht hx))
  have hl : LipschitzOnWith (K.toNNReal) g D := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    simpa only [Real.coe_toNNReal K hk.le,(hg x hx).2,(hg y hy).2] using
      (U.bound _ (hg x hx).1 _ (hg y hy).1).2
  have hi : InjOn g D := by
    intro x hx y hy h
    rw [← (hg x hx).2, h, (hg y hy).2]
  have h := hm.image_of_continuousOn_injOn hl.continuousOn hi
  rw [← he, U.bijection.injOn.invFunOn_image hs] at h
  exact h

end Flows.Billiards3D.Section.Tiles
