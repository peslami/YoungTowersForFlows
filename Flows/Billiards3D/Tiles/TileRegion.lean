import Flows.Billiards3D.Tiles.TileInclusions

/-! # TileRegion -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {A : Block S} {H : A.I × A.J → ℝ} {C : ℝ}

variable {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}
    {X : A.I → Plane} {Y : A.J → Plane} {L : M → Coordinates}

/-- The box on the section uses the full
product of the projections of the patch. -/
def region (A : Block S) (U : Chart S K) (p : Coordinates) (e : ℝ)
    (X : A.I → Plane) (Y : A.J → Plane) (u v : Plane) (b d : ℝ) :=
  A.point '' box (Prod.fst '' A.patch U p e) (Prod.snd '' A.patch U p e) X Y u v b d

/-- On a cube meeting the block away from the
exceptional set, the lower inclusion loses only the exceptional
part of the cube. The upper inclusion uses both projections. -/
theorem region_bounds {E : Set M} (u v : Plane) (hb : δ ≤ b/4) (hd : δ ≤ d/4)
    (hU : A.Q ⊆ U.domain)
    (hf : ∀ w ∈ regular S ∩ U.domain, w ∉ E → U.coord w ∈ cube p e → w ∈ A.Q)
    (h : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ y ∈ Prod.snd '' A.patch U p e,
      dist (L (A.point (x,y))) (X x,Y y) ≤ δ) :
    ((regular S ∩ U.domain) ∩ U.coord ⁻¹' cube p e ∩
        L ⁻¹' (core u b ×ˢ core v d)) \ E ⊆ region A U p e X Y u v b d ∧
    region A U p e X Y u v b d ⊆ (regular S ∩ U.domain) ∩ L ⁻¹' (wide u b ×ˢ wide v d) := by
  have hs := inclusions (L := L ∘ A.point) u v hb hd h
  constructor
  · rintro w ⟨⟨⟨hw,ht⟩,hc⟩,he⟩
    have hw' := hf w hw he ht
    let z := A.chart.symm ⟨w,hw'⟩
    have hz : A.point z = w := congrArg Subtype.val (A.chart.apply_symm_apply _)
    have hp : z ∈ A.patch U p e := by
      change U.coord (A.point z) ∈ cube p e
      rwa [hz]
    refine ⟨z,hs.1 ⟨⟨mem_image_of_mem _ hp,mem_image_of_mem _ hp⟩,?_⟩,hz⟩
    change L (A.point z) ∈ core u b ×ˢ core v d
    rwa [hz]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨⟨A.point_regular z,hU (A.chart z).property⟩,(hs.2 hz).2⟩

end Flows.Billiards3D.Section.Tiles
