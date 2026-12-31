import Flows.Billiards3D.Tiles.TileSliceVolume

/-! # TileRegionVolume -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}

/-- In a cube containing the doubled product, the
only loss in the lower estimate is the exceptional mass in
this cube. The two sides need not have the same length. -/
theorem region_volume (hk : 0 < K) (f : Local K) (u v : Plane)
    (hb : δ ≤ b/4) (hd : δ ≤ d/4) (hU : A.Q ⊆ U.domain)
    (hf : ∀ w ∈ regular S ∩ U.domain, w ∉ E → U.coord w ∈ cube p e → w ∈ A.Q)
    (h : ∀ x ∈ Prod.fst '' A.patch U p e, ∀ y ∈ Prod.snd '' A.patch U p e,
      dist (f.coord (U.coord (A.point (x,y)))) (X x,Y y) ≤ δ)
    (hr : ∀ᵐ x ∂flat S, x ∈ regular S)
    (hv : ∀ s ⊆ G, MeasurableSet s →
      let V := volume (U.coord '' (s ∩ surface S))
      flat S s ∈ Icc (l*V) (r*V))
    (ht : cube p e ⊆ U.target)
    (hs : (U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e ⊆ G)
    (hi : f.coord ⁻¹' (wide u b ×ˢ wide v d) ⊆ cube p e) :
    let B := region A U p e X Y u v b d
    B ⊆ (U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e ∧
    l * (ENNReal.ofReal (b/2) ^ 2 * ENNReal.ofReal (d/2) ^ 2) ≤
      ENNReal.ofReal (K^4) * (flat S B + flat S (((U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e) ∩ E)) ∧
    flat S B ≤ r * (ENNReal.ofReal (K^4) *
      (ENNReal.ofReal (2*b) ^ 2 * ENNReal.ofReal (2*d) ^ 2)) := by
  intro B
  let L := f.coord ∘ U.coord
  obtain ⟨hl,hu⟩ := region_bounds (L := L) u v hb hd hU hf h
  have hwide : B ⊆ (U.domain ∩ surface S) ∩ L ⁻¹' (wide u b ×ˢ wide v d) :=
    fun _ hx => ⟨⟨(hu hx).1.2,regular_subset S (hu hx).1.1⟩,(hu hx).2⟩
  obtain ⟨hi₁,hm₁,hn₁⟩ := square_ranges u b
  obtain ⟨hi₂,hm₂,hn₂⟩ := square_ranges v d
  have hi' : f.coord ⁻¹' (core u b ×ˢ core v d) ⊆ cube p e :=
    fun _ hx => hi ⟨hi₁ hx.1,hi₂ hx.2⟩
  have h₁ := (section_bounds hk f hv ht hs (hm₁.prod hm₂) hi').1
  have h₂ := (section_bounds hk f hv ht hs (hn₁.prod hn₂) hi).2
  obtain ⟨h₃,h₄⟩ := product_volume f hk u v b d
  refine ⟨fun _ hx => ⟨(hwide hx).1,hi (hwide hx).2⟩,?_,
    (measure_mono hwide).trans (h₂.trans (mul_le_mul_right h₄ r))⟩
  refine (mul_le_mul_right h₃ l).trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_right (h₁.trans ?_) _
  refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
  filter_upwards [hr] with x hx
  intro hy
  have hc := hi' hy.2
  by_cases he : x ∈ E
  · exact .inr ⟨⟨hy.1,hc⟩,he⟩
  exact .inl (hl ⟨⟨⟨⟨hx,hy.1.1⟩,hc⟩,hy.2⟩,he⟩)

end Flows.Billiards3D.Section.Tiles
