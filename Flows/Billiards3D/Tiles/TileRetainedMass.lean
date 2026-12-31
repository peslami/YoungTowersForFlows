import Flows.Billiards3D.Tiles.TileMassBounds

/-! # TileRetainedMass -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}

/-- The same exceptional threshold works for each
choice of the plane containing the subsquare. -/
theorem threshold {w D c : ℝ} (hc : 0 ≤ c) (hw : 0 < w)
    (hb : w/200 ≤ b) (hd : w/200 ≤ d) (h : b = D ∨ d = D) :
    (c/40000)*(w^2*D^2) ≤ c*(b^2*d^2) := by
  have hh : w^2*D^2 ≤ 40000*(b^2*d^2) := by
    rcases h with rfl | rfl
    · have hf := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hd 2) (sq_nonneg b)
      linarith only [hf]
    have hf := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) hb 2) (sq_nonneg d)
    linarith only [hf]
  linarith only [mul_le_mul_of_nonneg_left hh hc]

/-- Uniform mass estimates for a retained box
and every prescribed subsquare in either factor. -/
theorem retained_mass [IsFiniteMeasure (flat S)] {w D : ℝ}
    (hw : 0 < w) (hb : w/200 ≤ b) (hd : w/200 ≤ d) (hD : b = D ∨ d = D)
    (herr : δ ≤ w/800) (hu : r ≠ ∞)
    (he : (flat S).real (((U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e) ∩ E) ≤
      (l.toReal / (32*K^4) / 40000) * (w^2*D^2))
    (hk : 0 < K) (f : Local K) (u v : Plane)
    (hU : A.Q ⊆ U.domain)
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
    (flat S).real B ∈ Icc (l.toReal / (32*K^4) * (b^2*d^2))
      (16*r.toReal*K^4 * (b^2*d^2)) := by
  intro B
  obtain ⟨hc,h₁,h₂⟩ := region_volume hk f u v (by linarith only [hb,herr])
    (by linarith only [hd,herr]) hU hf h hr hv ht hs hi
  have hh := he.trans (threshold (by positivity) hw hb hd hD)
  exact ⟨hc,mass_bounds hk (by linarith only [hw,hb]) (by linarith only [hw,hd])
    hu (measure_ne_top _ _) hh h₁ h₂⟩

end Flows.Billiards3D.Section.Tiles
