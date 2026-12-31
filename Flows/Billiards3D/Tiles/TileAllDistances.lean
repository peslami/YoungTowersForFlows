import Flows.Billiards3D.Tiles.TileBoundary

/-! # TileAllDistances -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}

namespace Family
variable (P : Family A U F e b δ)
variable {c L w : ℝ}

/-- The family is independent of the distance
multiplier. If the boundary width reaches half a side we can
use the entire section with the same upper bound. -/
theorem all_distances [OpensMeasurableSpace M] [IsFiniteMeasure (flat S)]
    {l r : ℝ≥0∞} {G : Set M}
    (hδ : 0 ≤ δ) (hw : δ < w) (hr : r ≠ ∞)
    (hn : (flat S).real univ = 1)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (hu : ∀ i ∈ F, cube (base e i) e ⊆ U.target ∧ onSection U (cube (base e i) e) ⊆ G)
    (hp : 0 < c) (hm : ∀ k, MeasurableSet (P.piece k))
    (hl : ∀ k, c*b^4 ≤ (flat S).real (P.piece k)) (hL : 0 ≤ L) :
    ∃ E : Set M, (flat S).real E ≤
        ((2+64*r.toReal*K^4/c)*(K^2*L+2))*(w/b) ∧
      ∀ k k' : P.Key, k ≠ k' → ∀ x ∈ P.piece k, ∀ y ∈ P.piece k',
        dist x y ≤ L*w → x ∈ E := by
  let t := (K^2*L+1)*w
  let D := 64*r.toReal*K^4/c
  have hK := P.chart
  have hb := P.side_pos
  have hw' : 0 < w := hδ.trans_lt hw
  have ht : 0 < t := by unfold t; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have h₁ : K^2*(L*w)+δ < t := by unfold t; linarith only [hw]
  have h₂ : t+w = (K^2*L+2)*w := by unfold t; ring
  have h₃ : 2*t/b ≤ ((2+D)*(K^2*L+2))*(w/b) := by
    rw [← mul_div_assoc, mul_assoc (2+D),← h₂]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) ht.le (by positivity)) hb.le
  by_cases hs : 2*t ≤ b
  · have h₄ : L*w < b := by
      have hx : 1 ≤ K^2 := by nlinarith only [hK]
      have hy := mul_le_mul_of_nonneg_right hx (mul_nonneg hL hw'.le)
      linarith only [hy,h₁,hs,hδ,ht]
    refine ⟨P.boundary (L*w),?_,fun _ _ h _ hx _ hy hd => P.near_boundary h₄ h hx hy hd⟩
    have hu' := (measureReal_mono (μ := flat S) (subset_univ P.union)).trans_eq hn
    refine (P.boundary_mass hδ ht.le hs h₁ hr hv hu hp hm hl).trans ?_
    refine (mul_le_of_le_one_right (by positivity) hu').trans ?_
    rw [← mul_div_assoc,← mul_div_assoc, mul_assoc (2+_),← h₂]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)) hb.le
  exact ⟨univ,hn.le.trans (((one_le_div hb).mpr (le_of_not_ge hs)).trans h₃),
    fun _ _ _ _ _ _ _ _ => trivial⟩

end Family

end Flows.Billiards3D.Section.Tiles
