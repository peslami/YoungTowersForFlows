import Flows.Billiards3D.Tiles.TileAllDistances
import Flows.Billiards3D.Tiles.TileLayoutSizes

/-! # TileBoundaryPower -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}

namespace Family
variable (P : Family A U F e b δ)
variable {κ a β c q : ℝ}

/-- At the upper width the boundary set
itself satisfies the power estimate. A fixed multiple of the
upper width changes only the coefficient. -/
theorem boundary_power [OpensMeasurableSpace M] [IsFiniteMeasure (flat S)]
    {l r : ℝ≥0∞} {G : Set M} (h : Choice κ a β)
    (hq : 0 < q) (hq' : q ≤ 1) (hδ : 0 ≤ δ) (hw : δ < upper β q)
    (hr : r ≠ ∞) (hn : (flat S).real univ = 1)
    (hb : b = width β q)
    (hs : 2*((K^2*1+1)*upper β q) ≤ width β q)
    (hd : (64*r.toReal*K^4/c)*(((K^2*1+2)*upper β q)/width β q) ≤
      q^(Choice.exponent a β))
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (hu : ∀ i ∈ F, cube (base e i) e ⊆ U.target ∧ onSection U (cube (base e i) e) ⊆ G)
    (hp : 0 < c) (hm : ∀ k, MeasurableSet (P.piece k))
    (hl : ∀ k, c*b^4 ≤ (flat S).real (P.piece k)) :
    (flat S).real (P.boundary (upper β q)) ≤ q^(Choice.exponent a β) ∧
    ∀ L : ℝ, 0 ≤ L → ∃ E : Set M, (flat S).real E ≤
        ((2+64*r.toReal*K^4/c)*(K^2*L+2))*q^(Choice.exponent a β) ∧
      ∀ k k' : P.Key, k ≠ k' → ∀ x ∈ P.piece k, ∀ y ∈ P.piece k',
        dist x y ≤ L*upper β q → x ∈ E := by
  subst b
  have hw' := hδ.trans_lt hw
  have ht : 0 < (K^2*1+1)*upper β q := by positivity
  have hB := P.side_pos
  constructor
  · have ht' : K^2 * upper β q + δ < (K^2*1+1)*upper β q := by linarith only [hw]
    have hm' := P.boundary_mass hδ ht.le hs ht' hr hv hu hp hm hl
    have hn' := (measureReal_mono (μ := flat S) (subset_univ P.union)).trans_eq hn
    refine hm'.trans ((mul_le_of_le_one_right (by positivity) hn').trans (le_trans ?_ hd))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div_of_nonneg_right (by linarith only [hw]) hB.le
  intro L hL
  obtain ⟨E,hE,hh⟩ := P.all_distances hδ hw hr hn hv hu hp hm hl hL
  exact ⟨E,hE.trans (mul_le_mul_of_nonneg_left (h.upper_ratio hq hq') (by positivity)),hh⟩

end Family

end Flows.Billiards3D.Section.Tiles
