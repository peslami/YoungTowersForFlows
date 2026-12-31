import Flows.Billiards3D.Tiles.TileChooseFamily

/-! # TileFamilyRetained -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {F : Set (Index × Index)}
variable {κ C w : ℝ} {H : A.I × A.J → ℝ}

namespace Family
variable [OpensMeasurableSpace M] [IsFiniteMeasure (flat S)]
    {l r : ℝ≥0∞} {E G : Set M} (P : Family A U F e b (2*K*e^(1+κ)))

/-- Uniform mass and both normalized marginal
bounds hold on every retained product with the same readings
as in the covering and boundary estimates. -/
theorem retained (hq : A.Q1 H C) (hC : 1 ≤ C)
    (hw : 0 < w) (hb : w/200 ≤ b)
    (hl : 0 < l) (hl' : l ≠ ∞) (hu' : 0 < r) (hu : r ≠ ∞)
    (herr : 2*K*e^(1+κ) ≤ w/800)
    (hr : ∀ᵐ x ∂flat S, x ∈ regular S)
    (hv : ∀ V ⊆ G, MeasurableSet V →
      let m := volume (U.coord '' (V ∩ surface S))
      flat S V ∈ Icc (l*m) (r*m))
    (ht : ∀ j ∈ F, cube (base e j) e ⊆ U.target ∧ onSection U (cube (base e j) e) ⊆ G)
    (hp : ∀ j : F, A.AtPatch U (base e j) κ e (P.affine j) (P.X j) (P.Y j))
    (he : ∀ j ∈ F, (flat S).real (onSection U (cube (base e j) e) ∩ E) ≤
      (l.toReal / (32*K^4) / 40000) * (w^2*b^2))
    (hf : ∀ j ∈ F, ∀ x ∈ regular S ∩ U.domain, x ∉ E →
      U.coord x ∈ cube (base e j) e → x ∈ A.Q) :
    let c := l.toReal / (32*K^4)
    let D := 16*r.toReal*K^4
    ∀ k : P.Key, MeasurableSet (P.piece k) ∧
      (flat S).real (P.piece k) ∈ Icc (c*b^4) (D*b^4) ∧
      A.Prepared U κ e b w (c/D/C^2) (D/c*C^2)
        (P.X k.val.1) (P.Y k.val.1) (corner b k.val.2.1) (corner b k.val.2.2)
        ((Prod.fst '' A.patch U (base e k.val.1) e) ∩
          P.X k.val.1 ⁻¹' square (corner b k.val.2.1) b)
        ((Prod.snd '' A.patch U (base e k.val.1) e) ∩
          P.Y k.val.1 ⁻¹' square (corner b k.val.2.2) b) := by
  intro c D k
  let j := k.val.1
  let i := k.val.2
  have hk := zero_lt_one.trans_le P.chart
  have hi : (P.affine j).coord ⁻¹' (wide (corner b i.1) b ×ˢ wide (corner b i.2) b) ⊆
      cube (base e j) e := k.property.trans (inset_subset (mul_pos hk P.side_pos).le)
  obtain ⟨_,hm,hg⟩ := (hp j).retained hq hC hw hb hl hl' hu' hu herr (he j j.property)
    P.inside (hf j j.property) hr hv (ht j j.property).1 (ht j j.property).2 hi
  refine ⟨?_,hm,hg⟩
  exact A.embedded.measurableSet_image' (hg.fst.prod hg.snd)

end Family

end Flows.Billiards3D.Section.Tiles
