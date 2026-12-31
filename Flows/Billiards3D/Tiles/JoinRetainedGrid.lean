import Flows.Billiards3D.Tiles.JoinMarginals
import Flows.Billiards3D.Tiles.TileRetainedMarginals

/-! # The common inputs to H4 and H5 in a retained box -/

open Billiard3D Real MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b κ δ c D : ℝ} {U : Chart S K} {p : Coordinates}

variable {A : Block S} {f : Local K} {X : A.I → Plane} {Y : A.J → Plane}
    {u v : Plane} {I : Set A.I} {J : Set A.J}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G E : Set M}
    {H : A.I × A.J → ℝ} {C : ℝ}

/-- The retained boxes of Lemma 21.4 give both local estimates.
The same coordinates and the same product are used for both estimates.
The chart constant stays fixed before choosing the return spacing. -/
theorem Block.AtPatch.retained [IsFiniteMeasure (flat S)]
    (h : A.AtPatch U p κ e f X Y) (hq : A.Q1 H C) (hC : 1 ≤ C)
    (hw : 0 < δ) (hb : δ/200 ≤ b)
    (hl : 0 < l) (hl' : l ≠ ∞) (hu' : 0 < r) (hu : r ≠ ∞)
    (herr : 2*K*e^(1+κ) ≤ δ/800)
    (he : (flat S).real (((U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e) ∩ E) ≤
      (l.toReal / (32*K^4) / 40000) * (δ^2*b^2))
    (hU : A.Q ⊆ U.domain)
    (hf : ∀ w ∈ regular S ∩ U.domain, w ∉ E → U.coord w ∈ cube p e → w ∈ A.Q)
    (hr : ∀ᵐ x ∂flat S, x ∈ regular S)
    (hv : ∀ s ⊆ G, MeasurableSet s →
      let V := volume (U.coord '' (s ∩ surface S))
      flat S s ∈ Icc (l*V) (r*V))
    (ht : cube p e ⊆ U.target)
    (hs : (U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e ⊆ G)
    (hi : f.coord ⁻¹' (wide u b ×ˢ wide v b) ⊆ cube p e) :
    let c := l.toReal / (32*K^4)
    let D := 16*r.toReal*K^4
    let B := region A U p e X Y u v b b
    B ⊆ (U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e ∧
    (flat S).real B ∈ Icc (c*b^4) (D*b^4) ∧
    A.Prepared U κ e b δ (c/D/C^2) (D/c*C^2) X Y u v
      ((Prod.fst '' A.patch U p e) ∩ X ⁻¹' square u b)
      ((Prod.snd '' A.patch U p e) ∩ Y ⁻¹' square v b) := by
  have : IsFiniteMeasure A.first := ⟨by rw [hq.2.2.1]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure A.second := ⟨by rw [hq.2.2.2.1]; exact ENNReal.one_lt_top⟩
  obtain ⟨h₁,h₂,h₃⟩ := retained_marginals hq hC hw hb hl hl' hu' h.fst h.snd
    h.future h.past herr hu he (zero_lt_one.trans_le h.chart) f u v hU hf
    (fun x hx y hy => (h.coordinates x hx y hy).2) hr hv ht hs hi
  exact ⟨h₁,h₂,h.prepare hb h₃⟩

end Flows.Billiards3D.Section
