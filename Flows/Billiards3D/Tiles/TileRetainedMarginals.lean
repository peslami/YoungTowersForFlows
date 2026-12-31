import Flows.Billiards3D.Tiles.TileRetainedMass
import Flows.Billiards3D.Tiles.TileTwoMarginals

/-! # TileRetainedMarginals -/

open Billiard3D Real MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Flows.Billiards3D.Section.Tiles
variable {T : Table} {M : Type} [MetricSpace M] [MeasurableSpace M]
    {S : Projection T M} {K e b d δ : ℝ} {U : Chart S K} {p : Coordinates}

variable [OpensMeasurableSpace M] {l r : ℝ≥0∞} {G : Set M}
variable {A : Block S} {X : A.I → Plane} {Y : A.J → Plane} {E : Set M}
variable {H : A.I × A.J → ℝ} {C : ℝ}

/-- The retained product has fourth power
mass and the two normalized restrictions have the square
estimates of Lemma 21.4(ii). The subsquares may have different sides. -/
theorem retained_marginals [IsFiniteMeasure (flat S)] {w : ℝ}
    (hq : A.Q1 H C) (hC : 1 ≤ C) (hw : 0 < w) (hb : w/200 ≤ b)
    (hl : 0 < l) (hl' : l ≠ ∞) (hu' : 0 < r)
    (hm : MeasurableSet (Prod.fst '' A.patch U p e))
    (hn : MeasurableSet (Prod.snd '' A.patch U p e))
    (hx : Measurable X) (hy : Measurable Y)
    (herr : δ ≤ w/800) (hu : r ≠ ∞)
    (he : (flat S).real (((U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e) ∩ E) ≤
      (l.toReal / (32*K^4) / 40000) * (w^2*b^2))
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
    (hi : f.coord ⁻¹' (wide u b ×ˢ wide v b) ⊆ cube p e) :
    let I := Prod.fst '' A.patch U p e
    let J := Prod.snd '' A.patch U p e
    let c := l.toReal / (32*K^4)
    let D := 16*r.toReal*K^4
    let B := region A U p e X Y u v b b
    B ⊆ (U.domain ∩ surface S) ∩ U.coord ⁻¹' cube p e ∧
    (flat S).real B ∈ Icc (c*b^4) (D*b^4) ∧
    ∀ (u' v' : Plane) (d d' : ℝ), w/200 ≤ d → w/200 ≤ d' →
      Subsquare u b u' d → Subsquare v b v' d' →
    let F := I ∩ X ⁻¹' square u b
    let P := J ∩ Y ⁻¹' square v b
    (0 < A.first.real F ∧ ((A.first F)⁻¹ • A.first.restrict F).real (I ∩ X ⁻¹' square u' d) ∈
      Icc (c/D/C^2 * (d/b)^2) (D/c*C^2 * (d/b)^2)) ∧
    (0 < A.second.real P ∧ ((A.second P)⁻¹ • A.second.restrict P).real (J ∩ Y ⁻¹' square v' d') ∈
      Icc (c/D/C^2 * (d'/b)^2) (D/c*C^2 * (d'/b)^2)) := by
  intro I J c D B
  have hc : 0 < c := div_pos (ENNReal.toReal_pos hl.ne' hl') (by positivity)
  have hD : 0 < D := by
    have := ENNReal.toReal_pos hu'.ne' hu
    unfold D
    positivity
  obtain ⟨hh,hB⟩ := retained_mass hw hb hb (Or.inl rfl) herr hu he hk f u v hU hf h hr hv ht hs hi
  rw [show b^2*b^2 = b^4 by ring] at hB
  refine ⟨hh,hB,?_⟩
  intro u' v' d d' hd hd' hu₁ hv₁
  have hi₁ : f.coord ⁻¹' (wide u' d ×ˢ wide v b) ⊆ cube p e :=
    fun _ hz => hi ⟨hu₁.nested.2 hz.1,hz.2⟩
  have hi₂ : f.coord ⁻¹' (wide u b ×ˢ wide v' d') ⊆ cube p e :=
    fun _ hz => hi ⟨hz.1,hv₁.nested.2 hz.2⟩
  have h₁ := (retained_mass hw hd hb (Or.inr rfl) herr hu he hk f u' v hU hf h hr hv ht hs hi₁).2
  have h₂ := (retained_mass hw hb hd' (Or.inl rfl) herr hu he hk f u v' hU hf h hr hv ht hs hi₂).2
  exact two_marginals hq hC hc hD (by linarith only [hb,hw]) hm hn hx hy hu₁ hv₁ hB h₁ h₂

end Flows.Billiards3D.Section.Tiles
