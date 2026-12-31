import Flows.Billiards3D.Tiles.JoinLowerMass

/-! # The triple condition on a single retained product -/

open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Flows.Billiards3D.Section
open Tiles
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {u x v : Plane} {b w : ℝ}

variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] [MeasurableSingletonClass X]
    {F : X → Plane} {G : Y → Plane} {I : Set X} {J : Set Y}
    {δ c D ρ l L : ℝ} {a : X → X → Y → Y → ℝ}

/-- H4 triples on one retained product.
Both past coordinates use the normalized restriction to the full
past set. The opposite past squares witness the lower bound. -/
theorem squares_triples (hf : SquareBounds (μ.restrict I) F u b δ c D)
    (hg : SquareBounds (ν.restrict J) G v b δ c D)
    (hi : MeasurableSet I) (hj : MeasurableSet J)
    (hw : 0 < w) (hs : 4*w ≤ b) (hd : δ ≤ w) (hr : ρ = w*b)
    (hc : 0 < c) (hl : l ≤ (c/100)^2) (hl' : l ≤ 1/2) (hL : 5 ≤ L)
    (he : ∀ x ∈ I, ∀ t ∈ I, ∀ y ∈ J, ∀ z ∈ J,
      |a x t y z + inner ℝ (F t-F x) (G z-G y)| ≤ ρ/10) :
    let σ := triples (μ.restrict I) (stepsOf F u b w)
    let m := (ν J)⁻¹ • ν.restrict J
    Measurable σ ∧ ∀ᵐ x ∂μ.restrict I, σ x univ = 1 ∧
      (∀ᵐ p ∂σ x, p.1 ∈ I ∧ p.2.1 ∈ I ∧ 1 ≤ p.2.2) ∧
      ENNReal.ofReal l ≤ ((σ x).prod (m.prod m))
        {p | l*ρ ≤ |a p.1.1 p.1.2.1 p.2.1 p.2.2| ∧ |a p.1.1 p.1.2.1 p.2.1 p.2.2| ≤ L*ρ} := by
  intro σ m
  have h := hf.selected hw hs hd hc
  refine ⟨triples_meas h.measurable,?_⟩
  filter_upwards [h.mass, ae_restrict_mem hi] with x hσ hx
  have ht := (triples_mem (μ:=μ.restrict I) h.measurable x).and
    (triples_inside (R:=stepsOf F u b w) (μ:=μ) hi x)
  refine ⟨hσ,?_,lower_mass (F:=F) (u:=u) hσ ?_ hg hj hw
    (by linarith only [hw,hs]) (by linarith only [hw,hs,hd]) hr hc hl hl' hL he⟩
  · filter_upwards [ht] with p hp
    exact ⟨hp.1.1.symm ▸ hx,hp.2,hp.1.2.2.ge⟩
  filter_upwards [ht] with p hp
  rw [hp.1.1]
  exact ⟨hx,hp.2,hp.1.2.1⟩

end Flows.Billiards3D.Section
